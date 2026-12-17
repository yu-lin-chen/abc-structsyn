/**CFile****************************************************************
  FileName    [abcStructSyn.c]
  Synopsis    [Route a combinational AIG using the operators' own recognizers.]
  Description [Optimize matching structures, then run randomsyn on each
               distinct improvement. Fall back to the original AIG when
               no specialist helps. Keep the best area and depth pair.]
***********************************************************************/

#include "base/main/mainInt.h"
#include "aig/gia/giaXorWin.h"
#include "aig/gia/giaSynProbe.h"
#include "misc/extra/extra.h"
#include "abcSyn.h"
#include <errno.h>
#include <limits.h>

ABC_NAMESPACE_IMPL_START

typedef struct
{
    int nXors, nWindows, nCovered, fPure, nWideInputs;
    int nTerms, nAddr, nMuxes, nSelect;
    int fMux, fComplete;
} StructSyn_Info;

typedef struct
{
    Abc_Ntk_t * pNtk;
    int nAnds, nLev;
    char Name[64];
} StructSyn_Result;

typedef struct
{
    StructSyn_Result Input, * pBest;
    Vec_Ptr_t * vResults;
    int nLimit, nTries, nValid;
    int fVerbose;
    void * pSopCubes;
    int fFast, MuxKind;
} StructSyn_Run;

static int StructSyn_Profile( Abc_Ntk_t * pStart, StructSyn_Info * p )
{
    Gia_Man_t * g = Abc_NtkStrashToGia( pStart );
    Gia_Man_t * x;
    if ( !g )
        return 0;
    // This conversion collapses XOR/XNOR pairs only. A residual AND means
    // a mixed network, even when the XOR count is very large.
    x = Gia_ManDupMuxes( g, 0 );
    p->nXors = Gia_ManXorNum(x);
    p->fPure = p->nXors && p->nXors == Gia_ManAndNum(x);
    if ( p->nXors >= 2 )
    {
        // The classic dictionary supports 16 outputs but defaults to 12.
        // Keep a shared linear cone together when it crosses either bound.
        // Do not enlarge mixed windows across nonlinear boundaries.
        Vec_Ptr_t * v;
        int ni = Gia_ManPiNum(g), no = Gia_ManPoNum(g);
        if ( p->fPure && (ni > 2048 || (no > 12 && no <= 16)) )
            p->nWideInputs = Abc_MinInt( 16384, Abc_MaxInt(2048, ni) );
        v = Gia_XorWinFind( x, p->nWideInputs ? p->nWideInputs : 2048, 24, 24 );
        Gia_XorWindow_t * w;
        int i;
        Vec_PtrForEachEntry( Gia_XorWindow_t *, v, w, i )
        {
            int n = Vec_IntSize(w->vNodes);
            // Independent, disjoint trees already cost leaves - roots.
            // Only a repeated leaf or an internal fanout can beat this.
            if ( n >= 2 && n + Vec_IntSize(w->vRoots) > Vec_IntSize(w->vLeaves) )
            {
                ++p->nWindows;
                p->nCovered += n;
            }
        }
        Gia_XorWinFree( v );
    }
    Gia_ManStop( x );
    if ( !p->fPure && Gia_ManAndNum(g) )
    {
        p->nTerms = Gia_CubeSynProbe( g, &p->nAddr );
        if ( !p->nTerms )
            p->fMux = Gia_MuxSynProbe( g, &p->nMuxes, &p->nSelect, &p->fComplete );
    }
    Gia_ManStop( g );
    return 1;
}

static const char * StructSyn_Class( const StructSyn_Info * p )
{
    if ( p->nTerms ) return "cube";
    if ( p->nWindows && p->fPure ) return "xor";
    if ( p->nWindows ) return p->fMux ? "xor+mux" : "mixed-xor";
    if ( p->fComplete ) return "decoder";
    if ( p->fMux ) return "mux";
    return "general";
}

// Abc_SynRun preserves port order. Only identical AIGs can share a search:
// equal area and depth alone say nothing about the decomposition.
static int StructSyn_Identical( Abc_Ntk_t * a, Abc_Ntk_t * b )
{
    Abc_Obj_t * x, * y;
    int i, k;
    if ( Abc_NtkObjNumMax(a) != Abc_NtkObjNumMax(b) ||
         Abc_NtkObjNum(a) != Abc_NtkObjNum(b) ||
         Abc_NtkPiNum(a) != Abc_NtkPiNum(b) || Abc_NtkPoNum(a) != Abc_NtkPoNum(b) )
        return 0;
    Abc_NtkForEachPi( a, x, i )
        if ( Abc_ObjId(x) != Abc_ObjId(Abc_NtkPi(b,i)) ) return 0;
    Abc_NtkForEachPo( a, x, i )
        if ( Abc_ObjId(x) != Abc_ObjId(Abc_NtkPo(b,i)) ) return 0;
    Abc_NtkForEachObj( a, x, i )
    {
        y = Abc_NtkObj(b,i);
        if ( !y || Abc_ObjType(x) != Abc_ObjType(y) || Abc_ObjFaninNum(x) != Abc_ObjFaninNum(y) )
            return 0;
        for ( k = 0; k < Abc_ObjFaninNum(x); ++k )
            if ( Abc_ObjFaninId(x,k) != Abc_ObjFaninId(y,k) || Abc_ObjFaninC(x,k) != Abc_ObjFaninC(y,k) )
                return 0;
    }
    return 1;
}

static int StructSyn_Better( int n, int d, const StructSyn_Result * p )
{
    return n < p->nAnds || (n == p->nAnds && d < p->nLev);
}

// Keep each specialist's result alive until its own follow-up has run.
// In particular, never substitute the global winner for a local branch.
static StructSyn_Result * StructSyn_Try( StructSyn_Run * s, StructSyn_Result * pFrom,
                                         const char * pName, const char * pScript )
{
    abctime t = Abc_Clock();
    int n, d, i, fBetter, fRandom = !strcmp(pName, "randomsyn");
    StructSyn_Result * p;
    Abc_Ntk_t * pNew;
    ++s->nTries;
    if ( s->fVerbose )
        Abc_Print( 1, "structsyn start %s from %s [%s]\n", pName, pFrom->Name, pScript );
    if ( s->pSopCubes && !strcmp(pName,"cubesyn") )
        pNew = Abc_CubeSynApply( s->pSopCubes, pFrom->pNtk, s->fFast, s->nLimit, s->fVerbose );
    else if ( !strcmp(pName,"muxsyn") )
        pNew = Abc_MuxSynApply( pFrom->pNtk, s->nLimit != INT_MAX, &s->MuxKind );
    else
        pNew = Abc_SynRun( pFrom->pNtk, pScript );
    if ( !pNew )
    {
        Abc_Print( 0, "structsyn %s from %s failed or incompatible, discarded.\n", pName, pFrom->Name );
        return NULL;
    }
    ++s->nValid;
    n = Abc_NtkNodeNum( pNew );
    d = Abc_AigLevel( pNew );
    fBetter = d <= s->nLimit && StructSyn_Better(n, d, s->pBest);
    Abc_Print( 1, "structsyn trial %-14s AND %d  lev %d  %.4f s%s  from %s\n",
               pName, n, d, (double)(Abc_Clock()-t)/CLOCKS_PER_SEC,
               fBetter ? "  best" : d > s->nLimit ? "  depth rejected" : "", pFrom->Name );
    // Intermediate cleanup, like a primary specialist, must improve its
    // own input. Random searches are terminal, so only retain a new best.
    if ( d > s->nLimit || (fRandom ? !fBetter : !StructSyn_Better(n, d, pFrom)) )
    {
        Abc_NtkDelete( pNew );
        return NULL;
    }
    if ( !fRandom )
    {
        Vec_PtrForEachEntry( StructSyn_Result *, s->vResults, p, i )
            if ( p->nAnds == n && p->nLev == d && StructSyn_Identical(p->pNtk, pNew) )
            {
                if ( s->fVerbose )
                    Abc_Print( 1, "structsyn %s shares the AIG of %s\n", pName, p->Name );
                Abc_NtkDelete( pNew );
                return p;
            }
    }
    p = ABC_ALLOC( StructSyn_Result, 1 );
    p->pNtk = pNew;
    p->nAnds = n;
    p->nLev = d;
    if ( fRandom && pFrom != &s->Input )
        snprintf( p->Name, sizeof(p->Name), "%.48s+randomsyn", pFrom->Name );
    else
        snprintf( p->Name, sizeof(p->Name), "%s", pName );
    Vec_PtrPush( s->vResults, p );
    if ( fBetter )
        s->pBest = p;
    return p;
}

// If present, pKeep is transferred to the caller's frame.
static void StructSyn_Free( StructSyn_Run * s, Abc_Ntk_t * pOriginal, Abc_Ntk_t * pKeep )
{
    int i;
    StructSyn_Result * p;
    Abc_CubeSynRelease( s->pSopCubes );
    if ( s->Input.pNtk && s->Input.pNtk != pOriginal && s->Input.pNtk != pKeep )
        Abc_NtkDelete( s->Input.pNtk );
    if ( !s->vResults ) return;
    Vec_PtrForEachEntry( StructSyn_Result *, s->vResults, p, i )
    {
        if ( p->pNtk != pKeep ) Abc_NtkDelete( p->pNtk );
        ABC_FREE( p );
    }
    Vec_PtrFree( s->vResults );
}

static int StructSyn_Strong( const StructSyn_Info * p )
{
    return p->nTerms || (p->nWindows && p->fPure) || (p->fComplete && !p->nWindows);
}

static void StructSyn_Plan( StructSyn_Info * p, int nAnds, int fForce, int fRandom )
{
    int fSpecial = p->nTerms || p->nWindows || p->fMux;
    Abc_Print( 1, "structsyn plan" );
    if ( !nAnds )
    {
        Abc_Print( 1, " input\n" );
        return;
    }
    if ( p->nTerms ) Abc_Print( 1, " cubesyn" );
    if ( p->nWindows ) Abc_Print( 1, " xorwin(+&b)" );
    if ( p->nWindows && p->nWideInputs )
        Abc_Print( 1, " xor-wide(-I %d -O 24)(+&b)", p->nWideInputs );
    if ( p->fMux ) Abc_Print( 1, " muxsyn(+dc2, offset or radix-3x3 cleanup if matched)" );
    if ( fForce || !fRandom )
        Abc_Print( 1, "%s dc2", !fForce && StructSyn_Strong(p) ? " fallback" : "" );
    else if ( fSpecial && !StructSyn_Strong(p) )
        Abc_Print( 1, " (+dc2 from input on gain)" );
    if ( p->nWindows && !p->fPure )
        Abc_Print( 1, " (+xorwin-fast)" );
    if ( fRandom )
    {
        if ( fSpecial || fForce )
            Abc_Print( 1, " -> randomsyn on each distinct improvement%s",
                       fForce ? " and input" : " (input if none)" );
        else
            Abc_Print( 1, " randomsyn on input" );
    }
    Abc_Print( 1, "\n" );
}


int Abc_CommandStructSyn( Abc_Frame_t * pAbc, int argc, char ** argv )
{
    StructSyn_Info f = {0};
    StructSyn_Run s = {0};
    StructSyn_Result winner;
    Abc_Ntk_t * pOriginal;
    int nNoImpr = 30, nSeconds = 0, nSeed = 0, nRounds = 3, nGiaPick = 5;
    int fFast = 0, fLevel = 0, fPlan = 0, fForce = 0;
    int c, fChangedBase = 0, nInitial, dInitial;
    char script[224];
    abctime t0, tScan, tSop;
    Extra_UtilGetoptReset();
    while ( (c = Extra_UtilGetopt(argc, argv, "N:T:S:R:G:flprvh")) != EOF )
    {
        char * pEnd;
        long val;
        if ( c == 'f' ) { fFast ^= 1; continue; }
        if ( c == 'l' ) { fLevel ^= 1; continue; }
        if ( c == 'p' ) { fPlan ^= 1; continue; }
        if ( c == 'r' ) { fForce ^= 1; continue; }
        if ( c == 'v' ) { s.fVerbose ^= 1; continue; }
        if ( !strchr("NTSRG", c) || !globalUtilOptarg || !*globalUtilOptarg ) goto usage;
        errno = 0;
        val = strtol( globalUtilOptarg, &pEnd, 10 );
        if ( errno || *pEnd || val < 0 || val > INT_MAX-10 ) goto usage;
        switch ( c )
        {
        case 'N': nNoImpr = (int)val; break;
        case 'T': nSeconds = (int)val; break;
        case 'S': nSeed = (int)val; break;
        case 'R': nRounds = (int)val; break;
        case 'G': nGiaPick = (int)val; break;
        default: goto usage;
        }
    }
    if ( globalUtilOptind != argc ) goto usage;
    t0 = Abc_Clock();
    pOriginal = Abc_FrameReadNtk( pAbc );
    if ( !pOriginal || (!Abc_NtkIsLogic(pOriginal) && !Abc_NtkIsStrash(pOriginal)) ||
         !Abc_NtkPoNum(pOriginal) || Abc_NtkBoxNum(pOriginal) || pOriginal->nConstrs ||
         pOriginal->pExdc || pOriginal->pExcare || pOriginal->nBarBufs || pOriginal->nBarBufs2 )
    {
        Abc_Print( -1, "structsyn requires a flat combinational network without constraints.\n" );
        return 1;
    }
    s.Input.pNtk = pOriginal;
    s.fFast = fFast;
    tScan = Abc_Clock();
    if ( Abc_NtkIsSopLogic(pOriginal) )
        s.pSopCubes = Abc_CubeSynPrepare( pOriginal, &f.nAddr, &f.nTerms );
    tSop = Abc_Clock() - tScan;
    if ( s.fVerbose && s.pSopCubes )
        Abc_Print( 1, "structsyn extracted SOP cubes before strash in %.6f s\n",
                   (double)tSop / CLOCKS_PER_SEC );
    if ( !Abc_NtkIsStrash(pOriginal) )
    {
        // Only convert a private copy. A plan request must leave the
        // original logic representation and the caller's GIA untouched.
        Abc_Ntk_t * pCopy = Abc_NtkDup( pOriginal );
        Abc_NtkCleanCopy( pOriginal );
        if ( !pCopy ) goto failure;
        s.Input.pNtk = Abc_NtkStrash( pCopy, 0, 1, 0 );
        Abc_NtkDelete( pCopy );
    }
    if ( !Abc_SynPlain(s.Input.pNtk) )
    {
        Abc_Print( -1, "structsyn requires a plain combinational AIG without choices.\n" );
        goto failure;
    }
    s.pBest = &s.Input;
    strcpy( s.Input.Name, "input" );
    s.Input.nAnds = nInitial = Abc_NtkNodeNum( s.Input.pNtk );
    s.Input.nLev = dInitial = Abc_AigLevel( s.Input.pNtk );
    s.nLimit = fLevel ? dInitial : INT_MAX;
    tScan = Abc_Clock();
    if ( !s.pSopCubes && !StructSyn_Profile(s.Input.pNtk, &f) ) goto failure;
    Abc_Print( 1, "structsyn profile %s  AND %d  lev %d  xor %d  windows %d  covered %d"
                  "  mux %d  select %d  complete %d  cube_bits %d  terms %d  scan %.6f s\n",
               StructSyn_Class(&f), nInitial, dInitial, f.nXors, f.nWindows, f.nCovered,
               f.nMuxes, f.nSelect, f.fComplete, f.nAddr, f.nTerms,
               (double)(tSop+Abc_Clock()-tScan)/CLOCKS_PER_SEC );
    if ( fPlan || s.fVerbose ) StructSyn_Plan( &f, nInitial, fForce, nRounds > 0 );
    if ( fPlan )
    {
        StructSyn_Free( &s, pOriginal, NULL );
        return 0;
    }

    // Stage 1. Every matched operator starts from the same original AIG.
    s.vResults = Vec_PtrAlloc( 8 );
    if ( f.nTerms )
    {
        snprintf( script, sizeof(script), "cubesyn -K %d%s -D %d", f.nAddr, fFast ? " -f" : "", s.nLimit );
        StructSyn_Try( &s, &s.Input, "cubesyn", script );
    }
    if ( f.nWindows )
    {
        int wide;
        for ( wide = 0; wide <= (f.nWideInputs != 0); ++wide )
        {
            char limits[64] = {0};
            StructSyn_Result * pXor;
            if ( wide )
                snprintf( limits, sizeof(limits), " -I %d -O 24", f.nWideInputs );
            snprintf( script, sizeof(script), "&get -n; &xorwin%s%s%s; &put",
                      (fFast || !f.fPure) ? " -f" : "", fLevel ? " -l" : "", limits );
            pXor = StructSyn_Try( &s, &s.Input, wide ? "xor-wide" : "xorwin", script );
            if ( pXor && pXor->nLev > dInitial )
                StructSyn_Try( &s, pXor, wide ? "xor-wide+b" : "xorwin+b", "&get -n; &b; &put" );
        }
    }
    if ( f.fMux )
    {
        StructSyn_Result * pMux = StructSyn_Try( &s, &s.Input, "muxsyn", fLevel ? "muxsyn -d" : "muxsyn" );
        if ( pMux )
        {
            fChangedBase = 1;
            StructSyn_Try( &s, pMux, "muxsyn+dc2", "dc2" );
            // Both alternatives start at the accepted MUX graph. The
            // matched rule, never a filename or bus width, selects the flow.
            if ( s.MuxKind == ABC_MUX_OFFSET )
                StructSyn_Try( &s, pMux, "offset+resub",
                    "balance; resub -K 8; resub -K 10 -N 1; balance; rewrite -z; "
                    "resub -K 12 -N 2; dc2; dch -f; balance; dc2; balance" );
            else if ( s.MuxKind == ABC_MUX_RADIX33 )
                StructSyn_Try( &s, pMux, "radix-3x3+if4",
                    "&get -n; &dch -f; &if -K 4 -a; &mfs -e; &fx; &b; &put; dc2" );
        }
    }
    // On partial matches, rewriting from the original can beat rewriting
    // after a specialist. Keep this independent alternative on a hit.
    // A general network goes straight to randomsyn unless -r or -R 0.
    if ( nInitial && (fForce ||
         (!StructSyn_Strong(&f) && (!nRounds || s.pBest != &s.Input)) ||
         (!nRounds && s.pBest->nAnds >= nInitial)) )
        fChangedBase |= (StructSyn_Try( &s, &s.Input, "dc2", "dc2" ) != NULL);
    if ( f.nWindows && !f.fPure && fChangedBase )
        StructSyn_Try( &s, s.pBest, "post-xorwin", fLevel ?
            "&get -n; &xorwin -f -l; &put" : "&get -n; &xorwin -f; &put" );

    // Stage 2. Freeze the set of starts before appending any search winners.
    // A general network, or a specialist miss, gets one pass from input.
    if ( nRounds && nInitial )
    {
        int i, nSeeds = Vec_PtrSize(s.vResults);
        int fUseInput = fForce || !nSeeds;
        snprintf( script, sizeof(script), "randomsyn -N %d -T %d -S %d -R %d -G %d%s",
                  nNoImpr, nSeconds, nSeed, nRounds, nGiaPick, s.fVerbose ? " -v" : "" );
        Abc_Print( 1, "structsyn random starts %d  improved %d  input %d  time per start %d s\n",
                   nSeeds + fUseInput, nSeeds, fUseInput, nSeconds );
        for ( i = 0; i < nSeeds + fUseInput; ++i )
        {
            StructSyn_Result * pSeed = i == nSeeds ? &s.Input : (StructSyn_Result *)Vec_PtrEntry(s.vResults,i);
            Abc_Print( 1, "structsyn random %d/%d from %s  AND %d  lev %d\n",
                       i+1, nSeeds+fUseInput, pSeed->Name, pSeed->nAnds, pSeed->nLev );
            StructSyn_Try( &s, pSeed, "randomsyn", script );
        }
    }
    if ( s.nTries && !s.nValid )
    {
        Abc_Print( -1, "structsyn: all attempted branches failed, input retained.\n" );
        goto failure;
    }
    // The result record is owned by the run, the winning network by ABC.
    winner = *s.pBest;
    StructSyn_Free( &s, pOriginal, winner.pNtk );
    if ( winner.pNtk != pOriginal ) Abc_FrameReplaceCurrentNetwork( pAbc, winner.pNtk );
    if ( Cmd_CommandExecute(pAbc, "&get -n") ) return 1;
    Abc_Print( 1, "structsyn winner %s  AND %d  lev %d  completed %d/%d  total %.6f s\n",
               winner.Name, winner.nAnds, winner.nLev, s.nValid, s.nTries, (double)(Abc_Clock()-t0)/CLOCKS_PER_SEC );
    return 0;
failure:
    StructSyn_Free( &s, pOriginal, NULL );
    return 1;

usage:
    Abc_Print( -2, "usage: structsyn [-N num] [-T sec] [-S seed] [-R rounds] [-G picks] [-flprvh]\n" );
    Abc_Print( -2, "       route a combinational AIG by XOR windows, address cofactors and selectors\n" );
    Abc_Print( -2, "       run directly after read_blif to detect noncontiguous address bits before strash\n" );
    Abc_Print( -2, "       run randomsyn on every distinct improvement, or once on input if none\n" );
    Abc_Print( -2, "       keep the fewest ANDs, then levels, including the original AIG\n" );
    Abc_Print( -2, "  -p   profile and show the plan only (no network replacement)\n" );
    Abc_Print( -2, "  -f   fast XOR and cube search (mixed XOR windows always use fast search)\n" );
    Abc_Print( -2, "  -l   only accept results at or below the initial AIG depth\n" );
    Abc_Print( -2, "  -r   also try dc2 and randomsyn from the original AIG\n" );
    Abc_Print( -2, "  -T   randomsyn seconds per start, checked between iterations [0 = unlimited]\n" );
    Abc_Print( -2, "  -R   randomsyn rounds [3, 0 uses deterministic flow only]    -G   GIA picks [5]\n" );
    Abc_Print( -2, "  -N   randomsyn stagnation limit [30]    -S   seed offset [0]\n" );
    Abc_Print( -2, "  -v   show plan and commands             -h   display help\n" );
    return 1;
}

ABC_NAMESPACE_IMPL_END
