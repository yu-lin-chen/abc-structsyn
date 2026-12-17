/**CFile****************************************************************
  FileName    [abcBestSyn.c]
  Synopsis    [Compare independent synthesis runs on one starting AIG.]
  Description [One private frame per branch keeps both network managers
               independent. Only the final winner reaches the caller.]
***********************************************************************/

#include <limits.h>
#include "base/main/mainInt.h"
#include "misc/extra/extra.h"
#include "abcSyn.h"
#include "aig/gia/giaSynProbe.h"

ABC_NAMESPACE_IMPL_START

// Only plain combinational networks are shared by all five operators.
int Abc_SynPlain( Abc_Ntk_t * p )
{
    return p && Abc_NtkIsStrash(p) && Abc_NtkPoNum(p) && !Abc_NtkBoxNum(p)
        && Abc_NtkCiNum(p) == Abc_NtkPiNum(p) && Abc_NtkCoNum(p) == Abc_NtkPoNum(p)
        && !p->nBarBufs && !p->nBarBufs2 && !p->nConstrs && !p->pExdc && !p->pExcare
        && !Abc_NtkGetChoiceNum(p);
}

static int BestSyn_Compatible( Abc_Ntk_t * pBase, Abc_Ntk_t * pCandidate )
{
    int i;
    if ( !Abc_SynPlain(pCandidate) ||
         Abc_NtkPiNum(pBase) != Abc_NtkPiNum(pCandidate) ||
         Abc_NtkPoNum(pBase) != Abc_NtkPoNum(pCandidate) ||
         !Abc_NtkDoCheck(pCandidate) )
        return 0;
    for ( i = 0; i < Abc_NtkPiNum(pBase); ++i )
        if ( strcmp(Abc_ObjName(Abc_NtkPi(pBase, i)), Abc_ObjName(Abc_NtkPi(pCandidate, i))) )
            return 0;
    for ( i = 0; i < Abc_NtkPoNum(pBase); ++i )
        if ( strcmp(Abc_ObjName(Abc_NtkPo(pBase, i)), Abc_ObjName(Abc_NtkPo(pCandidate, i))) )
            return 0;
    return 1;
}

// Return a new, caller-owned network. The source stays in the parent frame.
Abc_Ntk_t * Abc_SynRun( Abc_Ntk_t * pStart, const char * pScript )
{
    Abc_Frame_t * pWork = Abc_FrameCreateChild();
    Abc_Frame_t * pSaved;
    Abc_Ntk_t * pTrial, * pCopy = NULL;
    if ( !pWork )
        return NULL;
    pSaved = Abc_FrameEnter( pWork );
    pTrial = Abc_NtkDup( pStart );
    Abc_NtkCleanCopy( pStart );
    if ( pTrial )
    {
        Abc_FrameReplaceCurrentNetwork( pWork, pTrial );
        if ( Abc_NtkNodeNum(pTrial) == Abc_NtkNodeNum(pStart) &&
             Abc_AigLevel(pTrial) == Abc_AigLevel(pStart) &&
             !Cmd_CommandExecute(pWork, pScript) )
        {
            pTrial = Abc_FrameReadNtk( pWork );
            if ( BestSyn_Compatible(pStart, pTrial) )
                pCopy = Abc_NtkDup( pTrial );
        }
    }
    Abc_FrameLeave( pSaved );
    Abc_FrameDestroy( pWork );
    return pCopy;
}

int Abc_CommandBestSyn( Abc_Frame_t * pAbc, int argc, char ** argv )
{
    Abc_Ntk_t * pStart, * pBest, * pTrial;
    const char * names[] = { "xorwin", "cubesyn", "muxsyn", "dc2", "randomsyn", "baseline" };
    const char * scripts[6], * pWinner = "input";
    char random[192];
    int nNoImpr = 30, nSeconds = 0, nSeed = 0, nRounds = 3, nGiaPick = 5;
    void * pSopCubes = NULL;
    int nAddr = 0, nTerms = 0;
    int fBase = 0, fFast = 0, fVerbose = 0;
    int i, c, nBest, nLevel, nValid = 0, nTotal;
    abctime start;
    Extra_UtilGetoptReset();
    while ( (c = Extra_UtilGetopt(argc, argv, "N:T:S:R:G:bfvh")) != EOF )
    {
        char * pEnd;
        long Value;
        if ( c == 'h' ) goto usage;
        if ( c == 'b' ) { fBase ^= 1; continue; }
        if ( c == 'f' ) { fFast ^= 1; continue; }
        if ( c == 'v' ) { fVerbose ^= 1; continue; }
        if ( !strchr("NTSRG", c) || !globalUtilOptarg || !*globalUtilOptarg ) goto usage;
        Value = strtol( globalUtilOptarg, &pEnd, 10 );
        if ( *pEnd || Value < 0 || Value > INT_MAX - 10 ) goto usage;
        switch ( c )
        {
        case 'N': nNoImpr = (int)Value; break;
        case 'T': nSeconds = (int)Value; break;
        case 'S': nSeed = (int)Value; break;
        case 'R': nRounds = (int)Value; break;
        case 'G': nGiaPick = (int)Value; break;
        default: goto usage;
        }
    }
    if ( globalUtilOptind != argc ) goto usage;
    pStart = Abc_FrameReadNtk( pAbc );
    if ( !pStart || !Abc_NtkPoNum(pStart) || Abc_NtkBoxNum(pStart) ||
         pStart->pExdc || pStart->pExcare || pStart->nConstrs || pStart->nBarBufs || pStart->nBarBufs2 )
    {
        Abc_Print( -1, "bestsyn requires a flat combinational network without constraints.\n" );
        return 1;
    }
    // The private table contains PI positions, never pointers into the SOP.
    // All trials, including cubesyn, are scored on the same starting AIG.
    if ( Abc_NtkIsSopLogic(pStart) )
        pSopCubes = Abc_CubeSynPrepare( pStart, &nAddr, &nTerms );
    if ( fVerbose && pSopCubes )
        Abc_Print( 1, "bestsyn extracted SOP cubes before strash: %d address bits, %d terms\n", nAddr, nTerms );
    if ( !Abc_NtkIsStrash(pStart) )
    {
        if ( Cmd_CommandExecute(pAbc, "strash") )
        {
            Abc_CubeSynRelease( pSopCubes );
            return 1;
        }
        pStart = Abc_FrameReadNtk( pAbc );
    }
    if ( !Abc_SynPlain(pStart) )
    {
        Abc_CubeSynRelease( pSopCubes );
        Abc_Print( -1, "bestsyn requires a plain combinational AIG without choices.\n" );
        return 1;
    }

    snprintf( random, sizeof(random), "randomsyn -N %d -T %d -S %d -R %d -G %d%s",
              nNoImpr, nSeconds, nSeed, nRounds, nGiaPick, fVerbose ? " -v" : "" );
    scripts[0] = fFast ? "&get -n; &xorwin -f; &put" : "&get -n; &xorwin; &put";
    scripts[1] = fFast ? "cubesyn -f" : "cubesyn";
    scripts[2] = "muxsyn";
    scripts[3] = "dc2";
    scripts[4] = random;
    scripts[5] = "dch; balance; dc2; balance";
    nTotal = 5 + fBase;
    pBest = pStart;
    nBest = Abc_NtkNodeNum( pStart );
    nLevel = Abc_AigLevel( pStart );
    Abc_Print( 1, "bestsyn input       AND %d  lev %d\n", nBest, nLevel );
    start = Abc_Clock();
    for ( i = 0; i < nTotal; ++i )
    {
        abctime clk = Abc_Clock();
        int nAnds, nLev, fBetter;
        if ( fVerbose )
            Abc_Print( 1, "bestsyn start %-10s AND %d  lev %d  command [%s]\n",
                       names[i], Abc_NtkNodeNum(pStart), Abc_AigLevel(pStart), scripts[i] );
        if ( i == 1 && pSopCubes )
        {
            pTrial = Abc_CubeSynApply( pSopCubes, pStart, fFast, INT_MAX, fVerbose );
            Abc_CubeSynRelease( pSopCubes );
            pSopCubes = NULL;
        }
        else
            pTrial = Abc_SynRun( pStart, scripts[i] );
        if ( !pTrial )
        {
            Abc_Print( 0, "bestsyn %-11s failed or incompatible, discarded.\n", names[i] );
            continue;
        }
        ++nValid;
        nAnds = Abc_NtkNodeNum( pTrial );
        nLev = Abc_AigLevel( pTrial );
        fBetter = nAnds < nBest || (nAnds == nBest && nLev < nLevel);
        Abc_Print( 1, "bestsyn %-11s AND %d  lev %d  %.3f s%s\n", names[i], nAnds,
                   nLev, (double)(Abc_Clock()-clk)/CLOCKS_PER_SEC, fBetter ? "  best so far" : "" );
        if ( !fBetter )
        {
            Abc_NtkDelete( pTrial );
            continue;
        }
        if ( pBest != pStart )
            Abc_NtkDelete( pBest );
        pBest = pTrial;
        pWinner = names[i];
        nBest = nAnds;
        nLevel = nLev;
    }
    if ( !nValid )
    {
        Abc_Print( -1, "bestsyn: all branches failed. Kept the input AIG.\n" );
        return 1;
    }
    if ( pBest != pStart )
        Abc_FrameReplaceCurrentNetwork( pAbc, pBest );
    // Keep the caller's GIA consistent as well, including when input wins.
    if ( Cmd_CommandExecute(pAbc, "&get -n") )
        return 1;
    Abc_Print( 1, "bestsyn winner %s  AND %d  lev %d  completed %d/%d  total %.3f s\n",
               pWinner, nBest, nLevel, nValid, nTotal, (double)(Abc_Clock()-start)/CLOCKS_PER_SEC );
    return 0;

usage:
    Abc_Print( -2, "usage: bestsyn [-N num] [-T sec] [-S seed] [-R rounds] [-G picks] [-bfvh]\n" );
    Abc_Print( -2, "       run &xorwin, cubesyn, muxsyn, dc2 and randomsyn on separate copies\n" );
    Abc_Print( -2, "       read_blif before bestsyn enables SOP address detection for cubesyn\n" );
    Abc_Print( -2, "       minimize AND count, then levels, including the input AIG\n" );
    Abc_Print( -2, "  -T   randomsyn timeout in seconds, checked between iterations [0 = no limit]\n" );
    Abc_Print( -2, "  -N   randomsyn stagnation limit [30]    -S   seed offset [0]\n" );
    Abc_Print( -2, "  -R   randomsyn rounds [3]               -G   GIA picks per round [5]\n" );
    Abc_Print( -2, "  -b   also try dch; balance; dc2; balance as an independent sixth branch\n" );
    Abc_Print( -2, "  -f   use &xorwin -f and cubesyn -f for the first two branches\n" );
    Abc_Print( -2, "  -v   print branch inputs, commands and randomsyn improvements\n" );
    Abc_Print( -2, "  -h   show this help\n" );
    return 1;
}

ABC_NAMESPACE_IMPL_END
