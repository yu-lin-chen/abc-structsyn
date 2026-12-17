#include "giaXorWin.h"

ABC_NAMESPACE_IMPL_START

typedef struct Gia_XorWinPlan_t_
{
    Gia_XorWindow_t * pWindow;
    unsigned * pColumns;
    unsigned uPhase;
    Vec_Int_t * vSparse;
} Gia_XorWinPlan_t;

// A mask at an object records which window outputs use its value.
static void Gia_XorWinMatrix( Gia_Man_t * p, Gia_XorWinPlan_t * pPlan, unsigned * pMasks )
{
    Gia_XorWindow_t * pWindow = pPlan->pWindow;
    Gia_Obj_t * pObj;
    int i, iObj;
    memset( pMasks, 0, sizeof(unsigned) * Gia_ManObjNum(p) );
    Vec_IntForEachEntry( pWindow->vRoots, iObj, i )
        pMasks[iObj] ^= 1u << i;
    pPlan->uPhase = 0;
    Vec_IntForEachEntryReverse( pWindow->vNodes, iObj, i )
    {
        unsigned uUsed = pMasks[iObj];
        pObj = Gia_ManObj( p, iObj );
        assert( Gia_ObjIsXor(pObj) );
        pMasks[Gia_ObjFaninId0(pObj, iObj)] ^= uUsed;
        pMasks[Gia_ObjFaninId1(pObj, iObj)] ^= uUsed;
        if ( Gia_ObjFaninC0(pObj) ^ Gia_ObjFaninC1(pObj) )
            pPlan->uPhase ^= uUsed;
    }
    Vec_IntForEachEntry( pWindow->vLeaves, iObj, i )
        pPlan->pColumns[i] = iObj ? pMasks[iObj] : 0u;
}

static int Gia_XorWinMappedLit( const int * pValues, int Lit )
{
    int Value = pValues[Abc_Lit2Var(Lit)];
    assert( Value >= 0 );
    return Abc_LitNotCond( Value, Abc_LitIsCompl(Lit) );
}

static Gia_Man_t * Gia_XorWinBuild( Gia_Man_t * p, Gia_XorWinPlan_t * pPlans,
                                    const unsigned char * pUse, int nPlans, int nTrials )
{
    Gia_Man_t * pNew = Gia_ManStart( Gia_ManObjNum(p) );
    Gia_Man_t * pClean;
    Gia_Obj_t * pObj;
    int * pOwner = ABC_ALLOC( int, Gia_ManObjNum(p) );
    int * pRoots = ABC_ALLOC( int, Gia_ManObjNum(p) );
    int * pValues = ABC_ALLOC( int, Gia_ManObjNum(p) );
    int i, k, iObj;
    for ( i = 0; i < Gia_ManObjNum(p); ++i )
        pOwner[i] = pRoots[i] = pValues[i] = -1;
    for ( i = 0; i < nPlans; ++i )
    {
        Gia_XorWindow_t * pWindow = pPlans[i].pWindow;
        if ( !pUse[i] )
            continue;
        Vec_IntForEachEntry( pWindow->vNodes, iObj, k )
        {
            assert( pOwner[iObj] == -1 );
            pOwner[iObj] = i;
        }
        Vec_IntForEachEntry( pWindow->vRoots, iObj, k )
            pRoots[iObj] = k;
    }
    pNew->pName = Abc_UtilStrsav( p->pName );
    pNew->pSpec = Abc_UtilStrsav( p->pSpec );
    Gia_ManHashStart( pNew );
    pValues[0] = 0;
    Gia_ManForEachObj1( p, pObj, i )
    {
        if ( pOwner[i] >= 0 )
        {
            if ( pRoots[i] == 0 )
            {
                Gia_XorWinPlan_t * pPlan = pPlans + pOwner[i];
                Gia_XorWindow_t * pWindow = pPlan->pWindow;
                int nLeaves = Vec_IntSize(pWindow->vLeaves);
                int nRoots = Vec_IntSize(pWindow->vRoots);
                int * pLeaves = ABC_ALLOC( int, nLeaves );
                int pResult[24], fSuccess;
                Vec_IntForEachEntry( pWindow->vLeaves, iObj, k )
                {
                    assert( iObj < i && pValues[iObj] >= 0 );
                    pLeaves[k] = pValues[iObj];
                }
                if ( pPlan->vSparse )
                    fSuccess = Gia_XorWinSparseEmit( pNew, pLeaves, nLeaves, nRoots, pPlan->vSparse, pResult );
                else
                    fSuccess = Gia_XorWinSynthesize( pNew, pLeaves, pPlan->pColumns,
                                                     nLeaves, nRoots, nTrials, pResult );
                ABC_FREE( pLeaves );
                if ( !fSuccess )
                    goto failure;
                Vec_IntForEachEntry( pWindow->vRoots, iObj, k )
                    pValues[iObj] = Abc_LitNotCond( pResult[k], (pPlan->uPhase >> k) & 1u );
            }
            continue;
        }
        if ( Gia_ObjIsCi(pObj) )
            pValues[i] = Gia_ManAppendCi( pNew );
        else if ( Gia_ObjIsCo(pObj) )
            pValues[i] = Gia_ManAppendCo( pNew, Gia_XorWinMappedLit(pValues, Gia_ObjFaninLit0(pObj, i)) );
        else if ( Gia_ObjIsBuf(pObj) )
            pValues[i] = Gia_XorWinMappedLit( pValues, Gia_ObjFaninLit0(pObj, i) );
        else
        {
            int Lit0 = Gia_XorWinMappedLit( pValues, Gia_ObjFaninLit0(pObj, i) );
            int Lit1 = Gia_XorWinMappedLit( pValues, Gia_ObjFaninLit1(pObj, i) );
            assert( Gia_ObjIsAnd(pObj) );
            if ( Gia_ObjIsMuxId(p, i) )
                pValues[i] = Gia_ManHashMux( pNew, Gia_XorWinMappedLit(pValues, Gia_ObjFaninLit2(p, i)), Lit1, Lit0 );
            else if ( Gia_ObjIsXor(pObj) )
                pValues[i] = Gia_ManHashXor( pNew, Lit0, Lit1 );
            else
                pValues[i] = Gia_ManHashAnd( pNew, Lit0, Lit1 );
        }
    }
    Gia_ManHashStop( pNew );
    pClean = Gia_ManCleanup( pNew );
    Gia_ManStop( pNew );
    ABC_FREE( pOwner );
    ABC_FREE( pRoots );
    ABC_FREE( pValues );
    return pClean;

failure:
    Gia_ManHashStop( pNew );
    Gia_ManStop( pNew );
    ABC_FREE( pOwner );
    ABC_FREE( pRoots );
    ABC_FREE( pValues );
    return NULL;
}

// Each candidate starts from the same normalized XOR network. Keep its
// windows, substitutions and expanded AIG private until the final comparison.
static Gia_Man_t * Gia_XorWinCandidate( Gia_Man_t * pXor, int nOriginal, int nMaxInputs,
                                        int nMaxOutputs, int nMaxWindows, int nTrials,
                                        int fVerbose, int nRounds, int nMaxLevel,
                                        int * pnAccepted, int * pnCandidates )
{
    Gia_Man_t * pBest, * pTrial;
    Vec_Ptr_t * vWindows;
    Gia_XorWindow_t * pWindow;
    Gia_XorWinPlan_t * pPlans;
    unsigned * pMasks;
    unsigned char * pUse;
    int i, nAccepted = 0, nCandidates;
    vWindows = Gia_XorWinFind( pXor, nMaxInputs, nMaxOutputs, nMaxWindows );
    nCandidates = Vec_PtrSize( vWindows );
    if ( !nCandidates )
    {
        if ( fVerbose )
            printf( "xorwin: no eligible XOR windows (%d native XORs).\n", Gia_ManXorNum(pXor) );
        Gia_XorWinFree( vWindows );
        return NULL;
    }

    pPlans = ABC_CALLOC( Gia_XorWinPlan_t, nCandidates );
    pMasks = ABC_ALLOC( unsigned, Gia_ManObjNum(pXor) );
    pUse = ABC_CALLOC( unsigned char, nCandidates );
    Vec_PtrForEachEntry( Gia_XorWindow_t *, vWindows, pWindow, i )
    {
        pPlans[i].pWindow = pWindow;
        pPlans[i].pColumns = ABC_ALLOC( unsigned, Vec_IntSize(pWindow->vLeaves) );
        Gia_XorWinMatrix( pXor, pPlans + i, pMasks );
        if ( nRounds >= 0 )
            pPlans[i].vSparse = Gia_XorWinSparsePlan( pXor, pWindow, pPlans[i].pColumns,
                                                      nRounds, nMaxLevel, fVerbose );
    }
    ABC_FREE( pMasks );

    // Compare each substitution against the same re-expanded, hashed AIG.
    pBest = Gia_XorWinBuild( pXor, pPlans, pUse, nCandidates, nTrials );
    Vec_PtrForEachEntry( Gia_XorWindow_t *, vWindows, pWindow, i )
    {
        int nBefore = Gia_ManAndNum( pBest );
        int nAfter, fAccept;
        if ( nRounds >= 0 && !pPlans[i].vSparse )
            continue;
        pUse[i] = 1;
        pTrial = Gia_XorWinBuild( pXor, pPlans, pUse, nCandidates, nTrials );
        nAfter = pTrial ? Gia_ManAndNum(pTrial) : nBefore;
        fAccept = pTrial != NULL && nAfter < nBefore &&
                  (nMaxLevel == ABC_INFINITY || Gia_ManLevelNum(pTrial) <= nMaxLevel);
        if ( fVerbose )
            printf( "xorwin: window %d, %d inputs, %d outputs, %d XORs, AND %d -> %d%s\n",
                    i + 1, Vec_IntSize(pWindow->vLeaves), Vec_IntSize(pWindow->vRoots),
                    Vec_IntSize(pWindow->vNodes), nBefore, nAfter, fAccept ? " accepted" : "" );
        if ( fAccept )
        {
            ++nAccepted;
            Gia_ManStop( pBest );
            pBest = pTrial;
        }
        else
        {
            pUse[i] = 0;
            if ( pTrial )
                Gia_ManStop( pTrial );
        }
    }
    for ( i = 0; i < nCandidates; ++i )
    {
        Vec_IntFreeP( &pPlans[i].vSparse );
        ABC_FREE( pPlans[i].pColumns );
    }
    ABC_FREE( pPlans );
    ABC_FREE( pUse );
    Gia_XorWinFree( vWindows );

    if ( !nAccepted || Gia_ManAndNum(pBest) >= nOriginal )
    {
        Gia_ManStop( pBest );
        return NULL;
    }
    *pnAccepted = nAccepted;
    *pnCandidates = nCandidates;
    return pBest;
}

// The dictionary and sparse engines have different window widths. Both use
// a common input but may partition it differently, so score whole AIGs.
static Gia_Man_t * Gia_XorWinSelect( Gia_Man_t * p, int nMaxInputs, int nMaxOutputs,
                                     int nMaxWindows, int nTrials, int fKeepLevels,
                                     int fVerbose, int nRounds, int nMaxLevel, int fAuto )
{
    Gia_Man_t * pPlain, * pXor, * pBest = NULL;
    const char * pNames[] = { "classic", "greedy", "refined" };
    int i, nOriginal, nLevels, nBest, nDepth, iBest = -1, nAccepted = 0, nCandidates = 0;
    int iFirst = fAuto || nRounds < 0 ? 0 : nRounds == 0 ? 1 : 2;
    int iLast = nRounds < 0 ? 0 : nRounds == 0 ? 1 : 2;
    int nWidths[3], nBudgets[3] = { -1, 0, nRounds };

    if ( nMaxOutputs < (fAuto ? 0 : 1) || nMaxOutputs > (nRounds < 0 ? 16 : 24) )
        return NULL;
    nWidths[0] = nMaxOutputs ? Abc_MinInt(16, nMaxOutputs) : 12;
    nWidths[1] = nWidths[2] = nMaxOutputs ? nMaxOutputs : 24;
    pPlain = p->pMuxes || Gia_ManXorNum(p) ? Gia_ManDupNoMuxes(p, 0) : Gia_ManCleanup(p);
    nBest = nOriginal = Gia_ManAndNum( pPlain );
    nDepth = nLevels = Gia_ManLevelNum( pPlain );
    if ( fKeepLevels )
        nMaxLevel = Abc_MinInt( nMaxLevel, nLevels );
    pXor = Gia_ManDupMuxes( pPlain, 0 );
    Gia_ManStop( pPlain );
    if ( fVerbose && fAuto )
        Abc_Print( 1, "xorwin: mode %s, refinement budget %d per window.\n",
                   nRounds > 0 ? "full" : "fast", nRounds );
    for ( i = iFirst; i <= iLast && Gia_ManXorNum(pXor); ++i )
    {
        Gia_Man_t * pTrial;
        int nUsed = 0, nFound = 0, nAnds, nLev;
        if ( fVerbose )
            Abc_Print( 1, "xorwin: trying %s%s (up to %d outputs).\n",
                       pNames[i], i == 0 ? " dictionaries" : "", nWidths[i] );
        pTrial = Gia_XorWinCandidate( pXor, nOriginal, nMaxInputs, nWidths[i],
                                       nMaxWindows, nTrials, fVerbose, nBudgets[i],
                                       nMaxLevel, &nUsed, &nFound );
        if ( !pTrial )
            continue;
        nAnds = Gia_ManAndNum( pTrial );
        nLev = Gia_ManLevelNum( pTrial );
        if ( fVerbose )
            Abc_Print( 1, "xorwin: %s candidate AND %d, levels %d.\n", pNames[i], nAnds, nLev );
        if ( nAnds > nBest || (nAnds == nBest && nLev >= nDepth) )
        {
            Gia_ManStop( pTrial );
            continue;
        }
        if ( pBest )
            Gia_ManStop( pBest );
        pBest = pTrial;
        nBest = nAnds;
        nDepth = nLev;
        iBest = i;
        nAccepted = nUsed;
        nCandidates = nFound;
    }
    Gia_ManStop( pXor );
    if ( !pBest )
    {
        if ( fVerbose )
            Abc_Print( 1, "xorwin: kept input AIG with %d AND nodes.\n", nOriginal );
        return NULL;
    }
    if ( p->vNamesIn )
        pBest->vNamesIn = Vec_PtrDupStr( p->vNamesIn );
    if ( p->vNamesOut )
        pBest->vNamesOut = Vec_PtrDupStr( p->vNamesOut );
    pBest->nConstrs = p->nConstrs;
    Abc_Print( 1, "xorwin: %d/%d windows, AND %d -> %d, levels %d -> %d. Winner: %s.\n",
               nAccepted, nCandidates, nOriginal, nBest, nLevels, nDepth, pNames[iBest] );
    return pBest;
}

Gia_Man_t * Gia_ManXorWindowResynAuto( Gia_Man_t * p, int nMaxInputs, int nMaxOutputs,
                                      int nMaxWindows, int nTrials, int fKeepLevels,
                                      int fVerbose, int nRounds, int nMaxLevel )
{
    if ( nRounds < 0 )
        return NULL;
    return Gia_XorWinSelect( p, nMaxInputs, nMaxOutputs, nMaxWindows, nTrials,
                             fKeepLevels, fVerbose, nRounds, nMaxLevel, 1 );
}

// Preserve single-engine behavior for existing C callers.
Gia_Man_t * Gia_ManXorWindowResynEx( Gia_Man_t * p, int nMaxInputs, int nMaxOutputs,
                                    int nMaxWindows, int nTrials, int fKeepLevels,
                                    int fVerbose, int nRounds, int nMaxLevel )
{
    return Gia_XorWinSelect( p, nMaxInputs, nMaxOutputs, nMaxWindows, nTrials,
                             fKeepLevels, fVerbose, nRounds, nMaxLevel, 0 );
}

Gia_Man_t * Gia_ManXorWindowResyn( Gia_Man_t * p, int nMaxInputs,
                                  int nMaxOutputs, int nMaxWindows,
                                  int nTrials, int fKeepLevels, int fVerbose )
{
    return Gia_ManXorWindowResynEx( p, nMaxInputs, nMaxOutputs, nMaxWindows, nTrials,
                                    fKeepLevels, fVerbose, -1, ABC_INFINITY );
}

ABC_NAMESPACE_IMPL_END
