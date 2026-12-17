/**CFile****************************************************************

  FileName    [giaMshannon.c]

  SystemName  [ABC: Logic synthesis and verification system.]

  Synopsis    [Multi-output Shannon resynthesis in a shared AIG.]

***********************************************************************/

#include "giaMshannon.h"

ABC_NAMESPACE_IMPL_START

#define GIA_MSHANNON_MAX_GENERATED 1000000

typedef struct Gia_MshannonSearch_t_
{
    Gia_Man_t * pWork;
    Gia_Man_t * pBest;
    Vec_Int_t * vRoots;
    Vec_Int_t * vDepths;
    Vec_Int_t * vStack;
    abctime Deadline;
    int nBestAnds;
    int nBestDepth;
    int nMaxDepth;
    int nOrders;
    int fVerbose;
} Gia_MshannonSearch_t;

static int Gia_MshannonLit( const int * pMap, int Lit )
{
    return Abc_LitNotCond( pMap[Abc_Lit2Var(Lit)], Abc_LitIsCompl(Lit) );
}

// Table rows correspond to assignments, with all outputs in interface order.
static int Gia_MshannonCofactors( Gia_Man_t * p, Gia_MshannonSearch_t * pSearch,
                                 const int * pVars, int nVars, int * pTable, int * pMap )
{
    Gia_Man_t * pWork = pSearch->pWork;
    Gia_Obj_t * pObj;
    int i, a, nRows = 1 << nVars;
    int nOutputs = Gia_ManPoNum( p );
    Gia_ManForEachPi( p, pObj, i )
        Gia_ManAppendCi( pWork );
    pMap[0] = 0;
    for ( a = 0; a < nRows; ++a )
    {
        if ( Abc_ClockHr() >= pSearch->Deadline )
            return 0;
        Gia_ManForEachPi( p, pObj, i )
            pMap[Gia_ObjId(p, pObj)] = Gia_ManCiLit( pWork, i );
        for ( i = 0; i < nVars; ++i )
            pMap[Gia_ObjId(p, Gia_ManPi(p, pVars[i]))] = (a >> i) & 1;
        Gia_ManForEachAnd( p, pObj, i )
        {
            int Lit0 = Gia_MshannonLit( pMap, Gia_ObjFaninLit0(pObj, i) );
            int Lit1 = Gia_MshannonLit( pMap, Gia_ObjFaninLit1(pObj, i) );
            pMap[i] = Gia_ManHashAnd( pWork, Lit0, Lit1 );
        }
        Gia_ManForEachPo( p, pObj, i )
            pTable[a*nOutputs+i] = Gia_MshannonLit( pMap, Gia_ObjFaninLit0p(p, pObj) );
    }
    return 1;
}

static int Gia_MshannonBuild_rec( Gia_Man_t * p, const int * pColumn, int Stride,
                                  const int * pSelects, const int * pOrder, int nVars )
{
    int iVar, Lit0, Lit1;
    if ( nVars == 0 )
        return *pColumn;
    iVar = *pOrder++;
    Lit0 = Gia_MshannonBuild_rec( p, pColumn, Stride, pSelects, pOrder, nVars - 1 );
    Lit1 = Gia_MshannonBuild_rec( p, pColumn + (Stride << iVar), Stride, pSelects, pOrder, nVars - 1 );
    if ( Lit0 == Lit1 )
        return Lit0;
    if ( Lit0 == Abc_LitNot(Lit1) )
        return Gia_ManHashXor( p, pSelects[iVar], Lit0 );
    // Keep the branch phases so other roots can reuse the gated cofactors.
    Lit0 = Gia_ManHashAnd( p, Abc_LitNot(pSelects[iVar]), Lit0 );
    Lit1 = Gia_ManHashAnd( p, pSelects[iVar], Lit1 );
    return Gia_ManHashOr( p, Lit0, Lit1 );
}

// Depth is intrinsic to a node, so only freshly appended nodes need levels.
static int Gia_MshannonDepth( Gia_Man_t * p, Vec_Int_t * vDepths, Vec_Int_t * vRoots )
{
    Gia_Obj_t * pObj;
    int i, Lit, Depth = 0;
    for ( i = Vec_IntSize(vDepths); i < Gia_ManObjNum(p); ++i )
    {
        int Level = 0;
        pObj = Gia_ManObj( p, i );
        if ( Gia_ObjIsAnd(pObj) )
            Level = 1 + Abc_MaxInt( Vec_IntEntry(vDepths, Gia_ObjFaninId0(pObj, i)),
                                    Vec_IntEntry(vDepths, Gia_ObjFaninId1(pObj, i)) );
        Vec_IntPush( vDepths, Level );
    }
    Vec_IntForEachEntry( vRoots, Lit, i )
        Depth = Abc_MaxInt( Depth, Vec_IntEntry(vDepths, Abc_Lit2Var(Lit)) );
    return Depth;
}

// Only count the union of the cones of the current ordering's roots.
static int Gia_MshannonArea( Gia_Man_t * p, Vec_Int_t * vRoots, Vec_Int_t * vStack, int Limit )
{
    Gia_Obj_t * pObj;
    int i, Lit, iObj, nAnds = 0;
    Gia_ManIncrementTravId( p );
    Vec_IntClear( vStack );
    Vec_IntForEachEntry( vRoots, Lit, i )
        Vec_IntPush( vStack, Abc_Lit2Var(Lit) );
    while ( Vec_IntSize(vStack) )
    {
        iObj = Vec_IntPop( vStack );
        pObj = Gia_ManObj( p, iObj );
        if ( !Gia_ObjIsAnd(pObj) || Gia_ObjUpdateTravIdCurrent(p, pObj) )
            continue;
        if ( ++nAnds > Limit )
            break;
        Vec_IntPush( vStack, Gia_ObjFaninId0(pObj, iObj) );
        Vec_IntPush( vStack, Gia_ObjFaninId1(pObj, iObj) );
    }
    return nAnds;
}

static int Gia_MshannonTryOrder( Gia_MshannonSearch_t * pSearch, const int * pTable,
                                const int * pVars, const int * pSelects, const int * pOrder,
                                int nVars, int nOutputs )
{
    Gia_Man_t * pWork = pSearch->pWork;
    int i, nAnds, nAndLimit, Depth;
    if ( Abc_ClockHr() >= pSearch->Deadline )
        return 0;
    Vec_IntClear( pSearch->vRoots );
    for ( i = 0; i < nOutputs; ++i )
        Vec_IntPush( pSearch->vRoots, Gia_MshannonBuild_rec(pWork, pTable+i, nOutputs,
                                                          pSelects, pOrder, nVars) );
    ++pSearch->nOrders;
    if ( Gia_ManAndNum(pWork) > GIA_MSHANNON_MAX_GENERATED )
        return 0;
    Depth = Gia_MshannonDepth( pWork, pSearch->vDepths, pSearch->vRoots );
    if ( pSearch->nMaxDepth >= 0 && Depth > pSearch->nMaxDepth )
        return 1;

    // The original must improve strictly in area. Depth breaks ties among gains.
    nAndLimit = pSearch->nBestAnds;
    if ( !pSearch->pBest || Depth >= pSearch->nBestDepth )
        --nAndLimit;
    nAnds = Gia_MshannonArea( pWork, pSearch->vRoots, pSearch->vStack, nAndLimit );
    if ( nAnds > nAndLimit )
        return 1;

    Gia_ManStopP( &pSearch->pBest );
    pSearch->pBest = Gia_ManDupDfsLitArray( pWork, pSearch->vRoots );
    pSearch->nBestAnds = nAnds;
    pSearch->nBestDepth = Depth;
    assert( Gia_ManAndNum(pSearch->pBest) == nAnds );
    if ( pSearch->fVerbose )
    {
        int nTerms = nOutputs << nVars;
        int nSimple = 0;
        for ( i = 0; i < nTerms; ++i )
            nSimple += Abc_Lit2Var(pTable[i]) <= Gia_ManPiNum(pWork);
        Abc_Print( 1, "mshannon: candidate %d ANDs / %d levels, %d/%d literal terminals, PI order (0-based):",
                   nAnds, Depth, nSimple, nTerms );
        for ( i = 0; i < nVars; ++i )
            Abc_Print( 1, " %d", pVars[pOrder[i]] );
        Abc_Print( 1, "\n" );
    }
    return 1;
}

// The final permutation is reverse order. Try it second, then enumerate the rest.
static int Gia_MshannonNextOrder( int * pOrder, int nVars )
{
    int i = nVars - 2, j, k, Temp;
    while ( i >= 0 && pOrder[i] > pOrder[i+1] )
        --i;
    if ( i < 0 )
        return 0;
    for ( j = nVars - 1; pOrder[j] < pOrder[i]; --j )
        {}
    Temp = pOrder[i];
    pOrder[i] = pOrder[j];
    pOrder[j] = Temp;
    for ( j = i + 1, k = nVars - 1; j < k; ++j, --k )
    {
        Temp = pOrder[j];
        pOrder[j] = pOrder[k];
        pOrder[k] = Temp;
    }
    return 1;
}

static int Gia_MshannonTrySet( Gia_Man_t * p, Gia_MshannonSearch_t * pSearch,
                              const int * pVars, int nVars, int * pTable, int * pMap )
{
    int pSelects[GIA_MSHANNON_MAX_VARS], pOrder[GIA_MSHANNON_MAX_VARS];
    int pReverse[GIA_MSHANNON_MAX_VARS];
    int i, fWithinBudget, nOutputs = Gia_ManPoNum( p );
    pSearch->pWork = Gia_ManStart( Gia_ManObjNum(p) );
    Gia_ManHashStart( pSearch->pWork );
    Vec_IntClear( pSearch->vDepths );
    fWithinBudget = Gia_MshannonCofactors( p, pSearch, pVars, nVars, pTable, pMap );
    if ( !fWithinBudget )
        goto finish;
    for ( i = 0; i < nVars; ++i )
    {
        pSelects[i] = Gia_ManCiLit( pSearch->pWork, pVars[i] );
        pOrder[i] = i;
        pReverse[i] = nVars - 1 - i;
    }
    fWithinBudget = Gia_MshannonTryOrder( pSearch, pTable, pVars, pSelects, pOrder, nVars, nOutputs );
    if ( fWithinBudget && nVars > 1 )
        fWithinBudget = Gia_MshannonTryOrder( pSearch, pTable, pVars, pSelects, pReverse, nVars, nOutputs );
    while ( fWithinBudget && Gia_MshannonNextOrder(pOrder, nVars) )
    {
        if ( memcmp(pOrder, pReverse, nVars * sizeof(int)) == 0 )
            break;
        fWithinBudget = Gia_MshannonTryOrder( pSearch, pTable, pVars, pSelects, pOrder, nVars, nOutputs );
    }
finish:
    Gia_ManHashStop( pSearch->pWork );
    Gia_ManStopP( &pSearch->pWork );
    return fWithinBudget;
}

Gia_Man_t * Gia_ManMshannon( Gia_Man_t * p, const Gia_MshannonPars_t * pPars )
{
    Gia_MshannonSearch_t Search = {0};
    Gia_Man_t * pPlain;
    int pRank[GIA_MSHANNON_TOP_VARS], pVars[GIA_MSHANNON_MAX_VARS];
    unsigned pSets[GIA_MSHANNON_MAX_SETS];
    int * pMap, * pTable;
    int i, k, nVars, nRanked, nSets, nOriginal, nDepth;
    int fWithinBudget = 1;
    abctime Start = Abc_ClockHr();
    assert( pPars->nVarsMax >= 1 && pPars->nVarsMax <= GIA_MSHANNON_MAX_VARS );
    assert( pPars->nTimeMs > 0 );
    if ( Gia_ManRegNum(p) || p->pMuxes || Gia_ManXorNum(p) || Gia_ManBufNum(p) ||
         Gia_ManPiNum(p) > GIA_MSHANNON_MAX_PIS || Gia_ManPoNum(p) > GIA_MSHANNON_MAX_POS ||
         Gia_ManAndNum(p) > GIA_MSHANNON_MAX_ANDS )
    {
        if ( pPars->fVerbose )
            Abc_Print( 1, "mshannon: expects a plain combinational AIG with at most %d PIs, %d POs and %d ANDs.\n",
                       GIA_MSHANNON_MAX_PIS, GIA_MSHANNON_MAX_POS, GIA_MSHANNON_MAX_ANDS );
        return NULL;
    }
    if ( !Gia_ManAndNum(p) || !Gia_ManPiNum(p) || !Gia_ManPoNum(p) )
    {
        if ( pPars->fVerbose )
            Abc_Print( 1, "mshannon: no combinational AND cones to resynthesize.\n" );
        return NULL;
    }
    pPlain = Gia_ManCleanup( p );
    nOriginal = Gia_ManAndNum( pPlain );
    nDepth = Gia_ManLevelNum( pPlain );
    nRanked = Gia_MshannonRank( pPlain, pRank );
    nSets = Gia_MshannonSets( nRanked, pPars->nVarsMax, pSets );
    if ( pPars->fVerbose )
        Abc_Print( 1, "mshannon: %d PIs, %d POs, %d ANDs / %d levels, %d ranked PIs, %d sets.\n",
                   Gia_ManPiNum(pPlain), Gia_ManPoNum(pPlain), nOriginal, nDepth, nRanked, nSets );

    Search.vRoots = Vec_IntAlloc( Gia_ManPoNum(pPlain) );
    Search.vDepths = Vec_IntAlloc( Gia_ManObjNum(pPlain) );
    Search.vStack = Vec_IntAlloc( Gia_ManObjNum(pPlain) );
    Search.Deadline = Start + (abctime)pPars->nTimeMs * 1000000;
    Search.nBestAnds = nOriginal;
    Search.nBestDepth = nDepth;
    Search.nMaxDepth = pPars->nLevelMax;
    Search.fVerbose = pPars->fVerbose;
    pMap = ABC_ALLOC( int, Gia_ManObjNum(pPlain) );
    pTable = ABC_ALLOC( int, Gia_ManPoNum(pPlain) << pPars->nVarsMax );
    for ( i = 0; i < nSets && fWithinBudget; ++i )
    {
        nVars = 0;
        for ( k = 0; k < nRanked; ++k )
            if ( (pSets[i] >> k) & 1 )
                pVars[nVars++] = pRank[k];
        assert( nVars > 0 && nVars <= pPars->nVarsMax );
        fWithinBudget = Gia_MshannonTrySet( pPlain, &Search, pVars, nVars, pTable, pMap );
    }
    fWithinBudget = fWithinBudget && Abc_ClockHr() < Search.Deadline;
    if ( !fWithinBudget )
        Gia_ManStopP( &Search.pBest );
    if ( pPars->fVerbose )
        Abc_Print( 1, "mshannon: tried %d orders in %.3f sec; %s.\n", Search.nOrders,
                   (Abc_ClockHr() - Start) / 1.0e9, !fWithinBudget ? "resource limit; unchanged" :
                       Search.pBest ? "selected a candidate" : "no admissible area gain" );
    ABC_FREE( pMap );
    ABC_FREE( pTable );
    Vec_IntFree( Search.vRoots );
    Vec_IntFree( Search.vDepths );
    Vec_IntFree( Search.vStack );
    Gia_ManStop( pPlain );
    return Search.pBest;
}

ABC_NAMESPACE_IMPL_END
