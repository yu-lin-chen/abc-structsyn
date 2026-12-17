/**CFile****************************************************************

  FileName    [giaXorWinFind.c]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [GIA-based logic synthesis.]

  Synopsis    [Discovery and grouping of native XOR windows.]

***********************************************************************/

#include "giaXorWin.h"

ABC_NAMESPACE_IMPL_START

typedef struct Xwf_Context_t_
{
    Gia_Man_t * pGia;
    int * pMember;
    int * pInsideRefs;
    int nMaxInputs;
    int nMaxOutputs;
    Vec_Ptr_t * vWindows;
} Xwf_Context_t;

static Gia_XorWindow_t * Xwf_WindowAlloc( int nNodes )
{
    Gia_XorWindow_t * p = ABC_ALLOC( Gia_XorWindow_t, 1 );
    p->vNodes = Vec_IntAlloc( nNodes );
    p->vLeaves = Vec_IntAlloc( 16 );
    p->vRoots = Vec_IntAlloc( 4 );
    return p;
}

static void Xwf_WindowFree( Gia_XorWindow_t * p )
{
    Vec_IntFree( p->vNodes );
    Vec_IntFree( p->vLeaves );
    Vec_IntFree( p->vRoots );
    ABC_FREE( p );
}

void Gia_XorWinFree( Vec_Ptr_t * vWindows )
{
    Gia_XorWindow_t * p;
    int i;
    Vec_PtrForEachEntry( Gia_XorWindow_t *, vWindows, p, i )
        if ( p != NULL )
            Xwf_WindowFree( p );
    Vec_PtrFree( vWindows );
}

static int Xwf_Find( int * pParents, int iObj )
{
    while ( pParents[iObj] != iObj )
    {
        pParents[iObj] = pParents[pParents[iObj]];
        iObj = pParents[iObj];
    }
    return iObj;
}

static void Xwf_Union( int * pParents, int * pSizes, int iFirst, int iSecond )
{
    int iA = Xwf_Find( pParents, iFirst );
    int iB = Xwf_Find( pParents, iSecond );
    if ( iA == iB )
        return;
    if ( pSizes[iA] < pSizes[iB] )
    {
        int iTemp = iA;
        iA = iB;
        iB = iTemp;
    }
    pParents[iB] = iA;
    pSizes[iA] += pSizes[iB];
}

static int Xwf_LastLeaf( const Gia_XorWindow_t * p )
{
    return Vec_IntSize(p->vLeaves) ? Vec_IntEntryLast(p->vLeaves) : 0;
}

/* A window can be emitted when all its inputs have been copied and
   before its first exported signal is needed in a topological walk. */
static int Xwf_IsReady( const Gia_XorWindow_t * p )
{
    return Xwf_LastLeaf(p) < Vec_IntEntry(p->vRoots, 0);
}

static void Xwf_Collect( Xwf_Context_t * p, const int * pIds, int nIds )
{
    Gia_XorWindow_t * pWin = Xwf_WindowAlloc( nIds );
    int i, k, iObj;
    for ( i = 0; i < nIds; i++ )
    {
        p->pMember[pIds[i]] = 1;
        Vec_IntPush( pWin->vNodes, pIds[i] );
    }
    for ( i = 0; i < nIds; i++ )
    {
        Gia_Obj_t * pObj = Gia_ManObj( p->pGia, pIds[i] );
        for ( k = 0; k < 2; k++ )
        {
            int iFan = Gia_ObjFaninId( pObj, pIds[i], k );
            if ( p->pMember[iFan] )
                ++p->pInsideRefs[iFan];
            else if ( iFan != 0 )
                Vec_IntPush( pWin->vLeaves, iFan );
        }
    }
    for ( i = 0; i < nIds; i++ )
    {
        iObj = pIds[i];
        if ( p->pInsideRefs[iObj] < Gia_ObjRefNumId( p->pGia, iObj ) )
            Vec_IntPush( pWin->vRoots, iObj );
        p->pInsideRefs[iObj] = 0;
        p->pMember[iObj] = 0;
    }
    Vec_IntUniqify( pWin->vLeaves );
    if ( Vec_IntSize(pWin->vRoots) == 0 )
    {
        Xwf_WindowFree( pWin );
        return;
    }
    if ( Vec_IntSize(pWin->vLeaves) <= p->nMaxInputs &&
         Vec_IntSize(pWin->vRoots) <= p->nMaxOutputs && Xwf_IsReady(pWin) )
    {
        Vec_PtrPush( p->vWindows, pWin );
        return;
    }
    Xwf_WindowFree( pWin );
    /* A split exposes the XOR gates consumed by later pieces as outputs. */
    if ( nIds > 1 )
    {
        int nLeft = nIds / 2;
        Xwf_Collect( p, pIds, nLeft );
        Xwf_Collect( p, pIds + nLeft, nIds - nLeft );
    }
}

static int Xwf_Compare( const void * pA, const void * pB )
{
    const Gia_XorWindow_t * p = *(Gia_XorWindow_t * const *)pA;
    const Gia_XorWindow_t * q = *(Gia_XorWindow_t * const *)pB;
    if ( Vec_IntSize(p->vNodes) != Vec_IntSize(q->vNodes) )
        return Vec_IntSize(q->vNodes) - Vec_IntSize(p->vNodes);
    return Vec_IntEntry(p->vNodes, 0) - Vec_IntEntry(q->vNodes, 0);
}

static int Xwf_SharedLeaves( Vec_Int_t * vA, Vec_Int_t * vB )
{
    int i = 0, k = 0, nShared = 0;
    while ( i < Vec_IntSize(vA) && k < Vec_IntSize(vB) )
    {
        int iA = Vec_IntEntry(vA, i);
        int iB = Vec_IntEntry(vB, k);
        if ( iA < iB )
            ++i;
        else if ( iA > iB )
            ++k;
        else
        {
            ++i;
            ++k;
            ++nShared;
        }
    }
    return nShared;
}

static int Xwf_ShareScore( const Gia_XorWindow_t * p, const Gia_XorWindow_t * q,
                           int nMaxInputs, int nMaxOutputs )
{
    int nShared;
    if ( Vec_IntSize(p->vRoots) + Vec_IntSize(q->vRoots) > nMaxOutputs )
        return 0;
    if ( Abc_MaxInt(Xwf_LastLeaf(p), Xwf_LastLeaf(q)) >=
         Abc_MinInt(Vec_IntEntry(p->vRoots, 0), Vec_IntEntry(q->vRoots, 0)) )
        return 0;
    nShared = Xwf_SharedLeaves( p->vLeaves, q->vLeaves );
    return Vec_IntSize(p->vLeaves) + Vec_IntSize(q->vLeaves) - nShared <= nMaxInputs
        ? nShared : 0;
}

static void Xwf_Merge( Gia_XorWindow_t * p, Gia_XorWindow_t * q )
{
    /* Readiness also rules out an input of one window being exported by
       the other, so the window interfaces combine by set union. */
    Vec_IntAppend( p->vNodes, q->vNodes );
    Vec_IntAppend( p->vLeaves, q->vLeaves );
    Vec_IntAppend( p->vRoots, q->vRoots );
    Vec_IntSort( p->vNodes, 0 );
    Vec_IntUniqify( p->vLeaves );
    Vec_IntSort( p->vRoots, 0 );
    Xwf_WindowFree( q );
}

static Vec_Ptr_t * Xwf_Group( Xwf_Context_t * p, int nMaxWindows )
{
    Vec_Ptr_t * vResult = Vec_PtrAlloc( Vec_PtrSize(p->vWindows) );
    Vec_Int_t * vIndexWin = Vec_IntAlloc( 16 );
    Vec_Int_t * vIndexNext = Vec_IntAlloc( 16 );
    int * pHead = ABC_ALLOC( int, Gia_ManObjNum(p->pGia) );
    int * pStamp = ABC_CALLOC( int, Vec_PtrSize(p->vWindows) );
    int i, k, iLeaf, iStamp = 0;
    memset( pHead, 0xFF, sizeof(int) * Gia_ManObjNum(p->pGia) );
    Vec_PtrSort( p->vWindows, Xwf_Compare );
    /* Inverted support index, with bigger candidate donors first. */
    for ( i = Vec_PtrSize(p->vWindows) - 1; i >= 0; i-- )
    {
        Gia_XorWindow_t * pWin = (Gia_XorWindow_t *)Vec_PtrEntry( p->vWindows, i );
        Vec_IntForEachEntry( pWin->vLeaves, iLeaf, k )
        {
            Vec_IntPush( vIndexNext, pHead[iLeaf] );
            pHead[iLeaf] = Vec_IntSize( vIndexWin );
            Vec_IntPush( vIndexWin, i );
        }
    }
    for ( i = 0; i < Vec_PtrSize(p->vWindows); i++ )
    {
        Gia_XorWindow_t * pWin = (Gia_XorWindow_t *)Vec_PtrEntry( p->vWindows, i );
        if ( pWin == NULL )
            continue;
        while ( Vec_IntSize(pWin->vRoots) < p->nMaxOutputs )
        {
            int iBest = -1, nBest = 0, nSeen = 0;
            ++iStamp;
            Vec_IntForEachEntry( pWin->vLeaves, iLeaf, k )
            {
                int j;
                if ( nSeen == 512 )
                    break;
                /* The index is ordered by window; retire earlier seeds once. */
                while ( pHead[iLeaf] >= 0 &&
                        Vec_IntEntry(vIndexWin, pHead[iLeaf]) <= i )
                    pHead[iLeaf] = Vec_IntEntry( vIndexNext, pHead[iLeaf] );
                /* Bound searches around control signals with very high fanout. */
                for ( j = pHead[iLeaf]; j >= 0 && nSeen < 512; j = Vec_IntEntry(vIndexNext, j) )
                {
                    int iDonor = Vec_IntEntry( vIndexWin, j );
                    int nScore;
                    Gia_XorWindow_t * pDonor;
                    if ( pStamp[iDonor] == iStamp )
                        continue;
                    pStamp[iDonor] = iStamp;
                    pDonor = (Gia_XorWindow_t *)Vec_PtrEntry( p->vWindows, iDonor );
                    if ( pDonor == NULL )
                        continue;
                    ++nSeen;
                    nScore = Xwf_ShareScore( pWin, pDonor, p->nMaxInputs, p->nMaxOutputs );
                    if ( nScore > nBest )
                    {
                        nBest = nScore;
                        iBest = iDonor;
                    }
                }
            }
            if ( iBest < 0 )
                break;
            Xwf_Merge( pWin, (Gia_XorWindow_t *)Vec_PtrEntry(p->vWindows, iBest) );
            Vec_PtrWriteEntry( p->vWindows, iBest, NULL );
        }
        Vec_PtrPush( vResult, pWin );
    }
    ABC_FREE( pHead );
    ABC_FREE( pStamp );
    Vec_IntFree( vIndexWin );
    Vec_IntFree( vIndexNext );
    Vec_PtrSort( vResult, Xwf_Compare );
    if ( nMaxWindows > 0 && nMaxWindows < Vec_PtrSize(vResult) )
    {
        for ( i = nMaxWindows; i < Vec_PtrSize(vResult); i++ )
            Xwf_WindowFree( (Gia_XorWindow_t *)Vec_PtrEntry(vResult, i) );
        Vec_PtrShrink( vResult, nMaxWindows );
    }
    return vResult;
}

Vec_Ptr_t * Gia_XorWinFind( Gia_Man_t * pXor, int nMaxInputs,
                           int nMaxOutputs, int nMaxWindows )
{
    Xwf_Context_t Context;
    Vec_Ptr_t * vResult;
    Vec_Wec_t * vComps;
    Vec_Int_t * vComp;
    Gia_Obj_t * pObj;
    int * pParents, * pSizes, * pCompIds;
    int i, k, nObjs = Gia_ManObjNum(pXor);
    Context.vWindows = Vec_PtrAlloc( 16 );
    if ( Gia_ManXorNum(pXor) == 0 )
        return Context.vWindows;
    pParents = ABC_ALLOC( int, nObjs );
    pSizes = ABC_ALLOC( int, nObjs );
    pCompIds = ABC_ALLOC( int, nObjs );
    memset( pCompIds, 0xFF, sizeof(int) * nObjs );
    Gia_ManForEachAnd( pXor, pObj, i )
        if ( Gia_ObjIsXor(pObj) )
        {
            pParents[i] = i;
            pSizes[i] = 1;
            for ( k = 0; k < 2; k++ )
            {
                int iFan = Gia_ObjFaninId( pObj, i, k );
                if ( Gia_ObjIsXor( Gia_ManObj(pXor, iFan) ) )
                    Xwf_Union( pParents, pSizes, i, iFan );
            }
        }
    vComps = Vec_WecAlloc( 16 );
    Gia_ManForEachAnd( pXor, pObj, i )
        if ( Gia_ObjIsXor(pObj) )
        {
            int iRep = Xwf_Find( pParents, i );
            if ( pCompIds[iRep] < 0 )
            {
                pCompIds[iRep] = Vec_WecSize( vComps );
                Vec_WecPushLevel( vComps );
            }
            Vec_WecPush( vComps, pCompIds[iRep], i );
        }
    ABC_FREE( pParents );
    ABC_FREE( pSizes );
    ABC_FREE( pCompIds );
    if ( pXor->pRefs == NULL )
        Gia_ManCreateRefs( pXor );
    Context.pGia = pXor;
    Context.pMember = ABC_CALLOC( int, nObjs );
    Context.pInsideRefs = ABC_CALLOC( int, nObjs );
    Context.nMaxInputs = nMaxInputs;
    Context.nMaxOutputs = nMaxOutputs;
    Vec_WecForEachLevel( vComps, vComp, i )
        Xwf_Collect( &Context, Vec_IntArray(vComp), Vec_IntSize(vComp) );
    Vec_WecFree( vComps );
    ABC_FREE( Context.pMember );
    ABC_FREE( Context.pInsideRefs );
    vResult = Xwf_Group( &Context, nMaxWindows );
    Vec_PtrFree( Context.vWindows );
    return vResult;
}

ABC_NAMESPACE_IMPL_END
