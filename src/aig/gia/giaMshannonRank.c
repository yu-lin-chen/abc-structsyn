/**CFile****************************************************************

  FileName    [giaMshannonRank.c]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [GIA-based logic synthesis.]

  Synopsis    [Structural support ranking for Shannon resynthesis.]

***********************************************************************/

#include "giaMshannon.h"

ABC_NAMESPACE_IMPL_START

int Gia_MshannonRank( Gia_Man_t * p, int * pVars )
{
    int nPis = Gia_ManPiNum( p );
    int nWords = (nPis + 63) / 64;
    int pFreq[GIA_MSHANNON_MAX_PIS] = { 0 };
    int nRanked = 0;
    Gia_Obj_t * pObj;
    word * pSupport;
    int i, k;

    assert( Gia_ManRegNum(p) == 0 && nPis <= GIA_MSHANNON_MAX_PIS );
    if ( nPis == 0 )
        return 0;
    pSupport = ABC_CALLOC( word, (size_t)Gia_ManObjNum(p) * nWords );

    Gia_ManForEachPi( p, pObj, i )
    {
        word * pRow = pSupport + Gia_ObjId(p, pObj) * nWords;
        pRow[i / 64] = (word)1 << (i % 64);
    }
    Gia_ManForEachAnd( p, pObj, i )
    {
        word * pRow = pSupport + i * nWords;
        word * pLeft = pSupport + Gia_ObjFaninId0(pObj, i) * nWords;
        word * pRight = pSupport + Gia_ObjFaninId1(pObj, i) * nWords;
        for ( k = 0; k < nWords; k++ )
            pRow[k] = pLeft[k] | pRight[k];
    }
    Gia_ManForEachPo( p, pObj, i )
    {
        word * pRow = pSupport + Gia_ObjFaninId0p(p, pObj) * nWords;
        for ( k = 0; k < nPis; k++ )
            pFreq[k] += (int)((pRow[k / 64] >> (k % 64)) & 1);
    }
    ABC_FREE( pSupport );

    // Prefer variables that occur in more output supports. Ties use PI order.
    while ( nRanked < GIA_MSHANNON_TOP_VARS )
    {
        int iBest = -1;
        int BestFreq = 0;
        for ( i = 0; i < nPis; i++ )
            if ( pFreq[i] > BestFreq )
            {
                iBest = i;
                BestFreq = pFreq[i];
            }
        if ( iBest < 0 )
            break;
        pVars[nRanked++] = iBest;
        pFreq[iBest] = 0;
    }
    return nRanked;
}

static void Gia_MshannonAddSet( unsigned Mask, unsigned * pSets, int * pnSets,
                               unsigned char * pSeen )
{
    if ( *pnSets >= GIA_MSHANNON_MAX_SETS || pSeen[Mask] )
        return;
    pSeen[Mask] = 1;
    pSets[(*pnSets)++] = Mask;
}

int Gia_MshannonSets( int nVars, int nVarsMax, unsigned * pSets )
{
    unsigned char pSeen[1u << GIA_MSHANNON_TOP_VARS] = { 0 };
    int nSets = 0;
    int nTop = Abc_MinInt( nVars, nVarsMax );
    unsigned TopMask = (1u << nTop) - 1u;
    int i, k, j;

    assert( nVars >= 0 && nVars <= GIA_MSHANNON_TOP_VARS );
    assert( nVarsMax >= 0 && nVarsMax <= GIA_MSHANNON_MAX_VARS );
    if ( nTop == 0 )
        return 0;

    // Try the top-ranked prefix and every one-variable omission among the
    // first nTop+1 candidates. A highly shared data PI can rank like a control.
    Gia_MshannonAddSet( TopMask, pSets, &nSets, pSeen );
    if ( nTop < nVars )
        for ( i = nTop - 1; i >= 0; i-- )
            Gia_MshannonAddSet( (TopMask ^ (1u << i)) | (1u << nTop),
                                pSets, &nSets, pSeen );

    // Consider smaller prefixes and single variables before wider substitutions.
    for ( k = nTop - 1; k > 0; k-- )
        Gia_MshannonAddSet( (1u << k) - 1u, pSets, &nSets, pSeen );
    for ( i = 0; i < nVars; i++ )
        Gia_MshannonAddSet( 1u << i, pSets, &nSets, pSeen );

    for ( i = 2; i < nVars && nSets < GIA_MSHANNON_MAX_SETS; i++ )
        for ( k = Abc_MinInt(nTop, i); k >= 2; k-- )
        {
            unsigned Prefix = (1u << k) - 1u;
            for ( j = k - 1; j >= 0; j-- )
                Gia_MshannonAddSet( (Prefix ^ (1u << j)) | (1u << i),
                                    pSets, &nSets, pSeen );
        }
    return nSets;
}

ABC_NAMESPACE_IMPL_END
