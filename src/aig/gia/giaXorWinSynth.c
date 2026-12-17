/**CFile****************************************************************

  FileName    [giaXorWinSynth.c]

  Synopsis    [Linear synthesis by transposition for XOR windows.]

***********************************************************************/

#include "giaXorWin.h"

ABC_NAMESPACE_IMPL_START

typedef struct Gia_XorWinSlp_t_ Gia_XorWinSlp_t;
struct Gia_XorWinSlp_t_
{
    int nBasis;
    int nNodes;
    int nQueue;
    int * pIndex;
    int * pFan0;
    int * pFan1;
    unsigned * pQueue;
    const unsigned char * pTarget;
};

// The transpose has one basis vector per window output.  Instead of
// independently synthesizing each column, try to reach every target mask
// by adding a reusable two-bit form to an already available mask.
static int Gia_XorWinSlpAdd( Gia_XorWinSlp_t * p, unsigned uMask,
                            unsigned uMask0, unsigned uMask1 )
{
    int iNode = p->pIndex[uMask];
    assert( uMask && uMask == (uMask0 ^ uMask1) );
    if ( iNode >= 0 )
        return iNode;
    assert( p->pIndex[uMask0] >= 0 && p->pIndex[uMask1] >= 0 );
    iNode = p->nNodes++;
    p->pIndex[uMask] = iNode;
    p->pFan0[iNode] = p->pIndex[uMask0];
    p->pFan1[iNode] = p->pIndex[uMask1];
    if ( p->pTarget[uMask] )
        p->pQueue[p->nQueue++] = uMask;
    return iNode;
}

static void Gia_XorWinSlpGrow( Gia_XorWinSlp_t * p, const unsigned * pPairs,
                               int nPairs, int * pHead )
{
    for ( ; *pHead < p->nQueue; ++*pHead )
    {
        unsigned uMask = p->pQueue[*pHead];
        int i;
        for ( i = 0; i < nPairs; ++i )
        {
            unsigned uNew = uMask ^ pPairs[i];
            if ( p->pTarget[uNew] && p->pIndex[uNew] < 0 )
                Gia_XorWinSlpAdd( p, uNew, uMask, pPairs[i] );
        }
    }
}

// Complete masks that the dictionary did not reach.  This also covers
// arbitrary matrices with even, singleton, duplicate, and zero columns.
static void Gia_XorWinSlpComplete( Gia_XorWinSlp_t * p, unsigned uMask,
                                   const unsigned * pPairs, int nPairs )
{
    unsigned uBits, uBit;
    int i;
    if ( !uMask || p->pIndex[uMask] >= 0 )
        return;
    for ( uBits = uMask; uBits; uBits ^= uBit )
    {
        uBit = uBits & -uBits;
        if ( p->pIndex[uMask ^ uBit] >= 0 )
        {
            Gia_XorWinSlpAdd( p, uMask, uMask ^ uBit, uBit );
            return;
        }
    }
    for ( i = 0; i < nPairs; ++i )
        if ( (uMask & pPairs[i]) == pPairs[i] && p->pIndex[uMask ^ pPairs[i]] >= 0 )
        {
            Gia_XorWinSlpAdd( p, uMask, uMask ^ pPairs[i], pPairs[i] );
            return;
        }
    uBit = uMask & -uMask;
    Gia_XorWinSlpComplete( p, uMask ^ uBit, pPairs, nPairs );
    Gia_XorWinSlpAdd( p, uMask, uMask ^ uBit, uBit );
}

static int Gia_XorWinSlpPairs( unsigned * pPairs, int nBasis, int iTrial )
{
    int i, iCenter, iIsolate, nPairs = 0;
    int nStars = nBasis * (nBasis - 1);
    if ( nBasis < 2 || iTrial == 3 )
        return 0;
    if ( iTrial == 0 || iTrial >= 3 + nStars )
    {
        int iSplit = nBasis / 2;
        int iRotate = iTrial ? (iTrial - nStars - 2) % nBasis : 0;
        // When the basis is even, prefer two even paths.  Their edges
        // include a perfect matching, useful for dense odd-column families.
        if ( !(nBasis & 1) && (iSplit & 1) && iSplit > 1 )
            --iSplit;
        for ( i = 1; i < nBasis; ++i )
            if ( i != iSplit )
                pPairs[nPairs++] = (1u << ((i - 1 + iRotate) % nBasis)) |
                                   (1u << ((i + iRotate) % nBasis));
        return nPairs;
    }
    if ( iTrial == 2 )
    {
        iIsolate = -1;
        iCenter = 0;
    }
    else
    {
        int iStar = iTrial == 1 ? 0 : iTrial - 3;
        iIsolate = iStar / (nBasis - 1);
        iCenter = iStar % (nBasis - 1);
        if ( iCenter >= iIsolate )
            ++iCenter;
    }
    for ( i = 0; i < nBasis; ++i )
        if ( i != iIsolate && i != iCenter )
            pPairs[nPairs++] = (1u << iCenter) | (1u << i);
    return nPairs;
}

static int Gia_XorWinSlpCount( const Gia_XorWinSlp_t * p, const int * pTaps,
                               int nInputs, int * pRefs, int * pLevels, int * pDepth )
{
    int i, k, nXors = 0;
    memset( pRefs, 0, sizeof(int) * p->nNodes );
    memset( pLevels, 0, sizeof(int) * p->nNodes );
    for ( i = 0; i < nInputs; ++i )
        if ( pTaps[i] >= 0 )
            ++pRefs[pTaps[i]];
    *pDepth = 0;
    for ( i = p->nNodes - 1; i >= 0; --i )
    {
        if ( !pRefs[i] )
            continue;
        nXors += pRefs[i] - 1;
        for ( k = pRefs[i] - 1; k; k >>= 1 )
            ++pLevels[i];
        if ( i >= p->nBasis )
        {
            ++pRefs[p->pFan0[i]];
            ++pRefs[p->pFan1[i]];
            pLevels[p->pFan0[i]] = Abc_MaxInt( pLevels[p->pFan0[i]], pLevels[i] );
            pLevels[p->pFan1[i]] = Abc_MaxInt( pLevels[p->pFan1[i]], pLevels[i] );
        }
        else
            *pDepth = Abc_MaxInt( *pDepth, pLevels[i] );
    }
    return nXors;
}

// Reverse every dependency.  A former fanout becomes an XOR reduction,
// and every original window input contributes at its corresponding tap.
static void Gia_XorWinSlpEmit( Gia_Man_t * pNew, const Gia_XorWinSlp_t * p,
                               const int * pTaps, const int * pLeaves, int nInputs,
                               const int * pRefs, int * pResult )
{
    int i, k, nTerms, nTotal = 0;
    int * pStarts = ABC_ALLOC( int, p->nNodes );
    int * pNext = ABC_ALLOC( int, p->nNodes );
    int * pTerms;
    for ( i = 0; i < p->nNodes; ++i )
    {
        pNext[i] = pStarts[i] = nTotal;
        nTotal += pRefs[i];
    }
    pTerms = ABC_ALLOC( int, nTotal + 1 );
    for ( i = 0; i < nInputs; ++i )
        if ( pTaps[i] >= 0 )
            pTerms[pNext[pTaps[i]]++] = pLeaves[i];
    for ( i = p->nNodes - 1; i >= 0; --i )
    {
        int * pLit = pTerms + pStarts[i];
        int iLit = 0;
        assert( pNext[i] - pStarts[i] == pRefs[i] );
        nTerms = pRefs[i];
        if ( nTerms )
        {
            while ( nTerms > 1 )
            {
                for ( k = 0; k + 1 < nTerms; k += 2 )
                    pLit[k / 2] = Gia_ManHashXor( pNew, pLit[k], pLit[k + 1] );
                if ( nTerms & 1 )
                    pLit[nTerms / 2] = pLit[nTerms - 1];
                nTerms = (nTerms + 1) / 2;
            }
            iLit = pLit[0];
        }
        if ( i < p->nBasis )
            pResult[i] = iLit;
        else if ( pRefs[i] )
        {
            pTerms[pNext[p->pFan0[i]]++] = iLit;
            pTerms[pNext[p->pFan1[i]]++] = iLit;
        }
    }
    ABC_FREE( pStarts );
    ABC_FREE( pNext );
    ABC_FREE( pTerms );
}

int Gia_XorWinSynthesize( Gia_Man_t * pNew, const int * pLeaves, const unsigned * pCols,
                          int nInputs, int nOutputs, int nTrials, int * pResult )
{
    Gia_XorWinSlp_t Slp = {0}, Best = {0};
    int i, iTrial, nMasks, nPairs, iHead, nDepth, nXors;
    int nBestXors = ABC_INFINITY, nBestDepth = ABC_INFINITY;
    unsigned pPairs[16];
    unsigned char * pTarget;
    int * pRefs, * pLevels, * pTaps, * pBestTaps;
    if ( nOutputs < 1 || nOutputs > 16 || nInputs < 0 )
        return 0;
    nMasks = 1 << nOutputs;
    for ( i = 0; i < nInputs; ++i )
        if ( pCols[i] >= (unsigned)nMasks )
            return 0;
    pTarget = ABC_CALLOC( unsigned char, nMasks );
    for ( i = 0; i < nInputs; ++i )
        if ( pCols[i] )
            pTarget[pCols[i]] = 1;
    Slp.nBasis = Best.nBasis = nOutputs;
    Slp.pTarget = pTarget;
    Slp.pIndex = ABC_ALLOC( int, nMasks );
    Slp.pFan0 = ABC_ALLOC( int, nMasks );
    Slp.pFan1 = ABC_ALLOC( int, nMasks );
    Slp.pQueue = ABC_ALLOC( unsigned, nMasks );
    Best.pFan0 = ABC_ALLOC( int, nMasks );
    Best.pFan1 = ABC_ALLOC( int, nMasks );
    pRefs = ABC_ALLOC( int, nMasks );
    pLevels = ABC_ALLOC( int, nMasks );
    pTaps = ABC_ALLOC( int, nInputs + 1 );
    pBestTaps = ABC_ALLOC( int, nInputs + 1 );
    nTrials = Abc_MaxInt( 1, Abc_MinInt(nTrials, 3 + nOutputs * nOutputs) );
    for ( iTrial = 0; iTrial < nTrials; ++iTrial )
    {
        memset( Slp.pIndex, -1, sizeof(int) * nMasks );
        Slp.nNodes = Slp.nQueue = nOutputs;
        for ( i = 0; i < nOutputs; ++i )
        {
            Slp.pFan0[i] = Slp.pFan1[i] = -1;
            Slp.pIndex[1u << i] = i;
            Slp.pQueue[i] = 1u << i;
        }
        nPairs = Gia_XorWinSlpPairs( pPairs, nOutputs, iTrial );
        for ( i = 0; i < nPairs; ++i )
        {
            unsigned uBit = pPairs[i] & -pPairs[i];
            Gia_XorWinSlpAdd( &Slp, pPairs[i], uBit, pPairs[i] ^ uBit );
            if ( !pTarget[pPairs[i]] )
                Slp.pQueue[Slp.nQueue++] = pPairs[i];
        }
        iHead = 0;
        Gia_XorWinSlpGrow( &Slp, pPairs, nPairs, &iHead );
        for ( i = 0; i < nInputs; ++i )
        {
            Gia_XorWinSlpComplete( &Slp, pCols[i], pPairs, nPairs );
            Gia_XorWinSlpGrow( &Slp, pPairs, nPairs, &iHead );
            pTaps[i] = Slp.pIndex[pCols[i]];
        }
        nXors = Gia_XorWinSlpCount( &Slp, pTaps, nInputs, pRefs, pLevels, &nDepth );
        if ( nXors < nBestXors || (nXors == nBestXors && nDepth < nBestDepth) )
        {
            nBestXors = nXors;
            nBestDepth = nDepth;
            Best.nNodes = Slp.nNodes;
            memcpy( Best.pFan0, Slp.pFan0, sizeof(int) * Slp.nNodes );
            memcpy( Best.pFan1, Slp.pFan1, sizeof(int) * Slp.nNodes );
            memcpy( pBestTaps, pTaps, sizeof(int) * nInputs );
        }
    }
    Gia_XorWinSlpCount( &Best, pBestTaps, nInputs, pRefs, pLevels, &nDepth );
    Gia_XorWinSlpEmit( pNew, &Best, pBestTaps, pLeaves, nInputs, pRefs, pResult );
    ABC_FREE( pTarget );
    ABC_FREE( Slp.pIndex );
    ABC_FREE( Slp.pFan0 );
    ABC_FREE( Slp.pFan1 );
    ABC_FREE( Slp.pQueue );
    ABC_FREE( Best.pFan0 );
    ABC_FREE( Best.pFan1 );
    ABC_FREE( pRefs );
    ABC_FREE( pLevels );
    ABC_FREE( pTaps );
    ABC_FREE( pBestTaps );
    return 1;
}

ABC_NAMESPACE_IMPL_END
