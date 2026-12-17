#ifndef ABC__aig__gia__giaXorWin_h
#define ABC__aig__gia__giaXorWin_h

#include "gia.h"

ABC_NAMESPACE_HEADER_START

typedef struct Gia_XorWindow_t_
{
    Vec_Int_t * vNodes;
    Vec_Int_t * vLeaves;
    Vec_Int_t * vRoots;
} Gia_XorWindow_t;

Vec_Ptr_t * Gia_XorWinFind( Gia_Man_t * pXor, int nMaxInputs,
                            int nMaxOutputs, int nMaxWindows );
void Gia_XorWinFree( Vec_Ptr_t * vWindows );

int Gia_XorWinSynthesize( Gia_Man_t * pNew, const int * pLeaves,
                          const unsigned * pCols, int nInputs,
                          int nOutputs, int nTrials, int * pResult );

Gia_Man_t * Gia_ManXorWindowResyn( Gia_Man_t * p, int nMaxInputs,
                                  int nMaxOutputs, int nMaxWindows,
                                  int nTrials, int fKeepLevels, int fVerbose );

// Sparse plans use the same leaf/root order and output phases as classic windows.
Vec_Int_t * Gia_XorWinSparsePlan( Gia_Man_t * p, Gia_XorWindow_t * pWindow,
                                  const unsigned * pCols, int nRounds, int nMaxLevel, int fVerbose );
int Gia_XorWinSparseEmit( Gia_Man_t * p, const int * pLeaves, int nInputs, int nOutputs,
                          Vec_Int_t * vPlan, int * pResult );
Gia_Man_t * Gia_ManXorWindowResynEx( Gia_Man_t * p, int nMaxInputs, int nMaxOutputs,
                                    int nMaxWindows, int nTrials, int fKeepLevels,
                                    int fVerbose, int nRounds, int nMaxLevel );

// Automatic selection: nMaxOutputs == 0 keeps the native 12/24 output limits.
// nRounds == 0 compares only the two fast candidates.
Gia_Man_t * Gia_ManXorWindowResynAuto( Gia_Man_t * p, int nMaxInputs, int nMaxOutputs,
                                      int nMaxWindows, int nTrials, int fKeepLevels,
                                      int fVerbose, int nRounds, int nMaxLevel );

ABC_NAMESPACE_HEADER_END

#endif
