#ifndef ABC__aig__gia__giaMshannon_h
#define ABC__aig__gia__giaMshannon_h

#include "gia.h"

ABC_NAMESPACE_HEADER_START

#define GIA_MSHANNON_MAX_PIS   256
#define GIA_MSHANNON_MAX_POS   128
#define GIA_MSHANNON_MAX_ANDS  10000
#define GIA_MSHANNON_TOP_VARS  8
#define GIA_MSHANNON_MAX_VARS  5
#define GIA_MSHANNON_MAX_SETS  32

typedef struct Gia_MshannonPars_t_
{
    int nVarsMax;
    int nTimeMs;
    int nLevelMax;  // -1 allows any depth
    int fVerbose;
} Gia_MshannonPars_t;

// Input is a plain combinational AIG. A NULL result leaves it unchanged.
extern Gia_Man_t * Gia_ManMshannon( Gia_Man_t * p, const Gia_MshannonPars_t * pPars );
extern int Gia_MshannonRank( Gia_Man_t * p, int * pVars );
extern int Gia_MshannonSets( int nVars, int nVarsMax, unsigned * pSets );

ABC_NAMESPACE_HEADER_END

#endif
