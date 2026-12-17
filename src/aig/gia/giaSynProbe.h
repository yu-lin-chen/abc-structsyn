#ifndef ABC__aig__gia__giaSynProbe_h
#define ABC__aig__gia__giaSynProbe_h

#include "gia.h"

ABC_NAMESPACE_HEADER_START

// Optional non-owning input to SOP recognition. The returned private plan
// must be released, and may be applied only to this network's strash.
extern void *      Abc_CubeSynPrepare( Abc_Ntk_t *, int *, int * );
extern void        Abc_CubeSynRelease( void * );
extern Abc_Ntk_t * Abc_CubeSynApply( void *, Abc_Ntk_t *, int, int, int );

// A private MUX run reports the proven type of the accepted replacement.
// The caller owns the returned network. No ABC frame or global tag is used.
enum { ABC_MUX_BASE, ABC_MUX_OFFSET, ABC_MUX_RADIX33 };
extern Abc_Ntk_t * Abc_MuxSynApply( Abc_Ntk_t *, int, int * );

// Probes read a plain GIA. They do not synthesize or install a candidate.
extern int Gia_CubeSynProbe( Gia_Man_t * p, int * pnBits );
extern int Gia_MuxSynProbe( Gia_Man_t * p, int * pnMuxes, int * pnBits, int * pfComplete );

ABC_NAMESPACE_HEADER_END
#endif
