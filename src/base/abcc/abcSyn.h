#ifndef ABC__base__abcc__abcSyn_h
#define ABC__base__abcc__abcSyn_h

#include "base/main/main.h"

ABC_NAMESPACE_HEADER_START

// Run a script in an isolated ABC frame. Caller owns the returned AIG.
extern int         Abc_SynPlain( Abc_Ntk_t * pNtk );
extern Abc_Ntk_t * Abc_SynRun( Abc_Ntk_t * pStart, const char * pScript );

ABC_NAMESPACE_HEADER_END
#endif
