/**CFile****************************************************************

  FileName    [abcMshannon.c]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [ABC commands.]

  Synopsis    [Command for multi-output Shannon resynthesis.]

***********************************************************************/

#include "base/main/mainInt.h"
#include "aig/gia/giaAig.h"
#include "aig/gia/giaMshannon.h"
#include "misc/extra/extra.h"
#include "proof/cec/cec.h"
#include <errno.h>
#include <limits.h>

ABC_NAMESPACE_IMPL_START

extern Abc_Ntk_t * Abc_NtkFromDar( Abc_Ntk_t * pNtkOld, Aig_Man_t * pMan );

static int Abc_MshannonReadInt( const char * pArg, int Min, int Max, int * pValue )
{
    char * pEnd;
    long Value;
    errno = 0;
    Value = strtol( pArg, &pEnd, 10 );
    if ( errno || pEnd == pArg || *pEnd || Value < Min || Value > Max )
        return 0;
    *pValue = (int)Value;
    return 1;
}

static int Abc_MshannonSameInterface( Abc_Ntk_t * pOld, Abc_Ntk_t * pNew )
{
    int i;
    if ( Abc_NtkPiNum(pOld) != Abc_NtkPiNum(pNew) ||
         Abc_NtkPoNum(pOld) != Abc_NtkPoNum(pNew) )
        return 0;
    for ( i = 0; i < Abc_NtkPiNum(pOld); i++ )
        if ( strcmp(Abc_ObjName(Abc_NtkPi(pOld, i)), Abc_ObjName(Abc_NtkPi(pNew, i))) )
            return 0;
    for ( i = 0; i < Abc_NtkPoNum(pOld); i++ )
        if ( strcmp(Abc_ObjName(Abc_NtkPo(pOld, i)), Abc_ObjName(Abc_NtkPo(pNew, i))) )
            return 0;
    return 1;
}

static int Abc_MshannonVerify( Gia_Man_t * pOriginal, Gia_Man_t * pCandidate, int nTimeSec, int fVerbose )
{
    Gia_Man_t * pMiter;
    Cec_ParCec_t Pars;
    Cec_ParLimit_t Limits;
    abctime clk = Abc_Clock();
    int Status;
    Cec_ManCecSetDefaultParams( &Pars );
    Pars.fVerbose = fVerbose;
    Pars.fSilent = !fVerbose;
    memset( &Limits, 0, sizeof(Limits) );
    Limits.TimeToStop = clk + (abctime)nTimeSec * CLOCKS_PER_SEC;
    // CEC compares adjacent output pairs in the dual-output miter.
    pMiter = Gia_ManMiter( pOriginal, pCandidate, 0, 1, 0, 0, 0 );
    if ( pMiter == NULL )
        return -1;
    Status = Cec_ManVerifyWithLimits( pMiter, &Pars, &Limits, NULL );
    if ( Cec_ManIsStopped(&Limits) )
        Status = -1;
    Gia_ManStop( pMiter );
    if ( fVerbose )
        Abc_PrintTime( 1, "mshannon: CEC time", Abc_Clock() - clk );
    return Status;
}

int Abc_CommandMshannon( Abc_Frame_t * pAbc, int argc, char ** argv )
{
    Abc_Ntk_t * pNtk = Abc_FrameReadNtk( pAbc );
    Abc_Ntk_t * pNtkNew = NULL;
    Gia_Man_t * pOriginal, * pCandidate, * pFinal = NULL;
    Aig_Man_t * pAig;
    Gia_MshannonPars_t Pars;
    int c, fKeepDepth = 0, nCecTimeSec = 10, nFinalAnds, nFinalLevels, Status;

    memset( &Pars, 0, sizeof(Pars) );
    Pars.nVarsMax = GIA_MSHANNON_MAX_VARS;
    Pars.nTimeMs = 5000;
    Pars.nLevelMax = -1;
    Extra_UtilGetoptReset();
    while ( (c = Extra_UtilGetopt(argc, argv, "k:t:l:c:dvh")) != EOF )
    {
        switch ( c )
        {
        case 'k':
            if ( !Abc_MshannonReadInt(globalUtilOptarg, 1, GIA_MSHANNON_MAX_VARS, &Pars.nVarsMax) )
                goto usage;
            break;
        case 't':
            if ( !Abc_MshannonReadInt(globalUtilOptarg, 1, INT_MAX, &Pars.nTimeMs) )
                goto usage;
            break;
        case 'l':
            if ( !Abc_MshannonReadInt(globalUtilOptarg, 0, INT_MAX, &Pars.nLevelMax) )
                goto usage;
            break;
        case 'c':
            if ( !Abc_MshannonReadInt(globalUtilOptarg, 1, INT_MAX, &nCecTimeSec) )
                goto usage;
            break;
        case 'd':
            fKeepDepth = 1;
            break;
        case 'v':
            Pars.fVerbose = 1;
            break;
        default:
            goto usage;
        }
    }
    if ( globalUtilOptind != argc )
        goto usage;
    if ( pNtk == NULL || !Abc_NtkIsStrash(pNtk) || Abc_NtkBoxNum(pNtk) ||
         Abc_NtkCiNum(pNtk) != Abc_NtkPiNum(pNtk) || Abc_NtkCoNum(pNtk) != Abc_NtkPoNum(pNtk) )
    {
        Abc_Print( -1, "mshannon: requires a flat combinational AIG (run strash first).\n" );
        return 1;
    }
    if ( pNtk->nBarBufs || pNtk->nBarBufs2 || pNtk->pExdc || pNtk->pExcare ||
         Abc_NtkGetChoiceNum(pNtk) )
    {
        Abc_Print( 1, "mshannon: skipping AIG with barriers, external don't-cares or choices.\n" );
        return 0;
    }

    if ( Abc_NtkPiNum(pNtk) > GIA_MSHANNON_MAX_PIS ||
         Abc_NtkPoNum(pNtk) > GIA_MSHANNON_MAX_POS ||
         Abc_NtkNodeNum(pNtk) > GIA_MSHANNON_MAX_ANDS )
    {
        if ( Pars.fVerbose )
            Abc_Print( 1, "mshannon: input exceeds the %d PI / %d PO / %d AND limits.\n",
                       GIA_MSHANNON_MAX_PIS, GIA_MSHANNON_MAX_POS, GIA_MSHANNON_MAX_ANDS );
        return 0;
    }

    pOriginal = Abc_NtkStrashToGia( pNtk );
    if ( fKeepDepth )
    {
        int nLevels = Gia_ManLevelNum( pOriginal );
        if ( Pars.nLevelMax < 0 || nLevels < Pars.nLevelMax )
            Pars.nLevelMax = nLevels;
    }
    pCandidate = Gia_ManMshannon( pOriginal, &Pars );
    if ( pCandidate == NULL )
        goto cleanup;
    if ( Gia_ManRegNum(pCandidate) ||
         Gia_ManCiNum(pOriginal) != Gia_ManCiNum(pCandidate) ||
         Gia_ManCoNum(pOriginal) != Gia_ManCoNum(pCandidate) )
    {
        Abc_Print( -1, "mshannon: rejected candidate with an incompatible interface.\n" );
        goto cleanup;
    }

    pAig = Gia_ManToAig( pCandidate, 0 );
    pAig->nConstrs = pNtk->nConstrs;
    pNtkNew = Abc_NtkFromDar( pNtk, pAig );
    Aig_ManStop( pAig );
    if ( pNtkNew == NULL || !Abc_MshannonSameInterface(pNtk, pNtkNew) || !Abc_NtkDoCheck(pNtkNew) )
    {
        Abc_Print( -1, "mshannon: candidate failed network or interface checks.\n" );
        goto cleanup;
    }
    // Measure and verify the network which will actually be installed.
    pFinal = Abc_NtkStrashToGia( pNtkNew );
    nFinalAnds = Gia_ManAndNum( pFinal );
    nFinalLevels = Gia_ManLevelNum( pFinal );
    if ( nFinalAnds >= Gia_ManAndNum(pOriginal) ||
         (Pars.nLevelMax >= 0 && nFinalLevels > Pars.nLevelMax) )
    {
        if ( Pars.fVerbose )
            Abc_Print( 1, "mshannon: candidate did not meet the final area and depth limits.\n" );
        goto cleanup;
    }
    Status = Abc_MshannonVerify( pOriginal, pFinal, nCecTimeSec, Pars.fVerbose );
    if ( Status != 1 )
    {
        Abc_Print( Status == 0 ? -1 : 1, "mshannon: CEC %s, keeping the original network.\n",
                   Status == 0 ? "found a difference" : "was undecided" );
        goto cleanup;
    }
    if ( Pars.fVerbose )
        Abc_Print( 1, "mshannon: CEC proved equivalence; ANDs %d -> %d, levels %d -> %d.\n",
                   Gia_ManAndNum(pOriginal), nFinalAnds, Gia_ManLevelNum(pOriginal), nFinalLevels );
    Abc_FrameReplaceCurrentNetwork( pAbc, pNtkNew );
    pNtkNew = NULL;

cleanup:
    if ( pNtkNew )
        Abc_NtkDelete( pNtkNew );
    Gia_ManStopP( &pFinal );
    Gia_ManStopP( &pCandidate );
    Gia_ManStop( pOriginal );
    return 0;

usage:
    Abc_Print( -2, "usage: mshannon [-k num] [-t ms] [-l level] [-c sec] [-dvh]\n" );
    Abc_Print( -2, "        resynthesize the current combinational AIG using shared Shannon cofactors\n" );
    Abc_Print( -2, "  -k    max decomposition variables (1..5) [5]\n" );
    Abc_Print( -2, "  -t    resynthesis time budget in milliseconds [5000]\n" );
    Abc_Print( -2, "  -l    maximum permitted AIG level [unlimited]\n" );
    Abc_Print( -2, "  -c    commit-time CEC budget in seconds [10]\n" );
    Abc_Print( -2, "  -d    preserve or reduce the original AIG level\n" );
    Abc_Print( -2, "  -v    print candidate and CEC statistics\n" );
    Abc_Print( -2, "  -h    print help\n" );
    return 1;
}

ABC_NAMESPACE_IMPL_END
