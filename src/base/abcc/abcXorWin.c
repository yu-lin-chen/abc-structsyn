#include "base/main/mainInt.h"
#include "misc/extra/extra.h"
#include "aig/gia/giaXorWin.h"

ABC_NAMESPACE_IMPL_START

int Abc_CommandAbc9XorWindow( Abc_Frame_t * pAbc, int argc, char ** argv )
{
    Gia_Man_t * pGia = Abc_FrameReadGia( pAbc );
    Gia_Man_t * pResult;
    int c, nInputs = 2048, nOutputs = 12, nWindows = 24, nTrials = 32;
    int fKeepLevels = 0, fVerbose = 0, fFast = 0, fOutputs = 0;
    int nRounds = 44000, nMaxLevel = ABC_INFINITY, fRounds = 0;
    Extra_UtilGetoptReset();
    while ( (c = Extra_UtilGetopt(argc, argv, "IOWTRDfglvh")) != EOF )
    {
        if ( c == 'g' )
            continue; // Sparse synthesis is now included in both modes.
        else if ( c == 'f' )
            fFast ^= 1;
        else if ( c == 'l' )
            fKeepLevels ^= 1;
        else if ( c == 'v' )
            fVerbose ^= 1;
        else if ( c == 'I' || c == 'O' || c == 'W' || c == 'T' || c == 'R' || c == 'D' )
        {
            char * pEnd;
            long Value;
            if ( globalUtilOptind >= argc )
                goto usage;
            Value = strtol( argv[globalUtilOptind], &pEnd, 10 );
            if ( pEnd == argv[globalUtilOptind] || *pEnd || Value < (c == 'R' || c == 'D' ? 0 : 1) ||
                 Value > (c == 'O' ? 24 : c == 'I' ? 16384 : c == 'R' || c == 'D' ? 1000000 : 512) )
                goto usage;
            ++globalUtilOptind;
            if ( c == 'I' )
                nInputs = (int)Value;
            else if ( c == 'O' )
            {
                nOutputs = (int)Value;
                fOutputs = 1;
            }
            else if ( c == 'R' )
            {
                nRounds = (int)Value;
                fRounds = 1;
            }
            else if ( c == 'D' )
                nMaxLevel = (int)Value;
            else if ( c == 'W' )
                nWindows = (int)Value;
            else
                nTrials = (int)Value;
        }
        else
            goto usage;
    }
    if ( globalUtilOptind != argc )
        goto usage;
    if ( fFast && fRounds && nRounds > 0 )
    {
        Abc_Print( -1, "xorwin: -f skips refinement. Omit -f to set a positive -R budget.\n" );
        return 1;
    }
    if ( fFast )
        nRounds = 0;
    if ( !pGia || Gia_ManRegNum(pGia) || pGia->pManTime )
    {
        Abc_Print( -1, "xorwin: requires a flat combinational GIA (use &get -n after strash).\n" );
        return 1;
    }
    pResult = Gia_ManXorWindowResynAuto( pGia, nInputs, fOutputs ? nOutputs : 0, nWindows,
                                        nTrials, fKeepLevels, fVerbose, nRounds, nMaxLevel );
    if ( pResult )
        Abc_FrameUpdateGia( pAbc, pResult );
    return 0;

usage:
    Abc_Print( -2, "usage: &xorwin [-IOWTRD num] [-fglvh]\n" );
    Abc_Print( -2, "        compare classic, greedy and refined XOR synthesis by AIG ANDs, then levels\n" );
    Abc_Print( -2, "  -I    max inputs per window (1..16384) [2048]\n" );
    Abc_Print( -2, "  -O    max outputs per window, classic 1..16 [12], sparse 1..24 [24]\n" );
    Abc_Print( -2, "  -W    max disjoint windows tried (1..512) [24]\n" );
    Abc_Print( -2, "  -T    max pair dictionaries per window (1..512) [32]\n" );
    Abc_Print( -2, "  -f    fast: compare classic dictionaries and greedy sparse plans, no refinement\n" );
    Abc_Print( -2, "  -g    accepted for compatibility; sparse plans are included by default\n" );
    Abc_Print( -2, "  -R    sparse refinement budget per window, 0..1000000, 0 = fast [44000]\n" );
    Abc_Print( -2, "  -D    maximum accepted AIG depth, 0..1000000 [unlimited]\n" );
    Abc_Print( -2, "  -l    reject candidates that increase whole-network AIG levels\n" );
    Abc_Print( -2, "  -v    show candidate sizes and decisions\n" );
    Abc_Print( -2, "  -h    print help\n" );
    return 1;
}

ABC_NAMESPACE_IMPL_END
