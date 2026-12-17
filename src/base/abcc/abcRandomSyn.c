/**CFile****************************************************************

  FileName    [abcRandomSyn.c]

  SystemName  [ABC: Logic synthesis and verification system.]

  Synopsis    [Randomized iterative AIG synthesis.]

***********************************************************************/

#include <limits.h>
#include "base/main/mainInt.h"
#include "aig/gia/gia.h"
#include "misc/extra/extra.h"

ABC_NAMESPACE_IMPL_START

int Abc_Commandrandomsyn( Abc_Frame_t * pAbc, int argc, char ** argv )
{
    // GIA-level step pool
    char * aGiaSteps[] = {
        "&jf -K 4;&b",    "&jf -K 7;&b", "&jf -K 5; &fx; &b", "&jf -K 7; &fx; &b",
        "&jf -K 6; &fx; &b",     "&jf -K 4; &fx; &b","&xorwin -f;&b",
        "&jf -K 5; &b",           "&jf -K 6; &b","&dch;&b;&dc2","&dch;&b;&dc2",
        "&jf -K 6; &b","&dch -f;&if -a -K 6;&mfs -e -W 20 -L 20;&fx;&b","&jf -K 6; &b","&dch -f;&if -a -K 5;&mfs -e -W 20 -L 20;&fx;&b",
    };
    int nGiaSteps = sizeof(aGiaSteps) / sizeof(aGiaSteps[0]);

    // Ntk-level compress pipelines (each item used in &put; ... &get)
    char * aPipes[] = {
        "balance -l; resub -K 6 -l; rewrite -l; resub -K 6 -N 2 -l; refactor -l; resub -K 8 -l; balance -l; resub -K 8 -N 2 -l; rewrite -l; resub -K 10 -l; rewrite -z -l; resub -K 10 -N 2 -l; balance -l; resub -K 12 -l; refactor -z -l; resub -K 12 -N 2 -l; rewrite -z -l; balance -l",
        "balance; resub -K 6; rewrite -z; resub -K 8 -N 2; refactor -z; resub -K 10; balance; resub -K 10 -N 2; rewrite -z; resub -K 12; balance",
        "balance; resub -K 8; rewrite -l; resub -K 8 -N 2; refactor -l; resub -K 12; balance -l; resub -K 12 -N 2; rewrite -z; balance -l",
        "rewrite -l; resub -K 6 -l; refactor -l; resub -K 8 -l; balance -l; resub -K 10 -N 2 -l; rewrite -z -l; resub -K 12 -l; balance -l",
    };
    int nPipes = sizeof(aPipes) / sizeof(aPipes[0]);

    // Private ABC frames and -s sessions have no abc.rc aliases. Use the
    // stock expansions there, while respecting aliases in interactive use.
    const char * pShare = st__is_member(pAbc->tAliases, "share") ? "share; " :
        "strash; multi -m; sop; fx; balance; rewrite; refactor; balance; rewrite; "
        "rewrite -z; balance; refactor -z; rewrite -z; balance; ";
    const char * pResyn2rs = st__is_member(pAbc->tAliases, "resyn2rs") ? "resyn2rs; " :
        "balance; resub -K 6; rewrite; resub -K 6 -N 2; refactor; resub -K 8; balance; "
        "resub -K 8 -N 2; rewrite; resub -K 10; rewrite -z; resub -K 10 -N 2; "
        "balance; resub -K 12; refactor -z; resub -K 12 -N 2; rewrite -z; balance; ";

    int nNoImpr   = 30;
    int TimeOut   = 0;
    int Seed      = 0;
    int nRounds   = 3;
    int nGiaPick  = 5;
    int fVerbose  = 0;
    int c, i, r, IterMax = 100000, iIterLast = -1;
    abctime nTimeToStop = 0, clkStart;
    Gia_Man_t * pBest = NULL, * pTemp;
    int nAndsBest, nAndsCur;
    Vec_Str_t * vCmd;
    int fFailed = 0;

    // parse options
    Extra_UtilGetoptReset();
    while ( (c = Extra_UtilGetopt(argc, argv, "NTSRGvh")) != EOF )
    {
        char * pEnd;
        long Value;
        if ( c == 'v' )
        {
            fVerbose = 1;
            continue;
        }
        if ( !strchr("NTSRG", c) || globalUtilOptind >= argc )
            goto usage;
        Value = strtol( argv[globalUtilOptind], &pEnd, 10 );
        if ( pEnd == argv[globalUtilOptind] || *pEnd || Value < 0 || Value > INT_MAX - 10 )
            goto usage;
        globalUtilOptind++;
        switch (c)
        {
            case 'N': nNoImpr = (int)Value; break;
            case 'T': TimeOut = (int)Value; break;
            case 'S': Seed = (int)Value; break;
            case 'R': nRounds = (int)Value; break;
            case 'G': nGiaPick = (int)Value; break;
            default: goto usage;
        }
    }
    if ( globalUtilOptind != argc )
        goto usage;
    if ( !Abc_FrameReadNtk(pAbc) )
    {
        Abc_Print( -1, "randomsyn: read a network first.\n" );
        return 1;
    }
    // Only normalize the representation. Iteration zero starts at the
    // input AIG, without balancing or an independent optimization pass.
    if ( (!Abc_NtkIsStrash(Abc_FrameReadNtk(pAbc)) && Cmd_CommandExecute(pAbc, "strash")) ||
         Cmd_CommandExecute(pAbc, "&get -n") || !Abc_FrameReadGia(pAbc) )
        return 1;
    pBest = Gia_ManDup( Abc_FrameReadGia(pAbc) );
    nAndsBest = Gia_ManAndNum( pBest );
    Abc_Print( 1, "randomsyn input: And = %6d  Lev = %3d\n", nAndsBest, Gia_ManLevelNum(pBest) );
    vCmd = Vec_StrAlloc( 4096 );
    clkStart = Abc_Clock();
    nTimeToStop = TimeOut ? clkStart + (abctime)TimeOut * CLOCKS_PER_SEC : 0;
    Abc_Random(1);
    for ( i = 0; i < 10 + Seed; i++ )
        Abc_Random(0);

    if ( fVerbose )
        printf( "Starting randomsyn: nNoImpr=%d TimeOut=%d Seed=%d Rounds=%d GiaPick=%d\n",
            nNoImpr, TimeOut, Seed, nRounds, nGiaPick );

    for ( i = 0; i < IterMax && nRounds && nAndsBest; i++ )
    {
        int ntkUsed[3] = {0, 0, 0};  // track usage: [0]=share, [1]=resyn2rs, [2]=pipes

        // reset to best
        Abc_FrameUpdateGia( pAbc, Gia_ManDup(pBest) );

        // ===== build command =====
        Vec_StrClear( vCmd );

        for ( r = 0; r < nRounds; r++ )
        {
            // Phase A: random GIA steps
            int s;
            for ( s = 0; s < nGiaPick; s++ )
            {
                int idx = (int)(Abc_Random(0) % nGiaSteps);
                Vec_StrPrintStr( vCmd, aGiaSteps[idx] );
                Vec_StrPrintStr( vCmd, "; " );
            }

            // Phase B: &put, then random Ntk pipeline (1-4 items, each max 2 times)
            {
                int nNtkItems = 1 + (int)(Abc_Random(0) % 4);  // 1..4
                int k, picked;

                Vec_StrPrintStr( vCmd, "&put; " );
                for ( k = 0; k < nNtkItems; k++ )
                {
                    picked = (int)(Abc_Random(0) % 3);  // 0=share, 1=resyn2rs, 2=compress pipe
                    if ( ntkUsed[picked] >= 2 )
                    {
                        // try next (wrapping), or skip if all exhausted
                        int tries = 0;
                        while ( ntkUsed[picked] >= 2 && tries < 3 )
                        {
                            picked = (picked + 1) % 3;
                            tries++;
                        }
                        if ( ntkUsed[picked] >= 2 )
                            continue;  // all exhausted this iteration
                    }
                    ntkUsed[picked]++;

                    if ( picked == 0 )       // share
                        Vec_StrPrintStr( vCmd, pShare );
                    else if ( picked == 1 )  // resyn2rs
                        Vec_StrPrintStr( vCmd, pResyn2rs );
                    else                     // compress pipe
                    {
                        int iPipe = (int)(Abc_Random(0) % nPipes);
                        Vec_StrPrintStr( vCmd, aPipes[iPipe] );
                        Vec_StrPrintStr( vCmd, "; " );
                    }
                }
                Vec_StrPrintStr( vCmd, "&get -n; " );
            }
        }
        Vec_StrPush( vCmd, 0 );
        if ( Cmd_CommandExecute(pAbc, Vec_StrArray(vCmd)) || !(pTemp = Abc_FrameReadGia(pAbc)) )
        {
            Abc_Print( -1, "randomsyn: iteration %d failed, restoring the best complete AIG.\n", i );
            fFailed = 1;
            break;
        }
        nAndsCur = Gia_ManAndNum(pTemp);

        if ( nAndsBest > nAndsCur )
        {
            Gia_ManStop( pBest );
            pBest = Gia_ManDup( pTemp );
            nAndsBest = nAndsCur;
            iIterLast = i;
            printf( "Iter %6d : And = %6d  Lev = %3d  Time = %8.2f sec  <== best\n",
                i, nAndsBest, Gia_ManLevelNum(pBest),
                (float)(Abc_Clock() - clkStart) / CLOCKS_PER_SEC );
            if ( fVerbose )
                printf( "  cmd: %s\n", Vec_StrArray(vCmd) );
        }

        // exit conditions
        if ( nTimeToStop && Abc_Clock() > nTimeToStop )
        {
            printf( "Timeout (%d sec) reached after %d iterations.\n", TimeOut, i + 1 );
            break;
        }
        if ( i - iIterLast > nNoImpr )
        {
            printf( "No improvement for %d iterations (%.2f sec).\n",
                nNoImpr, (float)(Abc_Clock() - clkStart) / CLOCKS_PER_SEC );
            break;
        }
    }

    if ( i == IterMax )
        printf( "Iteration limit (%d) reached after %.2f sec.\n", IterMax,
                (float)(Abc_Clock() - clkStart) / CLOCKS_PER_SEC );

    // restore best
    Vec_StrFree( vCmd );
    Abc_FrameUpdateGia( pAbc, pBest );
    if ( Cmd_CommandExecute(pAbc, "&put") )
        return 1;
    printf( "Final: And = %d  Lev = %d\n",
        Gia_ManAndNum(Abc_FrameReadGia(pAbc)), Gia_ManLevelNum(Abc_FrameReadGia(pAbc)) );
    return fFailed;

usage:
    Abc_Print( -2, "usage: randomsyn [-N <num>] [-T <num>] [-S <num>] [-R <num>] [-G <num>] [-vh]\n" );
    Abc_Print( -2, "\t          randomized iterative synthesis starting from the input AIG\n" );
    Abc_Print( -2, "\t-N <num> : max iterations without improvement [default = %d]\n", nNoImpr );
    Abc_Print( -2, "\t-T <num> : timeout in seconds (0 = no limit) [default = %d]\n", TimeOut );
    Abc_Print( -2, "\t-S <num> : random seed offset [default = %d]\n", Seed );
    Abc_Print( -2, "\t-R <num> : number of rounds per iteration [default = %d]\n", nRounds );
    Abc_Print( -2, "\t-G <num> : number of GIA steps to pick per round [default = %d]\n", nGiaPick );
    Abc_Print( -2, "\t-v       : verbose output\n" );
    Abc_Print( -2, "\t-h       : print the command usage\n");
    return 1;
}

ABC_NAMESPACE_IMPL_END
