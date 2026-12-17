# ABC 结构感知逻辑综合

基于 [Berkeley ABC 的 bd23a97 版本](https://github.com/berkeley-abc/abc/commit/bd23a971519f70b1a8dbb8d0a2c0574eeb69af69)。本分支针对组合电路，优先减少 AIG 中的 AND 节点数，节点数相同时选择层数较少的结果。上游版权声明见 [copyright.txt](copyright.txt)。

## 编译和运行

在 Ubuntu 或 WSL 的仓库根目录中运行以下命令。

```sh
sudo apt install build-essential libreadline-dev python3
make -j6
./abc -s -c "read_blif test/put_repeated_fanins.blif; structsyn -p"
```

建议在 `read_blif` 后直接调用 `structsyn`，保留 SOP 中的地址选择信息。将下面的 `input.blif` 换成实际电路路径。第一条命令让结构识别决定后续优化，第二条命令仅对结构优化的获胜结果调用一次随机搜索。

```sh
./abc -s -c "read_blif input.blif; structsyn -f -T 200 -S 22 -v; print_stats"
./abc -s -c "read_blif input.blif; structsyn -f -R 0; randomsyn -T 200 -S 22; print_stats"
```

`-T 200` 表示每次启动 `randomsyn` 时的 200 秒预算。程序在迭代之间检查超时。默认流程可以分别对多个有改善的候选结果启动搜索，因此整条流程可能超过 200 秒。若没有候选结果改善，通常从原 AIG 开始搜索。加 `-l` 可限制 `structsyn` 的获胜结果不超过初始 AIG 的层数。

## 命令与源码

| 命令 | 用途 |
| --- | --- |
| [structsyn](src/base/abcc/abcStructSyn.c) | 按结构选择优化流程。`-p` 仅显示计划，`-f` 使用快速 XOR 和 Cube 搜索，`-R 0` 关闭内部随机搜索。 |
| [bestsyn](src/base/abcc/abcBestSyn.c) | 从同一输入分别运行 XOR、Cube、MUX、dc2 和随机搜索，并与输入一起择优。 |
| [randomsyn](src/base/abcc/abcRandomSyn.c) | 从当前 AIG 开始迭代随机搜索。`-S` 设置种子偏移，`-N` 限制连续无改善的迭代次数。 |
| [&xorwin](src/aig/gia/giaXorWin.c) | 对局部 XOR 窗口进行线性重综合。快速模式可用 `strash; &get -n; &xorwin -f; &put`。 |
| [cubesyn](src/aig/gia/giaCubeSyn.cpp) | 利用地址位、立方项和共享余因子重构多输出逻辑。 |
| [muxsyn](src/aig/gia/giaMuxSyn.cpp) | 识别并重构选择器、译码以及字级路由。 |
| [mshannon](src/base/abcc/abcMshannon.c) | 对多输出网络进行共享 Shannon 分解。 |

## 回归测试

测试脚本自行生成电路。默认使用仓库根目录的 `abc`，也可以通过环境变量 `ABC` 指定其他可执行文件。

```sh
python3 test/cubesyn_xorwin.py
python3 test/sop_word.py
python3 test/bestsyn.py
python3 test/structsyn.py
```

在缺少 `libreadline.so.8` 的服务器上，可在全新的源码目录中使用 `make -j6 ABC_USE_NO_READLINE=1` 编译。交互模式下如需使用 ABC 的命令别名，请保留 [abc.rc](abc.rc)。

---

## Berkeley ABC 上游说明

[![.github/workflows/build-posix.yml](https://github.com/berkeley-abc/abc/actions/workflows/build-posix.yml/badge.svg)](https://github.com/berkeley-abc/abc/actions/workflows/build-posix.yml)
[![.github/workflows/build-windows.yml](https://github.com/berkeley-abc/abc/actions/workflows/build-windows.yml/badge.svg)](https://github.com/berkeley-abc/abc/actions/workflows/build-windows.yml)
[![.github/workflows/build-posix-cmake.yml](https://github.com/berkeley-abc/abc/actions/workflows/build-posix-cmake.yml/badge.svg)](https://github.com/berkeley-abc/abc/actions/workflows/build-posix-cmake.yml)

# ABC: System for Sequential Logic Synthesis and Formal Verification

ABC is always changing but the current snapshot is believed to be stable.

## Compiling

To compile the ABC executable, run `make`. To compile ABC as a static library,
run `make libabc.a`.

When ABC is used as a static library, `Abc_Start()` and `Abc_Stop()` are
provided for starting and quitting a single ABC session in the calling
application. A simple demo program (file src/demo.c) shows how to
create a stand-alone program performing DAG-aware AIG rewriting, by calling 
APIs of ABC compiled as a static library.

Independent ABC sessions can run concurrently in different threads on Linux
and macOS. Existing single-threaded applications using `Abc_Start()` and
`Abc_Stop()` continue to work unchanged. Concurrent applications should create
one `Abc_Frame_t` per session with `Abc_FrameCreate()`, execute commands using
that frame, and release it with `Abc_FrameDestroy()`; the same frame must not be
used concurrently by multiple threads. Scoped calls to
`Abc_FrameEnter()`/`Abc_FrameLeave()` establish the current frame when invoking
APIs outside command execution that depend on it. See `src/runabc.c` for
single-threaded and concurrent embedding examples. Some obsolete commands still
use shared process state and are not safe to run in concurrent sessions.

Build and run the single-threaded demo from the repository root with:

```sh
gcc -Wall -O2 -c src/demo.c -o demo.o
g++ -o demo demo.o libabc.a -lm -ldl -lreadline -lpthread
./demo i10.aig
```

Build and run the MiniAIG/MiniLUT embedding example with:

```sh
gcc -Wall -O2 -Isrc -c src/runabc.c -o runabc.o
g++ -o runabc runabc.o libabc.a -lm -ldl -lreadline -lpthread
./runabc i10.aig
./runabc -t 4 i10.aig
```

The last command compares four concurrent sessions with a single-threaded
baseline. If ABC is built with `ABC_USE_NO_READLINE=1`, omit `-lreadline`.
Explicitly single-threaded configurations may disable thread-local frame
selection with `ABC_USE_NO_THREAD_LOCAL=1`.

To run the demo program, give it a file with the logic network in AIGER or BLIF. For example:

    [...] ~/abc> demo i10.aig
    i10          : i/o =  257/  224  lat =    0  and =   2396  lev = 37
    i10          : i/o =  257/  224  lat =    0  and =   1851  lev = 35
    Networks are equivalent.
    Reading =   0.00 sec   Rewriting =   0.18 sec   Verification =   0.41 sec

The same can be produced by running the binary in the command-line mode:

    [...] ~/abc> ./abc
    UC Berkeley, ABC 1.01 (compiled Oct  6 2012 19:05:18)
    abc 01> r i10.aig; b; ps; b; rw -l; rw -lz; b; rw -lz; b; ps; cec
    i10          : i/o =  257/  224  lat =    0  and =   2396  lev = 37
    i10          : i/o =  257/  224  lat =    0  and =   1851  lev = 35
    Networks are equivalent.

or in the batch mode:

    [...] ~/abc> ./abc -c "r i10.aig; b; ps; b; rw -l; rw -lz; b; rw -lz; b; ps; cec"
    ABC command line: "r i10.aig; b; ps; b; rw -l; rw -lz; b; rw -lz; b; ps; cec".
    i10          : i/o =  257/  224  lat =    0  and =   2396  lev = 37
    i10          : i/o =  257/  224  lat =    0  and =   1851  lev = 35
    Networks are equivalent.

### Compiling as C or C++

ABC can be compiled with a C or C++ compiler.

- To compile as C code, use the default Make configuration.
- To compile as C++ in a namespace, run `make ABC_USE_NAMESPACE=xxx`.

### Building a shared library

Build the shared library as position-independent code with:

```sh
make ABC_USE_PIC=1 libabc.so
```

### Building with CMake

ABC also supports CMake builds. The default CMake configuration builds the
executable and regression tests:

```sh
cmake -S . -B build
cmake --build build
ctest --test-dir build --output-on-failure
```

## Bug Reporting

Please reproduce bugs and unexpected behavior using the latest version of ABC
available from https://github.com/berkeley-abc/abc.

If the problem persists, provide the following information:

1. ABC version or Git commit.
2. Operating system, distribution, architecture, and compiler version.
3. The exact command line and complete error message.
4. The output of `ldd abc` on Linux, or the corresponding dependency report
   on another platform, when relevant.
5. Versions of relevant tools and libraries.

## Troubleshooting

1. If compilation does not start because of the cyclic dependency check, run
   `find . -type f -exec touch "{}" \;` and rebuild.
2. If readline is unavailable, install its development package or build with
   `make ABC_USE_NO_READLINE=1`.
3. If pthreads are unavailable, build without pthread support using
   `make ABC_USE_NO_PTHREADS=1`. Concurrent embedding requires pthread support.
4. On systems where readline depends on curses, include the appropriate curses
   library in `ABC_READLINE_LIBRARIES`.

The following tutorial is kindly offered by Ana Petkovska from EPFL:
https://www.dropbox.com/s/qrl9svlf0ylxy8p/ABC_GettingStarted.pdf

## Final Remarks

ABC includes CMake-based regression tests, which run in continuous integration
on supported configurations. The suite is not exhaustive, so bug reports
should include a small reproducer whenever possible.

This system is maintained by Alan Mishchenko <alanmi@berkeley.edu>. Consider also 
using ZZ framework developed by Niklas Een: https://bitbucket.org/niklaseen/abc-zz (or https://github.com/berkeley-abc/abc-zz)
