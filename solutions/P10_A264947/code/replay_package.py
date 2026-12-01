#!/usr/bin/env python3
"""Replay the original package checkers for #10 A264947 from this folder.

The package's checkers expect scripts and data files side by side, in the
layout research/continuation_10_14/<module>/...  This folder keeps scripts in
code/package/ and data in certificates/ with that same relative layout.
This launcher merges the two trees into a temporary directory, which leaves
every file byte-identical, so the package's own SHA-256 manifests still apply.
It then runs the package's run_checks.py there, passing the arguments through.

Environment fixes, none of which touch the mathematics:
  * code/compat/gmpxx.h plus an empty libgmpxx.a stand in for GMP's C++ wrapper
    when only the C library libgmp is installed.  They are passed through
    CPLUS_INCLUDE_PATH and LIBRARY_PATH.
  * the directory of the g++ that is used is put first on PATH.  Otherwise, on
    Windows, a different libstdc++-6.dll found earlier on PATH can crash the
    compiled checkers (seen as a segfault of rank_minor).

Usage (from the P10_A264947 folder):
  python code/replay_package.py --proofs --lower-bounds --diagnostics
  python code/replay_package.py --check type4_base
  python code/replay_package.py --list
Logs go to code/runs/<UTC timestamp>/ unless --output is given.
"""
import datetime, os, shutil, subprocess, sys, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
FOLDER = HERE.parent

def main():
    args = sys.argv[1:]
    if '--output' in args:  # make it absolute w.r.t. the caller's cwd
        i = args.index('--output') + 1
        args[i] = str(Path(args[i]).resolve())
    if '--output' not in args and not ('--list' in args or not args):
        stamp = datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%SZ')
        args += ['--output', str(HERE / 'runs' / stamp)]
    env = os.environ.copy()
    compat = str(HERE / 'compat')
    for var in ('CPLUS_INCLUDE_PATH', 'LIBRARY_PATH'):
        env[var] = compat + (os.pathsep + env[var] if env.get(var) else '')
    gpp = shutil.which('g++')
    with tempfile.TemporaryDirectory(prefix='p10_replay_') as tmp:
        if gpp:
            env['PATH'] = str(Path(gpp).parent) + os.pathsep + env.get('PATH', '')
            if os.name == 'nt':
                # A shared library loaded by ctypes does not search PATH for its
                # libstdc++/libgcc DLLs. So '-shared' builds (only the optional
                # type-22 multiplication accelerator) are linked with -static.
                wrap = Path(tmp) / 'wrap'; wrap.mkdir()
                (wrap / 'g++.bat').write_text(
                    '@echo off\r\n'
                    'echo %* | findstr /C:"-shared" >nul\r\n'
                    'if %errorlevel%==0 (\r\n'
                    f'  "{gpp}" %* -static\r\n'
                    ') else (\r\n'
                    f'  "{gpp}" %*\r\n'
                    ')\r\n'
                    'exit /b %errorlevel%\r\n')
                env['PATH'] = str(wrap) + os.pathsep + env['PATH']
        root = Path(tmp) / 'package'
        shutil.copytree(HERE / 'package', root)
        shutil.copytree(FOLDER / 'certificates', root, dirs_exist_ok=True,
                        ignore=shutil.ignore_patterns('SHA256SUMS'))
        cmd = [sys.executable, str(root / 'run_checks.py'), *args]
        sys.exit(subprocess.run(cmd, cwd=root, env=env).returncode)

if __name__ == '__main__':
    main()
