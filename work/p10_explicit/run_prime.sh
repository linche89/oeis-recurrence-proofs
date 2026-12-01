#!/bin/bash
# usage: run_prime.sh p   (assumes op406_p<p>.npz exists)
p=$1
python -u double.py op406_p$p.npz 256 M256_p$p.npz > double256_p$p.log 2>&1 && \
python -u canon.py M256_p$p.npz Y256_p$p.npz --verify > canon256_p$p.log 2>&1 && echo "$p DONE" || echo "$p FAIL"
