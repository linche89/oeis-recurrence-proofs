# Modular recurrences for the scalar A264947 sequence

`guess_sequence_pml.cpp` fits the actual scalar terms with polynomial recurrences. Its direct mode returns an ordered weak Popov basis over `Fp[n]` for the fitting window. The output text stores each basis row that also vanishes at every remaining sample, in increasing shift order and increasing powers of `n`.

## Build and run

The following Linux commands use a C++17 compiler, GNU make, GMP, NTL 11.3.1 or later, Python, NumPy and python-flint. Run them from the repository root. The PML NTL sources and build instructions are maintained in the [PML repository](https://github.com/vneiger/pml).

```sh
git clone https://github.com/vneiger/pml.git pml
git -C pml checkout cd27b61f6dbc410779d0f421bb4b38de04f8906a
make -C pml/ntl-extras
g++ -O3 -std=c++17 -march=native -Ipml/ntl-extras/include \
  work/p10_explicit/guess_sequence_pml.cpp pml/ntl-extras/lib/*.o \
  -lntl -lgmp -lm -o guess_sequence_pml

for p in 998244353 1000000007; do
  python solutions/P10_A264947/code/independent/generate_actual_terms.py \
    --prime "$p" --last 100000 --output "terms-$p.npy"
  python -c 'import numpy as np,sys; a=np.load(sys.argv[1],allow_pickle=False); np.savetxt(sys.argv[2],np.column_stack((np.arange(a.size),a)),fmt="%d")' \
    "terms-$p.npy" "terms-$p.txt"
  ./guess_sequence_pml "$p" 52 8192 "terms-$p.txt" "rows52-$p.txt" verify
  python work/p10_explicit/guess_sequence_reduce.py \
    "rows52-$p.txt" "terms-$p.npy" "candidate52-$p.npz" --unique-min-degree --first 0
done
```

`guess_sequence_reduce.py` divides out the polynomial gcd and normalizes the highest-shift polynomial to be monic. It checks each resulting recurrence on the supplied series independently, including the fitting points. The modular candidate archives store `prime`, `coefficients[j,k]`, `first` and `last`. The polynomial multiplying `a(n+j)` is the sum of `coefficients[j,k] * n**k` modulo `prime`.

To reproduce the two independent order-41 candidates from different larger-order fitting windows, run the following commands after preparing the two term files.

```sh
./guess_sequence_pml 998244353 54 12288 terms-998244353.txt rows54.txt verify
python work/p10_explicit/guess_sequence_reduce.py rows54.txt terms-998244353.npy r41-A.npz --first 0
./guess_sequence_pml 1000000007 49 12288 terms-1000000007.txt rows49.txt verify
python work/p10_explicit/guess_sequence_reduce.py rows49.txt terms-1000000007.npy r41-B.npz --first 0
./guess_sequence_pml 998244353 41 40960 terms-998244353.txt direct41.txt verify
./guess_sequence_pml 998244353 40 32768 terms-998244353.txt direct40.txt verify
```

The direct interpolation points are `n=4,...,3+TRAIN`. Each point whose shift window contains a nonzero sample imposes exactly one independent scalar constraint, by polynomial interpolation at distinct points. With `verify`, the program checks basis membership point by point, verifies the ordered weak Popov form, and checks that the sum of its row degrees agrees with the number of independent constraints. Thus the displayed degrees are the minimal row degrees of the entire finite sampling module. Selected rows are checked on all remaining terms through `a(100000)`.

In particular, at `p=998244353` the direct order-41 computation has one row of degree 844 and all other row degrees are at least 978. The degree-844 row has shift order 41. By predictable degree, every fitting relation of degree at most 977 is a polynomial multiple of that row. This excludes order at most 40 and degree at most 977 over the rationals for every recurrence valid throughout the fitting window: clear all denominators and remove the integer content before reduction to preserve a nonzero relation.

Optional differential mode fits the Euler derivatives of `sum a(n+4)*t**n`. For fixed `n`-degree at most 40, fit 12,000 coefficients and check the remaining 87,997 coefficients with `./guess_sequence_pml 998244353 40 12000 terms-998244353.txt rows-d40.txt ode verify`. Each output header gives its corresponding starting index. For a proposed modular recurrence, `check_modular_period_points.py` computes ordinary-point Euler division tests separately for the four published telescopers and checks the geometric component as a polynomial identity.

The archives are finite-field candidates. An integer recurrence requires a characteristic-zero certificate for all terms. An exclusion for eventual recurrences additionally uses the regular-tail lemma to transfer a hypothetical relation to the checked window.
