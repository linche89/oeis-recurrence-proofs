"""Generate the Lean certificate layer (transfer step + scalar operator) for
A172572 (eps=-1) and A172671 (eps=+1).

The reduction of mixed Gaussian moments is tracked together with the exact
linear combination of integration-by-parts relations rel(r,a,b) used, so that
Lean re-checks every step with `linear_combination` (a `ring` identity).

usage: python gen_lean_certificate.py <eps> <oeis_text_file> <out.lean> <Namespace>
"""
import sys, json
import sympy as sp
from functools import lru_cache

n = sp.symbols('n')          # n = m+1 in Lean
eps = int(sys.argv[1]); oeis_file = sys.argv[2]; out = sys.argv[3]; NS = sys.argv[4]
SID = 'A172572' if eps == -1 else 'A172671'


def oeis_operator(fname, sid):
    """Parse the conjectured recurrence literally from the OEIS %F line."""
    txt = open(fname, encoding='utf-8').read()
    line = [l for l in txt.splitlines() if l.startswith('%F ' + sid) and 'Conjectured recurrence' in l][0]
    s = line.split(':', 1)[1].split('= 0')[0].replace('^', '**')
    A = sp.Function('A')
    e = sp.expand(sp.sympify(s.replace('a(n + ', 'A(').replace('a(n)', 'A(0)'), locals={'A': A, 'n': n}))
    co = {j: sp.expand(e.coeff(A(j))) for j in range(6) if e.coeff(A(j)) != 0}
    return [co[j] for j in range(max(co) + 1)]


keys = [2, 4, 6] if eps == -1 else [0, 2, 4, 6]


def add(acc, c, form):
    b, ce = form
    for k, v in b.items():
        acc[0][k] = acc[0].get(k, 0) + c * v
    for k, v in ce.items():
        acc[1][k] = acc[1].get(k, 0) + c * v


def clean(acc):
    return ({k: sp.cancel(v) for k, v in acc[0].items() if sp.cancel(v) != 0},
            {k: sp.cancel(v) for k, v in acc[1].items() if sp.cancel(v) != 0})

# rel(r,a,b):  (1+eps b) M(r+1,a,b) = r M(r-1,a,b) + a n M(r,a-1,b+1) + eps b M(r,a+1,b-1)
# Rel(r,a,b) := lhs - rhs.   M_{r,k} := M(r, 6-k, k).
# Invariant of M(r,k): M_{r,k} - sum basis = sum cert_i * Rel_i.


@lru_cache(None)
def M(r, k):
    if (r + k) % 2:
        return ({}, {})
    if r == 0:
        if eps == -1 and k == 0:
            # Rel(0,5,1) = 0 - 5n M(0,4,2) + M(0,6,0)  =>  M_{0,0} - 5n M_{0,2} = Rel
            return ({2: 5 * n}, {(0, 5, 1): sp.Integer(1)})
        return ({k: sp.Integer(1)}, {})
    if eps == -1 and k == 1:
        den = 4 * n + r + 1
        acc = [{}, {}]
        add(acc, r / den, M(r - 1, 0))
        add(acc, 5 * n * r / den, M(r - 1, 2))
        add(acc, 20 * n**2 / den, M(r, 3))
        # (4n+r+1) M_{r,1} - [...] = R_A - R_B + 5n R_C
        for key, c in (((r, 6, 0), 1), ((r + 1, 5, 1), -1), ((r, 4, 2), 5 * n)):
            acc[1][key] = acc[1].get(key, 0) + c / den
        return clean(acc)
    c = sp.Integer(1 + eps * k)
    acc = [{}, {}]
    if r >= 2:
        add(acc, sp.Integer(r - 1) / c, M(r - 2, k))
    if k < 6:
        add(acc, (6 - k) * n / c, M(r - 1, k + 1))
    if k > 0:
        add(acc, sp.Integer(eps * k) / c, M(r - 1, k - 1))
    key = (r - 1, 6 - k, k)
    acc[1][key] = acc[1].get(key, 0) + 1 / c
    return clean(acc)


T = {}
CERT = {}
for k in keys:
    acc = [{}, {}]
    for j in range(0, 7 - k):
        add(acc, sp.binomial(6 - k, j) * (eps * n)**j, M(6 - k - j, j))
    b, ce = clean(acc)
    T[k] = {kk: sp.factor(b.get(kk, 0)) for kk in keys}
    CERT[k] = ce

# independent re-check of the tracked certificates with free symbols
Msym = {}


def S(r, a, b):
    if (r, a, b) not in Msym:
        Msym[(r, a, b)] = sp.Symbol(f'M_{r}_{a}_{b}')
    return Msym[(r, a, b)]


def Rel(r, a, b):
    return ((1 + eps * b) * S(r + 1, a, b) - r * (S(r - 1, a, b) if r >= 1 else 0)
            - a * n * (S(r, a - 1, b + 1) if a >= 1 else 0) - eps * b * (S(r, a + 1, b - 1) if b >= 1 else 0))


for k in keys:
    lhs = sum(sp.binomial(6 - k, j) * (eps * n)**j * S(6 - k - j, 6 - j, j) for j in range(0, 7 - k))
    rhs = sum(T[k][kk] * S(0, 6 - kk, kk) for kk in keys) + sum(c * Rel(*key) for key, c in CERT[k].items())
    assert sp.expand(sp.cancel(sp.together(lhs - rhs))) == 0, k
print('tracked IBP certificates verified symbolically; T =', {k: [T[k][l] for l in keys] for k in keys})

p = oeis_operator(oeis_file, SID)
d = len(p) - 1


def lean_poly(e, var='N'):
    e = sp.expand(e)
    s = sp.sstr(e, order='lex').replace('**', '^')
    return '(' + s.replace('n', var) + ')'


for k in keys:
    Dk = sp.lcm([sp.denom(sp.together(v)) for v in list(T[k].values()) + list(CERT[k].values())])
    Dk = sp.factor(Dk)
    Ta = {kk: sp.expand(sp.cancel(T[k][kk] * Dk)) for kk in keys}
    lam = {key: sp.expand(sp.cancel(c * Dk)) for key, c in CERT[k].items()}
    for v in list(Ta.values()) + list(lam.values()):
        assert sp.denom(sp.together(v)) == 1
    T[k]['_D'] = Dk
    T[k]['_Ta'] = Ta
    CERT[k] = lam

# ---------- scalar certificate ----------
Iat = {(j, k): sp.Symbol(f'I_{j}_{k}') for j in range(d + 1) for k in keys}
ell = {2: 5 * n} if eps == -1 else {0: sp.Integer(1)}


def gt(j):  # g_j(n) * prod_{u=1}^d (n+u)^6
    return sp.expand(sp.prod([3 * n + u for u in range(1, 3 * j + 1)]) *
                     sp.prod([(n + u)**6 for u in range(j + 1, d + 1)]))


target = sum(p[j] * gt(j) * sum(c.subs(n, n + j) * Iat[(j, k)] for k, c in ell.items()) for j in range(d + 1))
expr = target
mu = {}
K = sp.Integer(1)
for j in range(d - 1, -1, -1):
    Dl = sp.lcm([T[k]['_D'].subs(n, n + j) for k in keys])
    expr = sp.expand(expr * Dl)
    K = K * Dl
    mu = {key: sp.expand(v * Dl) for key, v in mu.items()}
    for k in keys:
        c = sp.Poly(expr, Iat[(j + 1, k)]).coeff_monomial(Iat[(j + 1, k)])
        q = sp.cancel(c / T[k]['_D'].subs(n, n + j))
        assert sp.denom(sp.together(q)) == 1
        q = sp.expand(q)
        mu[(j, k)] = q
        Ek = T[k]['_D'].subs(n, n + j) * Iat[(j + 1, k)] - sum(T[k]['_Ta'][l].subs(n, n + j) * Iat[(j, l)] for l in keys)
        expr = sp.expand(expr - q * Ek)
assert sp.expand(expr) == 0, 'scalar certificate fails'
K = sp.factor(K)
print('scalar certificate verified; K =', K)

O = []
O.append(f'-- AUTO-GENERATED by code/gen_lean_certificate.py (eps={eps}) from the OEIS text of {SID}.')
O.append('-- Do not edit by hand.')
O.append(f'import {NS}.Defs')
O.append('import Mathlib.Tactic.LinearCombination')
O.append('open Polynomial')
O.append('')
O.append(f'namespace {NS}')
O.append('')
O.append('set_option maxHeartbeats 8000000')
O.append('set_option maxRecDepth 20000')
O.append('set_option linter.unusedSimpArgs false')
O.append('set_option linter.unusedTactic false')
O.append('')
O.append('lemma Qstep (m : ℕ) : Q eps (m+1+1) = X * Q eps (m+1) + C (eps * ((m:ℚ)+1)) * Q eps m := rfl')
O.append('')
Nm = '((m:ℚ)+1)'
for k in keys:
    a = 6 - k
    terms = [(j, sp.binomial(a, j) * eps**j) for j in range(0, a + 1)]
    rhs_poly = ' + '.join(f'C (({coef}:ℚ) * {Nm}^{j}) * (X^{a-j} * Q eps (m+1)^{6-j} * Q eps m^{j})' for j, coef in terms)
    rhs_mom = ' + '.join(f'({coef}:ℚ) * {Nm}^{j} * mom eps m {a-j} {6-j} {j}' for j, coef in terms)
    O.append(f'lemma expand{k} (m : ℕ) : mom eps (m+1) 0 {a} {k} = {rhs_mom} := by')
    O.append(f'  have h : X^0 * Q eps (m+1+1)^{a} * Q eps (m+1)^{k} = {rhs_poly} := by')
    O.append('    rw [Qstep]; simp only [map_mul, map_pow, map_add, map_natCast, map_one, map_neg, map_ofNat, eps]; ring')
    O.append('  unfold mom; rw [h]; simp only [map_add, L_C_mul]')
    O.append('')
    Dk = T[k]['_D']
    Ta = T[k]['_Ta']
    rhsT = ' + '.join(f'{lean_poly(Ta[l], Nm)} * I{l} m' for l in keys if Ta[l] != 0)
    O.append(f'/-- Transfer row for `I_{k}` (denominator cleared), checked from the IBP relations. -/')
    O.append(f'theorem transfer{k} (m : ℕ) : {lean_poly(Dk, Nm)} * I{k} (m+1) = {rhsT} := by')
    O.append('  simp only [' + ', '.join(f'I{l}' for l in keys) + ']')
    O.append(f'  rw [expand{k}]')
    hs = []
    for idx, (key, c) in enumerate(sorted(CERT[k].items())):
        r, aa, bb = key
        O.append(f'  have h{idx} := rel eps eps_sq m {r} {aa} {bb}')
        hs.append((idx, c))
    O.append('  simp only [Nat.reduceSub, Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, eps] at *')
    lc = ' + '.join(f'{lean_poly(c, Nm)} * h{idx}' for idx, c in hs)
    O.append(f'  linear_combination {lc}')
    O.append('')
O.append('/-- The scalar certificate: the OEIS operator applied to the transfer system vanishes.')
O.append('    `x{j}_{k}` stands for `I_k(n+j)`; `e{j}_{k}` are the transfer rows at level `n+j`. -/')
vars_ = ' '.join(f'x{j}_{k}' for j in range(d + 1) for k in keys)
O.append(f'theorem scalar_cert (N {vars_} : ℚ)')
for j in range(d):
    for k in keys:
        Dk = T[k]['_D'].subs(n, n + j)
        Ta = T[k]['_Ta']
        rhs = ' + '.join(f'{lean_poly(Ta[l].subs(n, n + j), "N")} * x{j}_{l}' for l in keys if Ta[l] != 0)
        O.append(f'    (e{j}_{k} : {lean_poly(Dk, "N")} * x{j+1}_{k} = {rhs})')
tgt = ' + '.join(f'{lean_poly(p[j]*gt(j)*c.subs(n, n+j), "N")} * x{j}_{k}' for j in range(d + 1) for k, c in ell.items())
O.append(f'    : {lean_poly(K, "N")} * ({tgt}) = 0 := by')
lc = ' + '.join(f'{lean_poly(mu[(j, k)], "N")} * e{j}_{k}' for (j, k) in sorted(mu))
O.append(f'  linear_combination {lc}')
O.append('')

# ---------- assembly: the original OEIS recurrence for the counts ----------
def lean_fac(e, var):
    s = sp.sstr(sp.factor(e)).replace('**', '^')
    return '(' + s.replace('n', var) + ')'
Nq = '((m:ℚ)+1)'
xk = 2 if eps == -1 else 0
def ellj(j):
    return f'(5*({Nq}+{j}))' if eps == -1 else '(1:ℚ)'
def mj(j):
    return 'm' if j == 0 else f'(m+{j})'
O.append('/-- The literal OEIS operator applied to the counts vanishes, `n = m+1 ≥ 1`, over `ℚ`. -/')
lhs = ' + '.join(f'{lean_fac(p[j], Nq)} * (a {mj(j+1)} : ℚ)' for j in range(d + 1))
O.append(f'theorem recurrence_rat (m : ℕ) : {lhs} = 0 := by')
for j in range(d + 1):
    O.append(f'  have c{j} := a_succ_eq {mj(j)}')
    O.append(f'  have f{j} := cf_succ {mj(j)}')
O.append('  simp only [Nat.add_assoc, Nat.reduceAdd] at *')
O.append('  push_cast at *')
# transfer rows
args = []
for j in range(d):
    for k in keys:
        O.append(f'  have t{j}_{k} := transfer{k} {mj(j)}')
O.append('  simp only [Nat.add_assoc, Nat.reduceAdd] at *')
O.append('  push_cast at *')
xs = ' '.join(f'(I{k} {mj(j)})' for j in range(d + 1) for k in keys)
es = ' '.join(f'(by linear_combination t{j}_{k})' for j in range(d) for k in keys)
O.append(f'  have cert := scalar_cert {Nq} {xs} {es}')
# G, K, coefficients
G = sp.prod([(n + u)**6 for u in range(1, d + 1)])
f = lambda i: (3*(n+i)+1)*(3*(n+i)+2)*(3*(n+i)+3)
O.append(f'  have hGK : {lean_fac(G*K, Nq)} ≠ 0 := by positivity')
O.append(f'  rw [c0' + ''.join(f', c{j}' for j in range(1, d+1)) + ']')
O.append('  apply (mul_eq_zero.mp ?_).resolve_left hGK')
terms = [f'(cf (m+1)) * cert']
# hcf_i (i=1..d) : cf(m+1+i) (N+i)^6 = cf(m+i) f(N+i-1)   -> stored as f{i}: cf_succ (m+i)
for j in range(1, d + 1):
    Qj = sp.prod([(n + u)**6 for u in range(j + 1, d + 1)])
    for i in range(1, j + 1):
        Pi1 = sp.prod([(n + u)**6 for u in range(1, i)])
        prodf = sp.prod([f(l) for l in range(i, j)])
        coef = K * p[j] * Qj * Pi1 * prodf
        terms.append(f'({lean_fac(coef, Nq)} * {ellj(j)} * I{xk} {mj(j)}) * f{i}')
O.append('  linear_combination ' + ' + '.join(terms))
O.append('')
# ---------- exact values of the moment system, n = 1..d ----------
from fractions import Fraction
from math import factorial
gmv = {0: 1, 2: 1, 4: 3, 6: 15}
vals = {0: {k: Fraction(gmv[6 - k]) for k in keys}}
for m in range(0, d):
    N = m + 1
    vals[m + 1] = {k: Fraction(int(T[k]['_Ta'][l].subs(n, N)) if False else 0) for k in keys}
    for k in keys:
        num = sum(Fraction(int(T[k]['_Ta'][l].subs(n, N))) * vals[m][l] for l in keys)
        vals[m + 1][k] = num / int(T[k]['_D'].subs(n, N))
def q(x):
    x = Fraction(x)
    return f'({x.numerator}:ℚ)' if x.denominator == 1 else f'(({x.numerator}:ℚ)/{x.denominator})'
O.append('lemma L_X_pow (k : ℕ) : L (X ^ k) = gm k := by')
O.append('  rw [← monomial_one_right_eq_X_pow, L_monomial, mul_one]')
O.append('')
O.append('lemma L_one : L 1 = 1 := by')
O.append('  have h := L_X_pow 0')
O.append('  simpa [gm] using h')
O.append('')
for k in keys:
    O.append(f'lemma I{k}_0 : I{k} 0 = {q(vals[0][k])} := by')
    O.append(f'  simp only [I{k}, mom, Q, pow_zero, one_mul, mul_one, one_pow, ← pow_add, L_X_pow, L_one]')
    O.append(f'  try norm_num [gm]')
for m in range(1, d + 1):
    for k in keys:
        O.append(f'lemma I{k}_{m} : I{k} {m} = {q(vals[m][k])} := by')
        O.append(f'  have h := transfer{k} {m-1}')
        O.append('  simp only [' + ', '.join(f'I{l}_{m-1}' for l in keys) + '] at h')
        O.append('  norm_num at h ⊢')
        O.append('  linarith')
O.append('')
avals = {}
for m in range(0, d + 1):
    N = m + 1
    base = vals[m][xk] * (5 * N if eps == -1 else 1)
    avals[N] = Fraction(factorial(3 * N), factorial(N)**6) * base
    assert avals[N].denominator == 1
    O.append(f'theorem a_{N} : a {N} = {avals[N].numerator} := by')
    cfv = Fraction(factorial(3 * N), factorial(N)**6)
    O.append(f'  have hc : cf {N} = {q(cfv)} := by')
    O.append(f'    rw [cf, show Nat.factorial (3 * {N}) = {factorial(3*N)} from rfl, show Nat.factorial {N} = {factorial(N)} from rfl]')
    O.append('    norm_num')
    O.append(f'  have h := a_succ_eq {m}')
    O.append(f'  simp only [Nat.reduceAdd] at h')
    O.append(f'  rw [I{xk}_{m}, hc] at h')
    O.append(f'  have h2 : (a {N} : ℚ) = {avals[N].numerator} := by rw [h]; norm_num')
    O.append('  exact_mod_cast h2')
O.append('')
# ---------- integer statement, literal OEIS form ----------
def zpoly(e, var):
    s = sp.sstr(sp.factor(e)).replace('**', '^')
    return '(' + s.replace('n', var) + ')'
def an(j):
    return '(a n : ℤ)' if j == 0 else f'(a (n + {j}) : ℤ)'
lit = ' + '.join(f'{zpoly(p[j], "(n:ℤ)")} * {an(j)}' for j in range(d, -1, -1))
O.append('/-- **Main theorem.** The conjectured OEIS recurrence holds for all `n ≥ 0`')
O.append('    (with `a 0 = 1`), using the proved Gaussian bridge `a_eq_moment`. -/')
O.append(f'theorem recurrence (n : ℕ) : {lit} = 0 := by')
O.append('  rcases n with _ | m')
O.append('  · simp only [Nat.zero_add, ' + ', '.join(f'a_{N}' for N in range(1, d + 1)) + ', a_zero]')
O.append('    norm_num')
O.append('  · have h := recurrence_rat m')
O.append('    simp only [Nat.add_assoc, Nat.reduceAdd] at h ⊢')
O.append('    have : ((' + lit.replace('(n:ℤ)', '((m+1:ℕ):ℤ)').replace('(n + ', '(m + 1 + ').replace('(a n : ℤ)', '(a (m + 1) : ℤ)') + ' : ℤ) : ℚ) = 0 := by')
O.append('      push_cast')
O.append('      linear_combination h')
O.append('    simp only [Nat.add_assoc, Nat.reduceAdd] at this')
O.append('    exact_mod_cast this')
O.append('')
# ---------- computable integer sequence from the (now proved) recurrence ----------
O.append('/-- One step of the recurrence on consecutive triples/quadruples. -/')
tup = 'ℤ' + ' × ℤ' * (d - 1)
comps = ['t.1'] + ['t.2' * i + '.1' for i in range(1, d - 1)] + ['t.2' * (d - 1)]
comps = ['t.1', 't.2.1', 't.2.2'] if d == 3 else ['t.1', 't.2.1', 't.2.2.1', 't.2.2.2']
rest = ' + '.join(f'{zpoly(p[j], "(n:ℤ)")} * {comps[j]}' for j in range(d))
O.append(f'def step (n : ℕ) (t : {tup}) : {tup} :=')
O.append(f'  ({", ".join(comps[1:])}, -({rest}) / {zpoly(p[d], "(n:ℤ)")})')
init = [1] + [avals[N].numerator for N in range(1, d)]
O.append(f'/-- `tuple n = (a n, …, a (n+{d-1}))`, computed by the recurrence. -/')
O.append(f'def tuple : ℕ → {tup}')
O.append(f'  | 0 => ({", ".join(str(x) for x in init)})')
O.append('  | n + 1 => step n (tuple n)')
O.append('/-- The sequence computed from the recurrence (fast, executable). -/')
O.append('def aRec (n : ℕ) : ℤ := (tuple n).1')
O.append('')
O.append(f'theorem tuple_eq (n : ℕ) : tuple n = ({", ".join(an(j) for j in range(d))}) := by')
O.append('  induction n with')
O.append('  | zero =>')
O.append('    simp only [tuple, Nat.zero_add, a_zero, ' + ', '.join(f'a_{N}' for N in range(1, d)) + ']')
O.append('    try norm_num')
O.append('  | succ n ih =>')
O.append('    rw [tuple, ih, step]')
O.append(f'    have hr := recurrence n')
O.append(f'    have hp : {zpoly(p[d], "(n:ℤ)")} ≠ 0 := by positivity')
O.append(f'    have hq : -({" + ".join(f"{zpoly(p[j], '(n:ℤ)')} * {an(j)}" for j in range(d))}) = {zpoly(p[d], "(n:ℤ)")} * (a (n + {d}) : ℤ) := by linear_combination -hr')
O.append('    simp only at hq ⊢')
O.append('    rw [hq, Int.mul_ediv_cancel_left _ hp]')
O.append('    try simp only [Nat.add_assoc, Nat.reduceAdd]')
O.append('')
O.append('theorem a_eq_aRec (n : ℕ) : (a n : ℤ) = aRec n := by')
O.append('  rw [aRec, tuple_eq]')
O.append('')
O.append(f'end {NS}')
open(out, 'w', encoding='utf-8').write('\n'.join(O) + '\n')
json.dump({'p': [str(sp.factor(c)) for c in p], 'K': str(K),
           'gt': [str(sp.factor(gt(j))) for j in range(d + 1)],
           'D': {str(k): str(T[k]['_D']) for k in keys},
           'Ta': {str(k): {str(l): str(sp.factor(T[k]['_Ta'][l])) for l in keys} for k in keys}},
          open(__import__('os').path.join(__import__('os').path.dirname(oeis_file), 'lean_certificate_data.json'), 'w'), indent=1)
print('written', out)
