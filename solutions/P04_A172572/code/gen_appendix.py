"""Emit a LaTeX appendix listing the IBP multipliers of each transfer row,
read back from the generated Lean certificate (so paper and Lean agree).

usage: python gen_appendix.py <Certificate.lean> <appendix.tex>
"""
import re
import sys
import sympy as sp

lean, out = sys.argv[1], sys.argv[2]
s = open(lean, encoding='utf-8').read().replace('((m:ℚ)+1)', 'n')
n = sp.symbols('n')
blocks = re.findall(r'theorem transfer(\d) \(m : ℕ\) : (.*?) := by\n(.*?)\n\n', s, re.S)
BS = '\\'
L = []
L.append(BS + 'section*{Appendix. Integration-by-parts multipliers of the transfer rows}')
L.append('For each row $k$ we list the triples $(r,a,b)$ of Lemma~' + BS + 'ref{lem:rel} used and their '
         'multipliers $' + BS + 'lambda_{k,i}(n)$.')
L.append('With these, $D_k' + BS + ',I_k(n+1)-' + BS + 'sum_l' + BS + 'tilde T_{kl}(n)I_l(n)-' + BS + 'sum_i'
         + BS + 'lambda_{k,i}(n)' + BS + ',' + BS + 'mathrm{Rel}_i$ vanishes identically as a linear form in the '
         'symbols $M(r,a,b)$, after $I_k(n+1)$ is expanded by the shift formula.')
L.append('Here $' + BS + 'mathrm{Rel}_i$ is the left side minus the right side of Lemma~' + BS + 'ref{lem:rel}, '
         'and these are exactly the data checked by ' + BS + 'texttt{linear' + BS + '_combination} in Lean.')
for k, stmt, body in blocks:
    triples = re.findall(r'have h(\d+) := rel eps eps_sq m (\d+) (\d+) (\d+)', body)
    lc = re.search(r'linear_combination (.*)', body)
    coeffs = {}
    if lc:
        for c, idx in re.findall(r'\(([^()]*)\) \* h(\d+)', lc.group(1)):
            coeffs[int(idx)] = sp.factor(sp.sympify(c.replace('^', '**'), locals={'n': n}))
    L.append(BS + 'subsection*{Row $k=' + k + '$}')
    if not triples:
        L.append('No relation is needed.')
        continue
    L.append(BS + 'begin{center}' + BS + 'small' + BS + 'begin{tabular}{ll}' + BS + 'toprule $(r,a,b)$ & $'
             + BS + 'lambda(n)$' + BS + BS + BS + 'midrule')
    for idx, r, a, b in triples:
        assert int(idx) in coeffs, (k, idx)
        L.append(f'$({r},{a},{b})$ & ${sp.latex(coeffs[int(idx)])}$' + BS + BS)
    L.append(BS + 'bottomrule' + BS + 'end{tabular}' + BS + 'end{center}')
open(out, 'w', encoding='utf-8').write('\n'.join(L) + '\n')
print('written', out)
