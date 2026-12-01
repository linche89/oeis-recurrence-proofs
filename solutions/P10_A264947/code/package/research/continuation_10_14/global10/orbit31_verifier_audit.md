# Independent static audit of the type-31 exact verifier

Audited files:

- `../spectral31/verify_orbit31.py`
- `../spectral31/verify_orbit31_connection.py`
- `../root/spectral_mellin_bridge10.md`

## Outcome

The verifier checks the correct spectral form and the required exact
identities. No missing denominator, sign, coordinate factor, or derivative
term was found. This is an independent audit of the verifier's mathematical
logic; the completed exact execution is recorded by the component's own
`verification31.json` and log.

## Coordinate normalization

The normalized eigenvalue polynomial is
p(u)=u^4-e u^2-2 f u-3rt, with
e=1+r+r^2+3t and f=-(1+r)(r+3t)/2. Both p(1) and p(r) vanish.
The color quartic used in the connection is independently recomputed as
s^4-Xs^3+e s^2-f s+rt. Thus the eigenvalue quartic and color quartic are not
confused.

The checked Jacobian is

(e_r-e/(2r))(f_t-3f/(4t))
-(e_t-e/(2t))(f_r-3f/(4r))=J/(4t),

where J=(r-1)(r-3t+2)(2r^2+r-3t)/(2r). This is precisely the full
normalization A=uX,E=u^2e,F=u^3f,u^(-4)=rt. Consequently h=J*b1^3*br
is the amplitude needed by the Mellin bridge, up to a constant independent
of t. The t-dependent factors are all retained.

## X reduction and the connection

The connection verifier checks each of the six identities against the
original quartic discriminant after clearing the known common denominator
4tG. The equation has the correct signs:

-X^i Delta_v/2 = R Delta + S_X Delta - S Delta_X/2.

The quartic X reductions use d4=-27(rt)^2 and the correct primitive

Sx=h3/(2d4)+h4*(X/(3d4)-5d3/(12d4^2)).

The verifier checks h_numerator-h_reduced=Sx_X Delta+Sx Delta_X/2 as an
identity, so it would reject an accidentally dropped higher power of X.

## Scalar denominator clearing

With stored representations f=F/(Df G), b=B/(Db G),
C_t=Mt/(Dt G), C_r=Mr/(Dy G), the exact numerator for the t derivative is

((F_t Df-F Df')G-F Df G_t)/(Df^2).

The verifier includes both the derivative of Df and the derivative of G.
The added connection term is F Mt/(Df Dt), and the subtracted r-exact
term is (B_r G-B G_r)/Db+B Mr/(Db Dy). These are exactly the terms
cleared by its univariate denominator lcm. There is no assumption that
scalar denominators are constant in t.

For the initial primitive Binit/(Db G^2), the coefficient -2 Binit G_r
is correct. The original amplitude is recomputed as Nraw/(Draw G^3),
so the initial cleared identity compares the actual form to f0.

## Final scalar relation

The derivative chain has f0,...,f16 and sixteen r-exact primitives.
The final relation has seventeen derivative directions and nine polynomial
exact directions: five for basis index 0, three for index 1, and one for
index 2. The stored final terms all have the same omitted factor 1/G;
the verifier clears their remaining scalar denominators consistently.

The polynomial operator normalization is checked for all seventeen
coefficients, including the zero constant coefficient. The final relation,
together with the checked connection primitives and derivative chain,
therefore gives an exact identity of two-forms modulo X/r exact forms.
The closed-cycle Mellin argument then gives the all-n>=1 component
recurrence without a separate initial-index gap.
