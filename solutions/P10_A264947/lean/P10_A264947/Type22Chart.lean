import P10_A264947.Type4Chart
import P10_A264947.TorusComponents

/-! # The type-22 period in symmetric coordinates of a pair of roots

For a root pair u,v put s=u+v and p=uv. The coordinates X=A/s, y=s²/p and
t=1/p² coincide with the sign quotient in the archived type-22 proof. Using
s,p avoids choosing a square root of the product. -/
namespace P10_A264947.Type22Chart
open RowSpectrum RegularSpectrum TorusComponents Finset Matrix MeasureTheory
noncomputable section

def H (y t : ℂ) := (1+3*t)^2+2*(1-3*t)*y

/-- The resultant in the archived coordinate convention, with the factor −1/4. -/
def N (x y t : ℂ) : ℂ :=
  -(-4*x^2*y+2*x*t*y^2-12*x*t*y-2*x*y^2-4*x*y+3*t^2*y-16*t^2+
    4*t*y^2-30*t*y+32*t-4*y^2+11*y-16)/4

def J (x y t : ℂ) : ℂ :=
  -108*x^2*t^2*y+108*x*t^2*y-18*x*t*y^2+36*x*t*y+2*x*y^2+
    1296*t^3+297*t^2*y-288*t^2+36*t*y^2-90*t*y+16*t-4*y^2+y

def delta (x y t : ℂ) := N x y t * J x y t / 4
def amp (x y t : ℂ) := -N x y t / ((y-4)*H y t)
def formNumerator (x y t : ℂ) := N x y t ^ 2 / ((y-4)^2 * H y t)

def Bp (y t : ℂ) := (9*t^2-10*t+1)*y^2+(-96*t^2+32*t)*y+256*t^2
def hermiteDenominator (y t : ℂ) := y*(y-4)*(y+12*t)*H y t*Bp y t*t*(t-1)*(9*t-1)/9

def Xc (a s : ℂ) := a/s
def Yc (s p : ℂ) := s^2/p
def Tc (p : ℂ) := 1/p^2
def chartE (s p : ℂ) := s^2-p+3/p
def chartF (s p : ℂ) := -s*(p+3/p)/2

private lemma root_ne {u e f : ℂ} (h : u^4=e*u^2+2*f*u+3) : u≠0 := by
  rintro rfl
  norm_num at h

/-- Comparing the quartic at its two distinct roots determines its two nonconstant
coefficients from their sum and product. -/
theorem pair_coordinates {e f u v : ℂ} (hd : u≠v)
    (hu : u^4=e*u^2+2*f*u+3) (hv : v^4=e*v^2+2*f*v+3) :
    e=chartE (u+v) (u*v) ∧ f=chartF (u+v) (u*v) := by
  have hp := mul_ne_zero (root_ne hu) (root_ne hv)
  have he : e*(u*v) = ((u+v)^2-u*v)*(u*v)+3 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hd : u-v ≠ 0)
    linear_combination u*hv-v*hu
  have hf : 2*f*(u*v) = -(u+v)*((u*v)^2+3) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hd : u-v ≠ 0)
    linear_combination v^2*hu-u^2*hv
  constructor
  · unfold chartE; field_simp [root_ne hu,root_ne hv]; linear_combination he
  · unfold chartF; field_simp [root_ne hu,root_ne hv]; linear_combination hf

/-- A square-root-free sextic for the product of a spectral pair. -/
def pairPolynomial (e f p : ℂ) := (p^2+e*p-3)*(p^2+3)^2-4*f^2*p^3

/-- On the base torus, the pair product determines its sum. Thus the coordinates X,y,t
and the rational amplitude are functions of a single one of the six product roots. -/
theorem product_resolvent {e f u v : ℂ} (hf : f≠0) (hd : u≠v)
    (hu : u^4=e*u^2+2*f*u+3) (hv : v^4=e*v^2+2*f*v+3) :
    let p := u*v
    p^2+3≠0 ∧ u+v= -2*f*p/(p^2+3) ∧ pairPolynomial e f p=0 := by
  let s := u+v
  let p := u*v
  have hp : p≠0 := mul_ne_zero (root_ne hu) (root_ne hv)
  have ⟨he,hf'⟩ := pair_coordinates hd hu hv
  change e=chartE s p at he
  change f=chartF s p at hf'
  have hsf : s*(p^2+3) = -2*f*p := by rw [hf']; unfold chartF; field_simp [hp]
  have hpn : p^2+3 ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hsf
    exact (mul_ne_zero (mul_ne_zero (by norm_num : (-2:ℂ)≠0) hf) hp) hsf.symm
  change p^2+3≠0 ∧ s= -2*f*p/(p^2+3) ∧ pairPolynomial e f p=0
  refine ⟨hpn,(eq_div_iff hpn).2 hsf,?_⟩
  rw [he,hf']
  unfold pairPolynomial chartE chartF
  field_simp [hp]; ring

/-- Distinct unordered spectral pairs have distinct products whenever e₃ is nonzero.
The proof reconstructs the sum from the product, then uses the elementary quadratic. -/
theorem product_separates (w l : Fin 4 → ℂ) (hl : Function.Injective l)
    (hr : ∀ i, l i^4=e2 w*l i^2+2*e3 w*l i+3) (hf : e3 w≠0)
    (i j k m : Fin 4) (hij : i<j) (hkm : k<m) (he : l i*l j=l k*l m) :
    i=k ∧ j=m := by
  have hs1 := (product_resolvent hf (hl.ne hij.ne) (hr i) (hr j)).2.1
  have hs2 := (product_resolvent hf (hl.ne hkm.ne) (hr k) (hr m)).2.1
  rw [he] at hs1
  have hsum : l i+l j=l k+l m := hs1.trans hs2.symm
  have z : (l i-l k)*(l i-l m)=0 := by linear_combination l i*hsum - he
  rcases mul_eq_zero.mp z with hk|hm
  · have ik := hl (sub_eq_zero.mp hk)
    subst k
    exact ⟨rfl,hl (add_left_cancel hsum)⟩
  · have im := hl (sub_eq_zero.mp hm)
    subst m
    have jk : j=k := hl (by linear_combination hsum)
    omega


/-- Discriminant of the spectral quartic factored by the chosen pair, its
complement, and their resultant. -/
theorem spectral_discriminant (s p : ℂ) (hp : p≠0) :
    disc (chartE s p) (chartF s p) = p^6*(Yc s p-4)*(Yc s p+12*Tc p)*(H (Yc s p) (Tc p))^2 := by
  unfold disc chartE chartF Yc Tc H
  field_simp [hp]; ring

private def numerator (a e f u : ℂ) := a*u^3+2*e*u^2+3*f*u+4
private def dspec (e f u : ℂ) := 4*u^3-2*e*u-2*f

private lemma numerator_product (x u v : ℂ) (hp : u*v≠0) :
    numerator (x*(u+v)) (chartE (u+v) (u*v)) (chartF (u+v) (u*v)) u *
      numerator (x*(u+v)) (chartE (u+v) (u*v)) (chartF (u+v) (u*v)) v =
      (u*v)^4*N x (Yc (u+v) (u*v)) (Tc (u*v)) := by
  let s := u+v
  let p := u*v
  let a := x*s
  let e := chartE s p
  let f := chartF s p
  let c := a*(s^2-p)+2*e*s+3*f
  let b := 4-a*s*p-2*e*p
  have row (z : ℂ) (hz : z^2=s*z-p) : numerator a e f z=c*z+b := by
    have h3 : z^3=(s^2-p)*z-s*p := by linear_combination (z+s)*hz
    dsimp [numerator,c,b]
    rw [h3,hz]
    ring
  have pair : (c*u+b)*(c*v+b) = c^2*p+c*b*s+b^2 := by dsimp [p,s]; ring
  change numerator a e f u * numerator a e f v = p^4*N x (Yc s p) (Tc p)
  rw [row u (by dsimp [s,p]; ring),row v (by dsimp [s,p]; ring),pair]
  have pn : p≠0 := hp
  dsimp only [c,b,a,e,f,chartE,chartF,N,Yc,Tc]
  field_simp [pn]; ring

private lemma denominator_product (u v : ℂ) (hp : u*v≠0) :
    (dspec (chartE (u+v) (u*v)) (chartF (u+v) (u*v)) u*u) *
      (dspec (chartE (u+v) (u*v)) (chartF (u+v) (u*v)) v*v) =
      -(u*v)^4*((Yc (u+v) (u*v))-4)*H (Yc (u+v) (u*v)) (Tc (u*v)) := by
  let s := u+v
  let p := u*v
  let e := chartE s p
  let f := chartF s p
  have pn : p ≠ 0 := hp
  have du : dspec e f u=(u-v)*(2*s*u-p-3/p) := by
    dsimp only [dspec,e,f,chartE,chartF]
    field_simp [pn]
    dsimp [s,p]
    ring
  have dv : dspec e f v=(v-u)*(2*s*v-p-3/p) := by
    dsimp only [dspec,e,f,chartE,chartF]
    field_simp [pn]
    dsimp [s,p]
    ring
  have pr : (2*s*u-p-3/p)*(2*s*v-p-3/p)=p^2*H (Yc s p) (Tc p) := by
    calc _ = (2*s)^2*p-(2*s)*(p+3/p)*s+(p+3/p)^2 := by dsimp [s,p]; ring
         _ = _ := by unfold H Yc Tc; field_simp [pn]; ring
  have pair : (u-v)*(v-u) = -(s^2-4*p) := by dsimp [s,p]; ring
  change dspec e f u*u*(dspec e f v*v) = _
  rw [du,dv]
  calc
    _ = ((u-v)*(v-u))*p*((2*s*u-p-3/p)*(2*s*v-p-3/p)) := by dsimp only [p]; ring
    _ = -(s^2-4*p)*p*(p^2*H (Yc s p) (Tc p)) := by rw [pair,pr]
    _ = _ := by change _ = -p^4*(Yc s p-4)*H (Yc s p) (Tc p)
                unfold Yc
                field_simp [pn]

/-- The two residues of the literal row operator have the symmetric amplitude N/H.
Non-vanishing of the spectral discriminant supplies all denominator factors of the pair. -/
theorem amplitude_pair (w l : Fin 4 → ℂ) (hl : Function.Injective l)
    (hr : ∀ i, l i^4 = e2 w*l i^2+2*e3 w*l i+3*e4 w) (hn : e4 w=1)
    (hd : disc (e2 w) (e3 w) ≠ 0) (hf : e3 w≠0) (i j : Fin 4) (hij : i≠j) :
    let s := l i+l j
    let p := l i*l j
    amplitude w l i * amplitude w l j = amp (Xc (e1 w) s) (Yc s p) (Tc p) := by
  let u := l i
  let v := l j
  let s := u+v
  let p := u*v
  have ru : u^4 = e2 w*u^2+2*e3 w*u+3 := by simpa [u,hn] using hr i
  have rv : v^4 = e2 w*v^2+2*e3 w*v+3 := by simpa [v,hn] using hr j
  have hp : p≠0 := mul_ne_zero (root_ne ru) (root_ne rv)
  have ⟨he,hf'⟩ := pair_coordinates (hl.ne hij) ru rv
  change e2 w=chartE s p at he
  change e3 w=chartF s p at hf'
  have hs : s≠0 := by intro h; rw [hf'] at hf; simp [chartF,h] at hf
  let x := Xc (e1 w) s
  have ha : x*s=e1 w := div_mul_cancel₀ _ hs
  have good : p^6*(Yc s p-4)*(Yc s p+12*Tc p)*H (Yc s p) (Tc p)^2 ≠ 0 := by
    rw [← spectral_discriminant s p hp, ← he, ← hf']; exact hd
  have hy : Yc s p-4≠0 := by intro hz; simp [hz] at good
  have hH : H (Yc s p) (Tc p)≠0 := by intro hz; simp [hz] at good
  have num := numerator_product x u v hp
  change numerator (x*s) (chartE s p) (chartF s p) u * numerator (x*s) (chartE s p) (chartF s p) v = _ at num
  rw [ha, ← he, ← hf'] at num
  have den := denominator_product u v hp
  change dspec (chartE s p) (chartF s p) u * u * (dspec (chartE s p) (chartF s p) v * v) =
      -p^4*(Yc s p-4)*H (Yc s p) (Tc p) at den
  rw [← he, ← hf'] at den
  simp only [amplitude, modes, rootDen_derivative w l hl hr, hn, mul_one]
  change numerator (e1 w) (e2 w) (e3 w) u / dspec (e2 w) (e3 w) u / u *
    (numerator (e1 w) (e2 w) (e3 w) v / dspec (e2 w) (e3 w) v / v) = amp x (Yc s p) (Tc p)
  rw [div_div, div_div, div_mul_div_comm, num, den]
  change p^4*N x (Yc s p) (Tc p) / _ = _
  unfold amp
  field_simp [hp,hy,hH]

/-- Jacobian from the sign-independent root-pair coordinates (X,s,p) to (A,chartE,chartF). -/
def physicalJac (x s p : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![s, x, 0; 0, 2*s, -1-3/p^2; 0, -(p+3/p)/2, -s*(1-3/p^2)/2]

/-- Jacobian for dX ∧ dy ∧ dt/t in the same (X,s,p) variables. -/
def logJac (s p : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, 0; 0, 2*s/p, -s^2/p^2; 0, 0, -2/p]

theorem physical_jac_det (x s p : ℂ) (hp : p≠0) :
    (physicalJac x s p).det = -s*p*H (Yc s p) (Tc p)/2 := by
  simp [physicalJac,Matrix.det_fin_three]
  unfold H Yc Tc
  field_simp [hp]; ring

theorem log_jac_det (s p : ℂ) (hp : p≠0) :
    (logJac s p).det = -4*s/p^2 := by
  simp [logJac,Matrix.det_fin_three]
  field_simp [hp]; ring

/-- The coefficient of the complete transformed three-form, including its factor of 1/8.
The signed normalized square root here is the original color Vandermonde divided by p³. -/
theorem density (x s p V : ℂ) (hp : p≠0) (hV : V≠0)
    (hy : Yc s p-4≠0) (hH : H (Yc s p) (Tc p) ≠0) :
    amp x (Yc s p) (Tc p)^2 * (physicalJac x s p).det / V =
      (1/8:ℂ) * formNumerator x (Yc s p) (Tc p) * (logJac s p).det / (V/p^3) := by
  rw [physical_jac_det x s p hp,log_jac_det s p hp]
  unfold amp formNumerator
  field_simp [hp,hV,hy,hH]; ring



/-- Quartic discriminant via the two classical invariants of a monic quartic. The signs of
its coefficients correspond to z⁴−A z³+chartE z²−chartF z+d. -/
private def colorDisc (a e f d : ℂ) :=
  (4*(e^2-3*a*f+12*d)^3 -
    (72*e*d+9*a*e*f-27*f^2-27*a^2*d-2*e^3)^2)/27

private theorem vand_squared (w : Fin 4 → ℂ) :
    (Type4Chart.colorVand w)^2 = colorDisc (e1 w) (e2 w) (e3 w) (e4 w) := by
  change _ = colorDisc (w 0+w 1+w 2+w 3) _ _ _
  unfold Type4Chart.colorVand colorDisc e2 e3 e4
  ring

private theorem discriminant_pair (x s p : ℂ) (hp : p≠0) :
    colorDisc (x*s) (chartE s p) (chartF s p) 1 = p^6*delta x (Yc s p) (Tc p) := by
  unfold colorDisc chartE chartF Yc Tc delta N J
  field_simp [hp]; ring

/-- The square root in the archived type-22 form can be chosen as a signed rational
function of the four colors and the pair product. -/
theorem signed_delta (w : Fin 4 → ℂ) (u v : ℂ) (hpair : u≠v)
    (hu : u^4=e2 w*u^2+2*e3 w*u+3) (hv : v^4=e2 w*v^2+2*e3 w*v+3)
    (hw : e4 w=1) (hs : u+v≠0) :
    (Type4Chart.colorVand w/(u*v)^3)^2 =
      delta (Xc (e1 w) (u+v)) (Yc (u+v) (u*v)) (Tc (u*v)) := by
  have hp := mul_ne_zero (root_ne hu) (root_ne hv)
  have ⟨he,hf⟩ := pair_coordinates hpair hu hv
  have h := discriminant_pair (Xc (e1 w) (u+v)) (u+v) (u*v) hp
  rw [show Xc (e1 w) (u+v)*(u+v) = e1 w from div_mul_cancel₀ _ hs, ← he, ← hf,
    ← hw, ← vand_squared] at h
  rw [div_pow, h]
  field_simp [root_ne hu,root_ne hv]

set_option backward.isDefEq.respectTransparency false in
/-- Verification of the rows of physicalJac along a real angular curve. -/
theorem physical_tangent (x s p : ℝ → ℂ) (z : ℝ) (a b c : ℂ)
    (hx : HasDerivAt x a z) (hs : HasDerivAt s b z) (hp : HasDerivAt p c z) (hn : p z≠0) :
    HasDerivAt (fun u=>x u*s u) (s z*a+x z*b) z ∧
    HasDerivAt (fun u=>chartE (s u) (p u)) (2*s z*b+(-1-3/(p z)^2)*c) z ∧
    HasDerivAt (fun u=>chartF (s u) (p u)) (-(p z+3/p z)/2*b-s z*(1-3/(p z)^2)/2*c) z := by
  have hI := (hasDerivAt_const z (3:ℂ)).div hp hn
  have hE := ((hs.fun_pow 2).sub hp).add hI
  have hF := ((hs.neg).mul (hp.add hI)).div_const 2
  refine ⟨?_, ?_, ?_⟩
  · rw [show s z*a+x z*b = a*s z+x z*b by ring]
    exact hx.mul hs
  · have eqE : 2*s z*b-c+(0*p z-3*c)/(p z)^2 = 2*s z*b+(-1-3/(p z)^2)*c := by
      field_simp [hn]; ring
    rw [← eqE]
    simpa only [chartE, Nat.reduceSub, pow_one, Nat.cast_ofNat, Pi.add_def, Pi.sub_def, Pi.div_def] using! hE
  · have eqF : (-b*(p z+3/p z)+(-s z)*(c+(0*p z-3*c)/(p z)^2))/2 =
        -(p z+3/p z)/2*b-s z*(1-3/(p z)^2)/2*c := by
      field_simp [hn]; ring
    rw [← eqF]
    simpa only [chartF, Pi.mul_def, Pi.neg_def, Pi.add_def, Pi.div_def] using! hF

set_option backward.isDefEq.respectTransparency false in
/-- The third row of the logarithmic Jacobian uses the derivative divided by t. -/
theorem mellin_tangent (s p : ℝ → ℂ) (z : ℝ) (b c : ℂ)
    (hs : HasDerivAt s b z) (hp : HasDerivAt p c z) (hn : p z≠0) :
    HasDerivAt (fun u=>Yc (s u) (p u)) (2*s z/p z*b-(s z)^2/(p z)^2*c) z ∧
    HasDerivAt (fun u=>Tc (p u)) (Tc (p z)*(-2/p z)*c) z := by
  constructor
  · have eqY : (2*s z*b*p z-(s z)^2*c)/(p z)^2 =
        2*s z/p z*b-(s z)^2/(p z)^2*c := by field_simp [hn]
    rw [← eqY]
    simpa only [Yc, Nat.reduceSub, pow_one, Nat.cast_ofNat, Pi.div_def] using!
      (hs.fun_pow 2).div hp hn
  · have eqT : (0*(p z)^2-1*(2*p z*c))/((p z)^2)^2 =
        Tc (p z)*(-2/p z)*c := by unfold Tc; field_simp [hn]; ring
    rw [← eqT]
    simpa only [Tc, Nat.reduceSub, pow_one, Nat.cast_ofNat, Pi.div_def] using!
      (hasDerivAt_const z (1:ℂ)).div (hp.fun_pow 2) (pow_ne_zero _ hn)


/-- Each pair contributes t^{-len}. This identity keeps the multinomial coefficient six
and the paper's convention that the positive length is n+1. -/
theorem parts_pair_expansion (w l : Fin 4 → ℂ) (hl : Function.Injective l)
    (hr : ∀ i, l i^4=e2 w*l i^2+2*e3 w*l i+3*e4 w) (hn : e4 w=1)
    (hd : disc (e2 w) (e3 w)≠0) (hf : e3 w≠0) (n : ℕ) :
    parts w n 2 = 6*∑ i : Fin 4, ∑ j : Fin 4, if i<j then
      let s := l i+l j
      let p := l i*l j
      amp (Xc (e1 w) s) (Yc s p) (Tc p)^2*(Tc p)⁻¹^(n+1) else 0 := by
  rw [parts_eq w l hl hr hn hd]
  change 6*(∑ i : Fin 4, ∑ j : Fin 4, if i<j then
    (modes w l i*l i^n)^2*(modes w l j*l j^n)^2 else 0) = _
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split_ifs with hij
  · have hne (k : Fin 4) : l k≠0 := root_ne (by simpa [hn] using hr k)
    have hmode (k : Fin 4) : modes w l k = amplitude w l k * l k :=
      (div_mul_cancel₀ _ (hne k)).symm
    dsimp only
    rw [hmode i, hmode j, ← amplitude_pair w l hl hr hn hd hf i j hij.ne]
    simp only [Tc,one_div,inv_inv,mul_pow,pow_succ]
    ring
  · rfl

private lemma weight_norm (θ : Phase) (i : Fin 4) :
    ‖torusWeights baseRadii θ i‖ = ‖baseRadii i‖ := by
  have nf (k : ℤ) (t : AddCircle (1:ℝ)) : ‖fourier k t‖ = 1 := by
    rw [fourier_apply]; exact Circle.norm_coe _
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [torusWeights,Fin.snoc_last,norm_mul,norm_prod,nf,prod_const_one,mul_one]
  · simp only [torusWeights,Fin.snoc_castSucc,norm_mul,nf,mul_one]

/-- Distinct moduli of the four original color weights give a distinguished
nonvanishing signed square root before normalization. -/
theorem base_vand_ne (θ : Phase) : Type4Chart.colorVand (torusWeights baseRadii θ) ≠ 0 := by
  let w := torusWeights baseRadii θ
  have h0 : ‖w 0‖=(10:ℝ)^6 := by rw [weight_norm]; norm_num [baseRadii]
  have h1 : ‖w 1‖=(10:ℝ)^3 := by rw [weight_norm]; norm_num [baseRadii]
  have h2 : ‖w 2‖=(10:ℝ) := by rw [weight_norm]; change ‖(10:ℂ)‖ = _; norm_num
  have h3 : ‖w 3‖=(10^10:ℝ)⁻¹ := by rw [weight_norm]; change ‖(10^10:ℂ)⁻¹‖ = _; norm_num
  have neq (i j : Fin 4) (h : ‖w i‖ ≠ ‖w j‖) : w i-w j ≠ 0 :=
    sub_ne_zero.mpr (fun e => h (congrArg norm e))
  change Type4Chart.colorVand w ≠ 0
  unfold Type4Chart.colorVand
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (neq 0 1 (by rw [h0,h1]; norm_num)) (neq 0 2 (by rw [h0,h2]; norm_num)))
    (neq 0 3 (by rw [h0,h3]; norm_num))) (neq 1 2 (by rw [h1,h2]; norm_num)))
    (neq 1 3 (by rw [h1,h3]; norm_num))) (neq 2 3 (by rw [h2,h3]; norm_num))

/-- Uniform coefficient bounds on the actual integration torus. -/
theorem base_coefficient_bounds (θ : Phase) :
    let w := torusWeights baseRadii θ
    ‖e2 w‖ ≤ 2*10^9 ∧ (5*10^9:ℝ) ≤ ‖e3 w‖ := by
  let w := torusWeights baseRadii θ
  have h0 : ‖w 0‖=(10:ℝ)^6 := by rw [weight_norm]; norm_num [baseRadii]
  have h1 : ‖w 1‖=(10:ℝ)^3 := by rw [weight_norm]; norm_num [baseRadii]
  have h2 : ‖w 2‖=(10:ℝ) := by rw [weight_norm]; change ‖(10:ℂ)‖ = _; norm_num
  have h3 : ‖w 3‖=(10^10:ℝ)⁻¹ := by rw [weight_norm]; change ‖(10^10:ℂ)⁻¹‖ = _; norm_num
  have fbound : (5*10^9:ℝ) ≤ ‖e3 w‖ := by
    have fr : ‖e3 w-w 0*w 1*w 2‖ ≤ 1 := by
      rw [show e3 w-w 0*w 1*w 2 = w 0*w 1*w 3+w 0*w 2*w 3+w 1*w 2*w 3 by unfold e3;ring]
      calc
        _ ≤ ‖w 0*w 1*w 3‖+‖w 0*w 2*w 3‖+‖w 1*w 2*w 3‖ := by
          linarith [norm_add_le (w 0*w 1*w 3 + w 0*w 2*w 3) (w 1*w 2*w 3),
            norm_add_le (w 0*w 1*w 3) (w 0*w 2*w 3)]
        _ ≤ _ := by norm_num [norm_mul,h0,h1,h2,h3]
    have f := (abs_le.mp ((abs_norm_sub_norm_le (e3 w) (w 0*w 1*w 2)).trans fr)).1
    norm_num [norm_mul,h0,h1,h2] at f ⊢
    linarith
  have ebound : ‖e2 w‖ ≤ 2*10^9 := by
    unfold e2
    grw [norm_add_le, norm_add_le, norm_add_le, norm_add_le, norm_add_le]
    norm_num [norm_mul,h0,h1,h2,h3]
  exact ⟨ebound,fbound⟩

private theorem base_sizes (θ : Phase) :
    let w := torusWeights baseRadii θ
    4*(‖e2 w‖+2)<‖e3 w‖^2 := by
  let w := torusWeights baseRadii θ
  obtain ⟨ebound,fbound⟩ := base_coefficient_bounds θ
  change ‖e2 w‖ ≤ 2*10^9 at ebound
  change (5*10^9:ℝ) ≤ ‖e3 w‖ at fbound
  change 4*(‖e2 w‖+2)<‖e3 w‖^2
  have hsq : (5*10^9:ℝ)^2 ≤ ‖e3 w‖^2 := by gcongr
  linarith

theorem base_third_ne (θ : Phase) : e3 (torusWeights baseRadii θ) ≠ 0 := by
  intro hf
  have h := base_sizes θ
  dsimp only at h
  rw [hf,norm_zero] at h
  linarith [norm_nonneg (e2 (torusWeights baseRadii θ))]

/-- The actual normalized color discriminant is nonzero everywhere on every
sheet of the sixfold type-22 cover of the base torus. -/
theorem base_delta_ne (θ : Phase) {u v : ℂ} (hne : u ≠ v)
    (hu : u^4=e2 (torusWeights baseRadii θ)*u^2+2*e3 (torusWeights baseRadii θ)*u+3)
    (hv : v^4=e2 (torusWeights baseRadii θ)*v^2+2*e3 (torusWeights baseRadii θ)*v+3) :
    let a := e1 (torusWeights baseRadii θ)
    delta (Xc a (u+v)) (Yc (u+v) (u*v)) (Tc (u*v)) ≠ 0 := by
  let w := torusWeights baseRadii θ
  have hw : e4 w=1 := by
    simpa only [e4,Fin.prod_univ_four] using prod_torusWeights baseRadii baseRadii_prod θ
  have hs : u+v ≠ 0 := by
    intro hz
    have h := (pair_coordinates hne hu hv).2
    rw [hz] at h
    exact base_third_ne θ (by simpa only [chartF,neg_zero,zero_mul,zero_div] using h)
  change delta (Xc (e1 w) (u+v)) (Yc (u+v) (u*v)) (Tc (u*v)) ≠ 0
  rw [← signed_delta w u v hne hu hv hw hs]
  exact pow_ne_zero _ (div_ne_zero (base_vand_ne θ) (pow_ne_zero _ (mul_ne_zero (root_ne hu) (root_ne hv))))

/-- The final quadratic factor of the archived common denominator detects whether
one of the six pair products has square 1 or 9. -/
theorem exceptional_factor (s p : ℂ) (hp : p≠0) :
    16*((chartF s p ^ 2-4*chartE s p)^2-64) =
      p^2*(p^2-1)*(p^2-9)*Bp (Yc s p) (Tc p) := by
  unfold chartF chartE Bp Yc Tc
  field_simp [hp]; ring

private lemma roots_of_square {a b : ℂ} (h:a^2=b^2) : a=b ∨ a= -b := by
  have h' : (a-b)*(a+b)=0 := by linear_combination h
  rcases mul_eq_zero.mp h' with he|he
  · exact Or.inl (sub_eq_zero.mp he)
  · exact Or.inr (by linear_combination he)

private lemma exceptional_ne (θ : Phase) :
    let w := torusWeights baseRadii θ
    (e3 w^2 - 4*e2 w)^2-64≠0 := by
  let w := torusWeights baseRadii θ
  change (e3 w^2-4*e2 w)^2-64≠0
  intro h
  have hs : (e3 w^2-4*e2 w)^2 = (8:ℂ)^2 := by linear_combination h
  have bound : ‖e3 w‖^2 ≤ 4*(‖e2 w‖+2) := by
    rw [← norm_pow]
    rcases roots_of_square hs with pos|neg
    · rw [show e3 w^2=4*(e2 w+2) by linear_combination pos, norm_mul]
      grw [norm_add_le]
      norm_num
    · rw [show e3 w^2=4*(e2 w-2) by linear_combination neg, norm_mul]
      grw [norm_sub_le]
      norm_num
  exact (not_le.mpr (base_sizes θ)) bound

/-- All eight factors of the archived common y,t denominator are uniformly nonzero
on the fixed torus for every pair of distinct spectral roots. -/
theorem base_pair_regular (θ : Phase) {u v : ℂ} (hne : u≠v)
    (hu : u^4=e2 (torusWeights baseRadii θ)*u^2+2*e3 (torusWeights baseRadii θ)*u+3)
    (hv : v^4=e2 (torusWeights baseRadii θ)*v^2+2*e3 (torusWeights baseRadii θ)*v+3) :
    let y := Yc (u+v) (u*v)
    let t := Tc (u*v)
    y≠0 ∧ y-4≠0 ∧ y+12*t≠0 ∧ H y t≠0 ∧ Bp y t≠0 ∧ t≠0 ∧ t-1≠0 ∧ 9*t-1≠0 := by
  let w := torusWeights baseRadii θ
  let s := u+v
  let p := u*v
  have hp : p≠0 := mul_ne_zero (root_ne hu) (root_ne hv)
  have ⟨he,hf⟩ := pair_coordinates hne hu hv
  change e2 w=chartE s p at he
  change e3 w=chartF s p at hf
  have hs : s≠0 := by
    intro hz
    apply base_third_ne θ
    change e3 w=0
    rw [hf]; simp [chartF,hz]
  have hd := base_regular θ
  change disc (e2 w) (e3 w)≠0 at hd
  rw [he,hf,spectral_discriminant s p hp] at hd
  have hz := exceptional_ne θ
  change (e3 w^2-4*e2 w)^2-64≠0 at hz
  rw [he,hf] at hz
  have hn : p^2*(p^2-1)*(p^2-9)*Bp (Yc s p) (Tc p) ≠ 0 := by
    rw [← exceptional_factor s p hp]
    exact mul_ne_zero (by norm_num) hz
  have factors := hd
  simp at factors
  have critical := hn
  simp at critical
  refine ⟨div_ne_zero (pow_ne_zero _ hs) hp, factors.1.1.2, factors.1.2, factors.2, critical.2,
    div_ne_zero one_ne_zero (pow_ne_zero _ hp), ?_, ?_⟩
  · intro h
    change 1/p^2-1=0 at h
    field_simp [hp] at h
    have e : p^2-1=0 := by linear_combination -h
    simp [e] at hn
  · intro h
    change 9*(1/p^2)-1=0 at h
    field_simp [hp] at h
    have e : p^2-9=0 := by linear_combination -h
    simp [e] at hn

theorem base_hermite_ne (θ : Phase) {u v : ℂ} (hne : u≠v)
    (hu : u^4=e2 (torusWeights baseRadii θ)*u^2+2*e3 (torusWeights baseRadii θ)*u+3)
    (hv : v^4=e2 (torusWeights baseRadii θ)*v^2+2*e3 (torusWeights baseRadii θ)*v+3) :
    hermiteDenominator (Yc (u+v) (u*v)) (Tc (u*v)) ≠ 0 := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := base_pair_regular θ hne hu hv
  unfold hermiteDenominator
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero h1 h2) h3) h4) h5) h6) h7) h8) (by norm_num)


/-- Actual (label-independent) type-22 integrand on the fixed torus, pointwise.
The root labeling is local to this identity. No global labeling is needed. -/
theorem base_pair_trace (θ : Phase) (n : ℕ) :
    let w := torusWeights baseRadii θ
    ∃ l : Fin 4 → ℂ, Function.Injective l ∧
      (∀ i, l i^4=e2 w*l i^2+2*e3 w*l i+3) ∧
      parts w n 2 = 6*∑ i : Fin 4, ∑ j : Fin 4, if i<j then
        let s := l i+l j
        let p := l i*l j
        amp (Xc (e1 w) s) (Yc s p) (Tc p)^2*(Tc p)⁻¹^(n+1) else 0 := by
  let w := torusWeights baseRadii θ
  have hd : disc (e2 w) (e3 w) ≠ 0 := base_regular θ
  obtain ⟨l,hl,hr⟩ := exists_simple_roots (e2 w) (e3 w) hd
  have hn : e4 w=1 := by
    simpa only [e4,Fin.prod_univ_four] using prod_torusWeights baseRadii baseRadii_prod θ
  refine ⟨l, hl, hr, ?_⟩
  exact parts_pair_expansion w l hl (by simpa only [hn,mul_one] using hr) hn hd (base_third_ne θ) n


/-- Any ordering of the simple roots gives the same six-pair trace. Choosing one at
each point only names that trace; the sum is the previously proved continuous integrand. -/
noncomputable def baseRoots (θ : Phase) : Fin 4 → ℂ :=
  Classical.choose (exists_simple_roots (e2 (torusWeights baseRadii θ))
    (e3 (torusWeights baseRadii θ)) (base_regular θ))

noncomputable def baseTrace (θ : Phase) (n : ℕ) : ℂ :=
  let w := torusWeights baseRadii θ
  let l := baseRoots θ
  6*∑ i : Fin 4, ∑ j : Fin 4, if i<j then
    let s := l i+l j
    let p := l i*l j
    amp (Xc (e1 w) s) (Yc s p) (Tc p)^2*(Tc p)⁻¹^(n+1) else 0

theorem baseTrace_eq (θ : Phase) (n : ℕ) :
    parts (torusWeights baseRadii θ) n 2 = baseTrace θ n := by
  let w := torusWeights baseRadii θ
  have roots := Classical.choose_spec (exists_simple_roots (e2 w) (e3 w) (base_regular θ))
  have hn : e4 w=1 := by
    simpa only [e4,Fin.prod_univ_four] using prod_torusWeights baseRadii baseRadii_prod θ
  exact parts_pair_expansion w (baseRoots θ) roots.1
    (by intro i; rw [hn, mul_one]; exact roots.2 i) hn (base_regular θ) (base_third_ne θ) n

/-- Formula (2), with its precise constants, for the complex period in the actual spectral
decomposition of the counting sequence. -/
theorem component_mellin_integral (n : ℕ) :
    component baseRadii 2 (n+1) = (1/24:ℂ) *
      ∫ θ : Phase, baseTrace θ n ∂torusMeasure := by
  change (1/24:ℂ)*(∫ θ : Phase, parts (torusWeights baseRadii θ) n 2 ∂torusMeasure) = _
  apply congrArg ((1/24:ℂ)*·)
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun θ => baseTrace_eq θ n))

end
end P10_A264947.Type22Chart
