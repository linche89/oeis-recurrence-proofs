import P10_A264947.QuadraticChartDomain
import P10_A264947.Type4Specialization
import P10_A264947.RestrictEulerPeriod

namespace P10_A264947.QuadraticChart
open Grid Type4.RationalChart QuadraticAlgebra
noncomputable section

def axisNumber : Axis → Fin 3
  | .X => 0 | .y => 1 | .t => 2

def atCoords (q : Fin 3 → ℂ) := coords (q 0) (q 1) (q 2)

theorem chartValue (q : Fin 3 → ℂ) (p : Expr) :
    HasValue q (p.eval chartVars) (p.eval (atCoords q)) :=
  expr_value q chartVars (atCoords q) (fun i => by cases i <;> apply param_value) p

variable {ι : Type*} {δ : F}

def coverCoords (δ : F) (a : Axis) : Cover δ := algebraMap F (Cover δ) (chartVars a)

theorem partial_coord (nz : δ ≠ 0) (a b : Axis) :
    liftDeriv δ nz (parameterDeriv (axisNumber a)) (coverCoords δ b) = if b=a then 1 else 0 := by
  rw [coverCoords,liftDeriv_embed]
  cases a <;> cases b <;> simp [axisNumber,chartVars,coords,partial_param]

theorem eval_cover (p : Expr) :
    p.eval (coverCoords δ) = algebraMap F (Cover δ) (p.eval chartVars) :=
  (p.map_eval _ _).symm

def Domain.coord (G : Domain ι δ) (i : Fin 3) : G.algebra :=
  ⟨algebraMap F (Cover δ) (param i),G.embed_mem _ (fun p => ⟨_,param_value (G.point p) i⟩)⟩

theorem Domain.eval_coord (G : Domain ι δ) (p : ι) (i : Fin 3) :
    G.evaluation p (G.coord i) = G.point p i := by
  have hz : HasValue (G.point p) 0 0 := by simpa using HasValue.const (G.point p) 0
  change valueAt (G.point p) (param i)+valueAt (G.point p) 0*G.root p=_
  rw [(param_value (G.point p) i).value_eq,hz.value_eq,zero_mul,add_zero]

def Domain.logDerivs (G : Domain ι δ) (nz : δ≠0) : Fin 3 → Derivation ℂ G.algebra G.algebra :=
  ![G.partial nz 0,G.partial nz 1,G.coord 2 • G.partial nz 2]

theorem Domain.logDerivs_apply (G : Domain ι δ) (nz : δ≠0) (f : G.algebra) (j : Fin 3) :
    ((G.logDerivs nz j f : G.algebra) : Cover δ) =
      (if j=2 then algebraMap F (Cover δ) (param 2) else 1) * liftDeriv δ nz (parameterDeriv j) f.val := by
  fin_cases j <;> simp [Domain.logDerivs,Domain.partial,Domain.coord,smul_eq_mul]

private theorem param_ne (i : Fin 3) : param i ≠ 0 :=
  (param_value (fun _ => (1:ℂ)) i).ne_zero one_ne_zero

def Domain.parameterUnit (G : Domain ι δ) (hn : ∀ p, G.point p 2 ≠ 0) : G.algebraˣ where
  val := G.coord 2
  inv := ⟨algebraMap F (Cover δ) (param 2)⁻¹,G.embed_mem _ fun p => ⟨_,(param_value _ 2).inv (hn p)⟩⟩
  val_inv := Subtype.ext (by
    change algebraMap F (Cover δ) (param 2) * algebraMap F (Cover δ) (param 2)⁻¹=1
    rw [← map_mul,mul_inv_cancel₀ (param_ne _),map_one])
  inv_val := Subtype.ext (by
    change algebraMap F (Cover δ) (param 2)⁻¹ * algebraMap F (Cover δ) (param 2)=1
    rw [← map_mul,inv_mul_cancel₀ (param_ne _),map_one])

theorem Domain.logDerivs_t (G : Domain ι δ) (nz : δ≠0) (hn : ∀ p, G.point p 2 ≠ 0) :
    G.logDerivs nz 0 (G.parameterUnit hn : G.algebra)=0 ∧
    G.logDerivs nz 1 (G.parameterUnit hn : G.algebra)=0 ∧
    G.logDerivs nz 2 (G.parameterUnit hn : G.algebra)=G.parameterUnit hn := by
  refine ⟨Subtype.ext ?_,Subtype.ext ?_,Subtype.ext ?_⟩ <;>
    rw [G.logDerivs_apply] <;>
    change (if _ then _ else _) * liftDeriv δ nz _ ((G.coord 2 : G.algebra) : Cover δ) = _ <;>
    simp [Domain.parameterUnit,Domain.coord,liftDeriv_embed,partial_param]

variable [Fact (∀ z : F, z^2 ≠ δ + 0*z)]

def fieldParameter : (Cover δ)ˣ :=
  Units.mk0 (coverCoords δ .t) ((map_ne_zero (algebraMap F (Cover δ))).mpr (param_ne 2))

/-- The algebraic identity only uses the three derivatives. Its two
primitives will be evaluated using the actual contour period. -/
def fieldPeriod (nz : δ ≠ 0) : Mellin.ClosedPeriod ℂ (Cover δ) where
  t := fieldParameter
  dx := liftDeriv δ nz (parameterDeriv 0)
  dy := liftDeriv δ nz (parameterDeriv 1)
  theta := coverCoords δ .t • liftDeriv δ nz (parameterDeriv 2)
  dx_t := partial_coord nz .X .t
  dy_t := partial_coord nz .y .t
  theta_t := by
    change coverCoords δ .t * liftDeriv δ nz (parameterDeriv (axisNumber .t)) (coverCoords δ .t) = _
    rw [partial_coord]
    simp [fieldParameter]
    rfl
  integrate := 0
  stokes_x _ := rfl
  stokes_y _ := rfl
  stokes_theta _ := rfl

end
end P10_A264947.QuadraticChart
