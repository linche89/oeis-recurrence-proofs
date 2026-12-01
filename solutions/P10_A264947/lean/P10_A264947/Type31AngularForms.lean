import P10_A264947.Type211AngularForms
import P10_A264947.Type211AngularChange

namespace P10_A264947.Type31
open Type211 TracePullback RowSpectrum RegularSpectrum
noncomputable section
variable {r : Fin 4 → ℂ}

private def productFirst (f g : PairFirst r) : PairFirst r where
  val p := f.val p*g.val p
  d i p := f.d i p*g.val p+f.val p*g.d i p
  regular p hp := (f.regular p hp).mul (g.regular p hp)
  regular_d i p hp := ((f.regular_d i p hp).mul (g.regular p hp)).add
    ((f.regular p hp).mul (g.regular_d i p hp))
  gradient k θ x u v hp hu hv := (f.gradient k θ x u v hp hu hv).mul (g.gradient k θ x u v hp hu hv)

private def weightedForm (g : PairFirst r) (F : PairForm r)
    (h : ∀ i j p, OnPair r p → g.d j p*(F.v i).val p=g.d i p*(F.v j).val p) : PairForm r where
  v i := productFirst g (F.v i)
  closed i j p hp := by simp only [productFirst,F.closed i j p hp,h i j p hp]

private def subtractForm (F G : PairForm r) : PairForm r where
  v i := (F.v i).sub (G.v i)
  closed i j p hp := by simp only [PairFirst.sub,F.closed i j p hp,G.closed i j p hp]

private def ratioFirst (reg : TorusComponents.IsRegular r) :=
  productFirst (PairFirst.right (rootFirst reg))
    (PairFirst.left ((rootFirst reg).inv (fun _ hp => root_ne_zero hp)))

private def invScaleFirst (reg : TorusComponents.IsRegular r) :=
  let U := rootFirst reg
  let U2 := U.mul U
  PairFirst.left (U2.mul U2)

private theorem ratio_closed (reg : TorusComponents.IsRegular r) (i j : Fin 3) (p : PairPoint)
    (hp : OnPair r p) : (ratioFirst reg).d j p*((Type211.angularForms reg 2).v i).val p =
      (ratioFirst reg).d i p*((Type211.angularForms reg 2).v j).val p := by
  have h (k) := congrFun (congrFun (angularForms_matrix reg p hp) 2) k
  change (ratioFirst reg).d j p*_=(ratioFirst reg).d i p*_
  rw [h i,h j]
  simp only [ratioFirst,productFirst,PairFirst.left,PairFirst.right,First.inv,rootFirst]
  change (_*p.2.1⁻¹+p.2.2*(-_ / p.2.1^2))*((_-(p.2.2/p.2.1)*_)/((p.2.2/p.2.1)*p.2.1)) =
    (_*p.2.1⁻¹+p.2.2*(-_ / p.2.1^2))*((_-(p.2.2/p.2.1)*_)/((p.2.2/p.2.1)*p.2.1))
  field_simp [root_ne_zero hp.1,root_ne_zero hp.2.1] <;> ring

private theorem invScale_closed (reg : TorusComponents.IsRegular r) (i j : Fin 3) (p : PairPoint)
    (hp : OnPair r p) : (invScaleFirst reg).d j p*((Type211.angularForms reg 1).v i).val p =
      (invScaleFirst reg).d i p*((Type211.angularForms reg 1).v j).val p := by
  have h (k) := congrFun (congrFun (angularForms_matrix reg p hp) 1) k
  rw [h i,h j]
  simp only [invScaleFirst,PairFirst.left,First.mul,rootFirst]
  change _*(-4*(1/p.2.1^4)*Type4.rootSpeed (torusWeights r p.1) p.2.1 i/p.2.1) =
    _*(-4*(1/p.2.1^4)*Type4.rootSpeed (torusWeights r p.1) p.2.1 j/p.2.1)
  ring

def angularForms (reg : TorusComponents.IsRegular r) : Fin 3 → PairForm r :=
  let F := Type211.angularForms reg
  ![F 0,weightedForm (ratioFirst reg) (F 2) (ratio_closed reg),
    subtractForm (weightedForm (invScaleFirst reg) (F 1) (invScale_closed reg)) (F 2)]

theorem angularForms_matrix (reg : TorusComponents.IsRegular r) (p : PairPoint) (hp : OnPair r p) :
    (fun a k => ((angularForms reg a).v k).val p) = angleMatrix31 (torusWeights r p.1) p.2.1 p.2.2 := by
  funext a k
  have F (j) := congrFun (congrFun (Type211.angularForms_matrix reg p hp) j) k
  have H := angleMatrix31_column (torusWeights r p.1) p.2.1 p.2.2 k
  fin_cases a
  · exact (F 0).trans (congrFun H 0).symm
  · change (p.2.2*p.2.1⁻¹)*((Type211.angularForms reg 2).v k).val p = _
    rw [F 2]
    exact (congrFun H 1).symm
  · change ((p.2.1*p.2.1)*(p.2.1*p.2.1))*((Type211.angularForms reg 1).v k).val p -
      ((Type211.angularForms reg 2).v k).val p = _
    rw [F 1,F 2]
    trans (angleMatrix (torusWeights r p.1) p.2.1 p.2.2 1 k)/(1/p.2.1^4) -
          angleMatrix (torusWeights r p.1) p.2.1 p.2.2 2 k
    · simp <;> ring
    · exact (congrFun H 2).symm

end
end P10_A264947.Type31
