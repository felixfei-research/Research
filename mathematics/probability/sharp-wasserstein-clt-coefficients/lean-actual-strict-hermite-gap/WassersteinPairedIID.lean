import WassersteinCouplingUpper
import WassersteinIID

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators
noncomputable section
namespace HermiteGap

def pairedIID (n : ℕ) : Measure Plane :=
  (Measure.pi (fun _ : Fin n => trueScalarLaw.prod trueScalarLaw)).map
    (fun z => (scale n * ∑ j, (z j).1, scale n * ∑ j, (z j).2))

theorem explicit_paired_iid_law (n : ℕ) : pairedIID n = jointSumLaw n := by
  let P := Measure.pi (fun _ : Fin n => trueScalarLaw)
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
  have he := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
    (fun _ => trueScalarLaw) (fun _ => trueScalarLaw)
  let S : (Fin n → ℝ) → ℝ := fun z => scale n * ∑ j,z j
  have hs : Measurable S := by unfold S; fun_prop
  have hm : P.map S = normalizedSumLaw n := by
    rw [normalizedSumLaw,← iid_matches_convolution n,iidSum,Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  unfold pairedIID jointSumLaw
  rw [←hm, Measure.map_prod_map P P hs hs,←he.map_eq]
  change _ = ((Measure.pi (fun _ : Fin n => trueScalarLaw.prod trueScalarLaw)).map e).map (Prod.map S S)
  rw [Measure.map_map (hs.prodMap hs) e.measurable]
  rfl

end HermiteGap
