import LiebActualReflectionLinePoincare
import Mathlib.MeasureTheory.Group.Prod

/-! Exact sum/difference coordinate change for the two particle coordinates.
The parameter t is half their difference and c their sum; determinant
has absolute value one. The measure proof uses two literal Haar shears
and a swap, not an assumed Jacobian factor. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal
namespace LiebFiniteSpinSewing

def actualPairCoordinateShear : (ℝ×ℝ)≃ᵐ (ℝ×ℝ) where
  toFun p := (p.2/2+p.1,p.2/2-p.1)
  invFun p := ((p.1-p.2)/2,p.1+p.2)
  left_inv p := by ext <;> dsimp <;> ring
  right_inv p := by ext <;> dsimp <;> ring
  measurable_toFun := ((measurable_snd.div_const 2).add measurable_fst).prodMk ((measurable_snd.div_const 2).sub measurable_fst)
  measurable_invFun := ((measurable_fst.sub measurable_snd).div_const 2).prodMk (measurable_fst.add measurable_snd)

theorem actual_pair_coordinate_shear_apply (t c : ℝ) :
    actualPairCoordinateShear (t,c)=(c/2+t,c/2-t) := rfl

theorem actual_pair_coordinate_shear_symm_apply (u v : ℝ) :
    actualPairCoordinateShear.symm (u,v)=((u-v)/2,u+v) := rfl

theorem actual_pair_coordinate_shear_continuous : Continuous actualPairCoordinateShear :=
  ((continuous_snd.div_const 2).add continuous_fst).prodMk ((continuous_snd.div_const 2).sub continuous_fst)

theorem actual_pair_coordinate_shear_inverse_continuous : Continuous actualPairCoordinateShear.symm :=
  ((continuous_fst.sub continuous_snd).div_const 2).prodMk (continuous_fst.add continuous_snd)

theorem actual_pair_coordinate_shear_measure :
    MeasurePreserving actualPairCoordinateShear ((volume:Measure ℝ).prod volume) ((volume:Measure ℝ).prod volume) := by
  have h1 : MeasurePreserving (fun p : ℝ×ℝ=>(p.1,p.1/2+p.2))
      ((volume:Measure ℝ).prod volume) ((volume:Measure ℝ).prod volume) :=
    (MeasurePreserving.id volume).skew_product
      ((measurable_fst.div_const 2).add measurable_snd)
      (Filter.Eventually.of_forall fun a=>map_add_left_eq_self (volume:Measure ℝ) (a/2))
  have h2 := measurePreserving_prod_sub (volume:Measure ℝ) volume
  have hsw := Measure.measurePreserving_swap (μ:=(volume:Measure ℝ)) (ν:=(volume:Measure ℝ))
  convert h2.comp (hsw.comp (h1.comp hsw)) using 1
  funext p
  ext <;> dsimp [actualPairCoordinateShear,Function.comp_def] <;> ring

theorem actual_pair_coordinate_reflect (t c : ℝ) :
    actualPairCoordinateShear (-t,c)=Prod.swap (actualPairCoordinateShear (t,c)) := by
  ext <;> dsimp [actualPairCoordinateShear] <;> ring

#print axioms actual_pair_coordinate_shear_apply
#print axioms actual_pair_coordinate_shear_symm_apply
#print axioms actual_pair_coordinate_shear_continuous
#print axioms actual_pair_coordinate_shear_inverse_continuous
#print axioms actual_pair_coordinate_shear_measure
#print axioms actual_pair_coordinate_reflect
end LiebFiniteSpinSewing
