import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Measure.CharacteristicFunction
open Classical Finset BigOperators Set Filter Topology MeasureTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000
def asepTorusCharacter {I:Type*} [Fintype I] (k:I→ℤ):C(I→Circle,ℂ):=
  ⟨fun z=>∏i:I,((z i:Circle):ℂ)^k i,by
    apply continuous_finset_prod
    intro i hi
    exact (continuous_subtype_val.comp (continuous_apply i)).zpow₀ (k i) (fun z=>Or.inl (Circle.coe_ne_zero (z i)))⟩
theorem asepTorusCharacterZero {I:Type*} [Fintype I]:asepTorusCharacter (0:I→ℤ)=1:=by ext z; simp [asepTorusCharacter]
theorem asepTorusCharacterAdd {I:Type*} [Fintype I] (k l:I→ℤ):asepTorusCharacter (k+l)=asepTorusCharacter k*asepTorusCharacter l:=by
  ext z
  simp only [asepTorusCharacter,ContinuousMap.coe_mk,ContinuousMap.mul_apply,Pi.add_apply]
  simp_rw [zpow_add₀ (Circle.coe_ne_zero _)]
  rw [Finset.prod_mul_distrib]
theorem asepTorusCharacterStar {I:Type*} [Fintype I] (k:I→ℤ):star (asepTorusCharacter k)=asepTorusCharacter (-k):=by
  have h(z:Circle):star (z:ℂ)=(z:ℂ)⁻¹:=by
    rw [Complex.inv_def,Complex.normSq_eq_norm_sq,Circle.norm_coe]
    simp
  ext z
  simp only [asepTorusCharacter,ContinuousMap.star_apply,ContinuousMap.coe_mk,Pi.neg_apply,star_prod,zpow_neg]
  apply Finset.prod_congr rfl
  intro i hi
  change (starRingEnd ℂ) ((z i:ℂ)^k i)=((z i:ℂ)^k i)⁻¹
  rw [map_zpow₀]
  change (star (z i:ℂ))^k i=_
  rw [h,inv_zpow]
theorem asepTorusCharacterCoord {I:Type*} [Fintype I] [DecidableEq I] (i:I)(z:I→Circle):
    asepTorusCharacter (fun j=>if j=i then 1 else 0) z=(z i:ℂ):=by
  change (∏j:I,(z j:ℂ)^(if j=i then (1:ℤ) else 0))=_
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj;simp [hj]
  · simp
#print axioms asepTorusCharacterZero
#print axioms asepTorusCharacterAdd
#print axioms asepTorusCharacterStar
#print axioms asepTorusCharacterCoord
end
end ASEPTwoPin
