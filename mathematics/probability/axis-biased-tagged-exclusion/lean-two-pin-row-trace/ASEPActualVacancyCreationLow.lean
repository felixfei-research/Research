import ASEPActualExponentialCutoffAbsorption
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def actualPinCreation (a:Site) (g:Finset Site→ℂ) (B:Finset Site):ℂ:=
  if a∈B then g (B.erase a) else 0

theorem actualEraseInjective (a:Site):
    Function.Injective (fun B:{B:Finset Site//a∈B}=>B.val.erase a):=by
  intro B C h
  apply Subtype.ext
  have hh:=congrArg (insert a) h
  simpa only [Finset.insert_erase B.property,Finset.insert_erase C.property] using hh

theorem actualPinCreation_l2 (a:Site) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    Summable fun B=>‖actualPinCreation a g B‖^2:=by
  classical
  let S:Set (Finset Site):={B|a∈B}
  have hs:Summable ((fun B=>‖g (B.erase a)‖^2) ∘ (Subtype.val:S→Finset Site)):=
     hg.comp_injective (actualEraseInjective a)
  have ht:=summable_subtype_iff_indicator.mp hs
  apply (summable_congr (f:=S.indicator (fun B=>‖g (B.erase a)‖^2)) (g:=fun B=>‖actualPinCreation a g B‖^2) ?_).mp ht
  intro B
  by_cases ha:a∈B
  · rw [Set.indicator_of_mem (show B∈S by exact ha)];simp [actualPinCreation,ha]
  · rw [Set.indicator_of_notMem (show B∉S by exact ha)];simp [actualPinCreation,ha]

theorem actualPinCreation_mass (m:ℕ) (a:Site) (g:Finset Site→ℂ):
    homogeneousSqMass (m+1) (actualPinCreation a g)≤homogeneousSqMass m g:=by
  classical
  unfold homogeneousSqMass
  let f:=fun B:Finset Site=>if B.card=m+1 then ENNReal.ofReal (‖actualPinCreation a g B‖^2) else 0
  have hs:Function.support f⊆{B:Finset Site|a∈B}:=by
    intro B hB
    by_contra h
    change a∉B at h
    exact hB (by simp [f,actualPinCreation,h])
  change (∑' B,f B)≤_
  rw [←tsum_subtype_eq_of_support_subset hs]
  apply le_trans _ (ENNReal.tsum_comp_le_tsum_of_injective (actualEraseInjective a) _)
  apply ENNReal.tsum_le_tsum
  intro B
  have ha:a∈B.val:=B.property
  have hc:(B.val.erase a).card+1=B.val.card:=by rw [Finset.card_erase_add_one ha]
  change f B.val≤_
  unfold f actualPinCreation
  rw [if_pos ha]
  by_cases h:B.val.card=m+1
  · have hh:(B.val.erase a).card=m:=by omega
    simp [h,hh]
  · simp [h]

theorem actualLowPinCreation (m:ℕ) (a:Site) (δ:ℝ) (g:Finset Site→ℂ)
    (hg:Summable fun B=>‖g B‖^2):
    homogeneousSqMass (m+1) (actualPhysicalBallProjection (m+1) (by omega) δ (actualPinCreation a g) (actualPinCreation_l2 a g hg))≤
      ((m+1:ℕ):ℝ≥0∞)*volume (actualMomentumBall δ)*homogeneousSqMass m g:=by
  apply (actualAnchorLowParentProjection (m+1) (by omega) δ a _ _ (fun B h=>by simp [actualPinCreation,h])).trans
  exact mul_le_mul_left' (actualPinCreation_mass m a g) _

theorem actualNumberProjection (a:Site) (g:Finset Site→ℂ) (B:Finset Site):
    actualPinCreation a (pinSlice a g) B=if a∈B then g B else 0:=by
  unfold actualPinCreation
  split_ifs with ha
  · rw [pinSlice,if_neg (Finset.notMem_erase _ _),Finset.insert_erase ha]
  · rfl

theorem actualNumberProjectionMass (m:ℕ) (a:Site) (g:Finset Site→ℂ):
    homogeneousSqMass m (actualPinCreation a (pinSlice a g))≤homogeneousSqMass m g:=by
  unfold homogeneousSqMass
  apply ENNReal.tsum_le_tsum;intro B
  rw [actualNumberProjection]
  split_ifs <;> simp

theorem actualLowNumberProjection (m:ℕ) (hm:0<m) (a:Site) (δ:ℝ) (g:Finset Site→ℂ)
    (hg:Summable fun B=>‖g B‖^2):
    homogeneousSqMass m (actualPhysicalBallProjection m hm δ (actualPinCreation a (pinSlice a g)) (actualPinCreation_l2 a _ (pinSlice_l2 g a hg)))≤
      (m:ℝ≥0∞)*volume (actualMomentumBall δ)*homogeneousSqMass m g:=by
  apply (actualAnchorLowParentProjection m hm δ a _ _ (fun B h=>by simp [actualPinCreation,h])).trans
  exact mul_le_mul_left' (actualNumberProjectionMass m a g) _

#print axioms actualLowPinCreation
#print axioms actualNumberProjection
#print axioms actualLowNumberProjection
end
end ASEPTwoPin
