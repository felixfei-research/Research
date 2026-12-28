import ASEPActualMaskedPinLowParent
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def unmaskedPinDifference (a b:Site) (g:Finset Site→ℂ) (B:Finset Site):ℂ:=
  if a∉B∧b∉B then g (insert a B)-g (insert b B) else 0

theorem pinDifference_decomposition (a b:Site) (g:Finset Site→ℂ) (B:Finset Site):
    pinSlice a g B-pinSlice b g B=
      unmaskedPinDifference a b g B+maskedPinSlice a b g B-maskedPinSlice b a g B:=by
  by_cases ha:a∈B <;> by_cases hb:b∈B <;> simp [pinSlice,unmaskedPinDifference,maskedPinSlice,ha,hb]

theorem unmaskedPinDifference_l2 (a b:Site) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    Summable fun B=>‖unmaskedPinDifference a b g B‖^2:=by
  have h:(Summable fun B=>2*(‖pinSlice a g B‖^2+‖pinSlice b g B‖^2)):=
    ((pinSlice_l2 g a hg).add (pinSlice_l2 g b hg)).mul_left 2
  apply Summable.of_nonneg_of_le (fun _=>sq_nonneg _) _ h
  intro B
  unfold unmaskedPinDifference
  split_ifs with hn
  · have he:‖g (insert a B)-g (insert b B)‖≤‖g (insert a B)‖+‖g (insert b B)‖:=norm_sub_le _ _
    have hs:‖g (insert a B)-g (insert b B)‖^2≤(‖g (insert a B)‖+‖g (insert b B)‖)^2:=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 he
    simp [pinSlice,hn.1,hn.2]
    nlinarith [sq_nonneg (‖g (insert a B)‖-‖g (insert b B)‖)]
  · simp
    positivity

theorem swap_insert_endpoint (a b:Site) (A:Finset Site) (ha:a∉A) (hb:b∉A):
    swapSet a b (insert a A)=insert b A:=by
  unfold swapSet
  rw [Finset.map_insert]
  simp only [Equiv.coe_toEmbedding,Equiv.swap_apply_left]
  have h:swapSet a b A=A:=swapSet_fixed_of_both a b A (by simp [ha,hb])
  exact congrArg (insert b) h

theorem unmaskedPinDifference_mass (m:ℕ) (a b:Site) (g:Finset Site→ℂ):
    homogeneousSqMass m (unmaskedPinDifference a b g)≤bondEnergy (m+1) g a b:=by
  classical
  unfold homogeneousSqMass
  let f:=fun A:Finset Site=>if A.card=m then ENNReal.ofReal (‖unmaskedPinDifference a b g A‖^2) else 0
  have hf:Function.support f⊆{A:Finset Site|a∉A}:=by
    intro A hA
    by_contra hh
    change ¬a∉A at hh
    have ha:a∈A:=by tauto
    exact hA (by simp [f,unmaskedPinDifference,ha])
  change (∑' A,f A)≤_
  rw [←tsum_subtype_eq_of_support_subset hf]
  unfold bondEnergy
  apply le_trans _ (ENNReal.tsum_comp_le_tsum_of_injective (insert_injective_away a) (bondGrad (m+1) g a b))
  apply ENNReal.tsum_le_tsum
  intro A
  have ha:a∉A.val:=A.property
  have hc:(insert a A.val).card=A.val.card+1:=Finset.card_insert_of_notMem ha
  unfold f unmaskedPinDifference bondGrad
  by_cases hB:A.val.card=m
  · by_cases hb:b∈A.val
    · simp [hB,hb,ha]
    · rw [if_pos hB,if_pos ⟨ha,hb⟩,if_pos (by rw [hc,hB]),swap_insert_endpoint a b A.val ha hb]
  · simp [hB]

theorem unmaskedPinDifference_neighbor (m:ℕ) (a b:Site) (hab:neighbor a b) (g:Finset Site→ℂ):
    homogeneousSqMass m (unmaskedPinDifference a b g)≤complexExchangeEnergy (m+1) g:=by
  apply (unmaskedPinDifference_mass m a b g).trans
  rw [global_eq_bonds]
  have h:=ENNReal.le_tsum (f:=weightedBond (m+1) g) (a,b)
  unfold weightedBond at h
  rw [if_pos hab] at h
  exact h

theorem unmaskedPinDifference_lowChild (m:ℕ) (δ:ℝ) (a b:Site) (hab:neighbor a b)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    homogeneousSqMass m (unmaskedPinDifference a b (actualPhysicalBallProjection (m+1) (by omega) δ g hg))≤
      volume (actualMomentumBall δ)*complexExchangeEnergy (m+1) g:=by
  apply (unmaskedPinDifference_mass m _ _ _).trans
  have h:=actualFixedBondBallLocalization (m+1) (by omega) δ g hg a b
  unfold bondEnergy
  convert h using 1
  apply tsum_congr
  intro A
  unfold bondGrad fullMarkedMass
  simp [hab,markedNorm,ENNReal.ofReal_pow,ofReal_norm]

#print axioms pinDifference_decomposition
#print axioms unmaskedPinDifference_neighbor
#print axioms unmaskedPinDifference_lowChild
end
end ASEPTwoPin
