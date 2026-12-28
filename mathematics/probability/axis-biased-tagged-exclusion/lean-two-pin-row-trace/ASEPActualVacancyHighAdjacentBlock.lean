import ASEPActualVacancyHighOutputMass
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualHomogeneousMassScale (n:ℕ) (z:ℂ) (f:Finset Site→ℂ):
    homogeneousSqMass n (fun B=>z*f B)=ENNReal.ofReal (‖z‖^2)*homogeneousSqMass n f:=by
  unfold homogeneousSqMass
  rw [←ENNReal.tsum_mul_left]
  apply tsum_congr
  intro B
  split_ifs
  · rw [norm_mul,mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]
  · simp

def actualHighTaggedOutput (r:ℕ→ℝ) (j:TaggedShiftKind) (u:ℕ→Finset Site→ℂ)
    (hu:∀n,Summable fun B=>‖u n B‖^2) (m:ℕ):Finset Site→ℂ:=
  actualHighDegreeOutput m (r m) (actualTaggedDifference j (u m)) (actualTaggedDifference_l2 j _ (hu m))

theorem actualHighTaggedOutput_l2 (r:ℕ→ℝ) (j:TaggedShiftKind) (u:ℕ→Finset Site→ℂ)
    (hu:∀n,Summable fun B=>‖u n B‖^2) (m:ℕ):Summable fun B=>‖actualHighTaggedOutput r j u hu m B‖^2:=
  actualHighDegreeOutput_l2 _ _ _ _

theorem actualHighVacancyAdjacentRaiseMass (r:ℕ→ℝ) (j:TaggedShiftKind) (a:Site)
    (u:ℕ→Finset Site→ℂ) (hu:∀n,Summable fun B=>‖u n B‖^2) (m:ℕ) (z:ℂ):
    homogeneousSqMass (m+1) (fun B=>z*actualHighDegreeOutput (m+1) (r (m+1))
      (actualPinCreation a (actualHighTaggedOutput r j u hu m))
      (actualPinCreation_l2 a _ (actualHighTaggedOutput_l2 r j u hu m)) B)≤
      64*ENNReal.ofReal (‖z‖^2)*(m:ℝ≥0∞)*complexExchangeEnergy m (u m):=by
  rw [actualHomogeneousMassScale]
  apply (mul_le_mul_left' (actualHighDegreeOutput_mass _ _ _ _) _).trans
  apply (mul_le_mul_left' (mul_le_mul_left' (actualPinCreation_mass m a _) 4) _).trans
  apply (mul_le_mul_left' (mul_le_mul_left' (actualHighTaggedOutputMass j m (r m) (u m) (hu m)) 4) _).trans
  ring_nf
  exact le_rfl

theorem actualHighVacancyAdjacentLowerMass (r:ℕ→ℝ) (j:TaggedShiftKind) (a:Site)
    (u:ℕ→Finset Site→ℂ) (hu:∀n,Summable fun B=>‖u n B‖^2) (m:ℕ) (z:ℂ):
    homogeneousSqMass m (fun B=>z*actualHighDegreeOutput m (r m)
      (pinSlice a (actualHighTaggedOutput r j u hu (m+1)))
      (pinSlice_l2 _ a (actualHighTaggedOutput_l2 r j u hu (m+1))) B)≤
      64*ENNReal.ofReal (‖z‖^2)*((m+1:ℕ):ℝ≥0∞)*complexExchangeEnergy (m+1) (u (m+1)):=by
  rw [actualHomogeneousMassScale]
  apply (mul_le_mul_left' (actualHighDegreeOutput_mass _ _ _ _) _).trans
  apply (mul_le_mul_left' (mul_le_mul_left' (actualVacancyPinSliceMass m a _) 4) _).trans
  apply (mul_le_mul_left' (mul_le_mul_left' (actualHighTaggedOutputMass j (m+1) (r (m+1)) (u (m+1)) (hu (m+1))) 4) _).trans
  ring_nf
  exact le_rfl

#print axioms actualHomogeneousMassScale
#print axioms actualHighVacancyAdjacentRaiseMass
#print axioms actualHighVacancyAdjacentLowerMass
end
end ASEPTwoPin
