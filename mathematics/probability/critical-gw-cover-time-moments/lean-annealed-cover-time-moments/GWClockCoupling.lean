import GWClockCenter

open scoped BigOperators ENNReal NNReal
open MeasureTheory Filter Topology
noncomputable section
namespace GWCover
attribute [local instance] Classical.propDecidable

def stepPoint (s : ℝ) (m : ℕ) : ℝ≥0 := Real.toNNReal ((m:ℝ)/s)

def completionCoupling {n : ℕ} (p : ℕ→ℝ≥0∞) (ret : Bool) : Measure (ℝ≥0×ℝ≥0) :=
  Measure.sum fun x : Word n=>treeSampleWeight p x • Measure.sum fun m : ℕ=>
    wordCompleteMass x ret m • Measure.map
      (fun y : ℝ≥0 => (stepPoint (normalizedStepScale n) m,y))
      (clockLaw (normalizedStepScale n) m)

theorem coupling_evaluate {n : ℕ} (p : ℕ→ℝ≥0∞) (ret : Bool)
    (F : (ℝ≥0×ℝ≥0)→ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z,F z ∂completionCoupling (n:=n) p ret) =
      ∫⁻ x : Word n,∑' m : ℕ,wordCompleteMass x ret m *
        (∫⁻ y,F (stepPoint (normalizedStepScale n) m,y) ∂clockLaw (normalizedStepScale n) m) ∂treeLaw p := by
  unfold completionCoupling
  rw [treeLaw_lintegral,lintegral_sum_measure]
  apply tsum_congr
  intro x
  rw [lintegral_smul_measure,lintegral_sum_measure]
  change treeSampleWeight p x * _ = treeSampleWeight p x * _
  congr 1
  apply tsum_congr
  intro m
  rw [lintegral_smul_measure,lintegral_map hF (by fun_prop)]
  rfl

theorem coupling_fst {n : ℕ} (p : ℕ→ℝ≥0∞) (ret : Bool) :
    Measure.map Prod.fst (completionCoupling (n:=n) p ret) = annealedStepLaw (n:=n) p ret := by
  apply Measure.ext_of_lintegral
  intro F hF
  rw [lintegral_map hF (by fun_prop),coupling_evaluate _ _ _ (by fun_prop),annealedStepLaw_evaluate]
  congr 1
  funext x
  apply tsum_congr
  intro m
  letI := clockLaw_isProbability (normalizedStepScale n) m
  simp [stepPoint]

theorem coupling_snd {n : ℕ} (p : ℕ→ℝ≥0∞) (ret : Bool) :
    Measure.map Prod.snd (completionCoupling (n:=n) p ret) = annealedClockLaw (n:=n) p ret := by
  apply Measure.ext_of_lintegral
  intro F hF
  rw [lintegral_map hF (by fun_prop),coupling_evaluate _ _ _ (by fun_prop),annealedClockLaw_evaluate]

theorem coupling_second_exact {n : ℕ} (p : ℕ→ℝ≥0∞) (ret : Bool) :
    (∫⁻ z,ENNReal.ofReal (((z.2:ℝ)-(z.1:ℝ))^2) ∂completionCoupling (n:=n) p ret) =
      ENNReal.ofReal (normalizedStepScale n)⁻¹ *
        (∫⁻ x,(x:ℝ≥0∞) ∂annealedStepLaw (n:=n) p ret) := by
  let s := normalizedStepScale n
  have hs : 0<s := zero_lt_one.trans_le (normalizedStepScale_one_le n)
  rw [coupling_evaluate _ _ _ (by fun_prop),annealedStepLaw_evaluate]
  rw [←lintegral_const_mul'' _ (measurable_of_countable _).aemeasurable]
  apply lintegral_congr
  intro x
  rw [←ENNReal.tsum_mul_left]
  apply tsum_congr
  intro m
  have hm : (stepPoint s m:ℝ)=(m:ℝ)/s := Real.coe_toNNReal _ (by positivity)
  change wordCompleteMass x ret m * (∫⁻ y,ENNReal.ofReal (((y:ℝ)-(stepPoint s m:ℝ))^2) ∂clockLaw s m)
     = ENNReal.ofReal s⁻¹ * (wordCompleteMass x ret m * (stepPoint s m:ℝ≥0∞))
  rw [hm,clock_centered_second s hs m,ENNReal.ofReal_inv_of_pos hs]
  have he : (stepPoint s m:ℝ≥0∞) = ENNReal.ofReal ((m:ℝ)/s) := rfl
  rw [he,←mul_left_comm,←ENNReal.ofReal_inv_of_pos hs,←ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

#print axioms coupling_fst
#print axioms coupling_snd
#print axioms coupling_second_exact
end GWCover
