import GWQuenchedMoments
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

open scoped BigOperators ENNReal NNReal
open Filter MeasureTheory
noncomputable section
namespace GWCover

def logEnvelope (Z : ℝ) (j : ℕ) : ℝ :=
  (j:ℝ)*Real.log 32 + 1 + Real.log (1+Z)

theorem log_cover_le {N Z : ℝ} (hN : 0≤N) (hZ : 0≤Z) (j : ℕ)
    (h : N≤(32:ℝ)^j*Z) :
    Real.sqrt (Real.log (1+N))≤logEnvelope Z j := by
  have hpow : 1≤(32:ℝ)^j := one_le_pow₀ (by norm_num)
  have hp : 0<(32:ℝ)^j := by positivity
  have hlog : Real.log (1+N)≤(j:ℝ)*Real.log 32+Real.log (1+Z) := by
    rw [←Real.log_pow,←Real.log_mul hp.ne' (by positivity : 1+Z≠0)]
    apply Real.log_le_log (by positivity)
    nlinarith
  have hln : 0≤Real.log (1+N) := Real.log_nonneg (by linarith)
  have hs : Real.sqrt (Real.log (1+N))≤Real.log (1+N)+1 := by
    nlinarith [Real.sq_sqrt hln, sq_nonneg (Real.sqrt (Real.log (1+N)) - 1)]
  unfold logEnvelope
  linarith

def dyadicEntropy (N : ℕ→ℝ) : ℝ :=
  ∑' j : ℕ, (1/2:ℝ)^j * Real.sqrt (Real.log (1+N (j+1)))

theorem dyadic_entropy_envelope {N : ℕ→ℝ} (hN : ∀ j,0≤N j) {Z : ℝ} (hZ : 0≤Z)
    (h : ∀ j,N j≤(32:ℝ)^j * Z) :
    Summable (fun j : ℕ => (1/2:ℝ)^j * Real.sqrt (Real.log (1+N (j+1)))) ∧
      dyadicEntropy N ≤ (∑' j : ℕ,(1/2:ℝ)^j * logEnvelope Z (j+1)) := by
  have hg := summable_geometric_of_norm_lt_one (x:=(1/2:ℝ)) (by norm_num)
  have hg1 := summable_momentConstant 1
  have hk : Summable (fun j : ℕ=>(1/2:ℝ)^j*logEnvelope Z (j+1)) := by
    have he := ((hg1.mul_right (Real.log 32)).add (hg.mul_right (1+Real.log (1+Z))))
    convert he using 1
    funext j
    simp [logEnvelope]
    ring
  have hle (j) : (1/2:ℝ)^j * Real.sqrt (Real.log (1+N (j+1))) ≤
      (1/2:ℝ)^j * logEnvelope Z (j+1) :=
    mul_le_mul_of_nonneg_left (log_cover_le (hN _) hZ _ (h _)) (by positivity)
  have hf := Summable.of_nonneg_of_le (fun j=>by positivity) hle hk
  exact ⟨hf,hf.tsum_le_tsum hle hk⟩

theorem log_cover_budget {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : ℕ → Ω → ℝ≥0∞) (hN : ∀ j,AEMeasurable (N j) μ) (C : ℝ≥0∞)
    (hC : C<⊤) (h : ∀ j, (∫⁻ x,N j x ∂μ) ≤ C * 16^j) :
    (∫⁻ x, ∑' j : ℕ, (1/32:ℝ≥0∞)^j * N j x ∂μ) < ⊤ := by
  have hmeas (j : ℕ) : AEMeasurable (fun x => (1/32:ℝ≥0∞)^j * N j x) μ :=
    aemeasurable_const.mul (hN j)
  rw [lintegral_tsum hmeas]
  have hs (j : ℕ) : (∫⁻ x, (1/32:ℝ≥0∞)^j * N j x ∂μ) ≤ C*(1/2:ℝ≥0∞)^j := by
    rw [lintegral_const_mul'' _ (hN j)]
    calc
      _ ≤ (1/32:ℝ≥0∞)^j*(C*16^j) := mul_le_mul_left' (h j) _
      _ = C*((1/32:ℝ≥0∞)^j*16^j) := by ac_rfl
      _ = _ := by
        rw [←mul_pow]
        have he : (1/32:ℝ≥0∞)*16=1/2 := by
          have h0 := congrArg (fun t : ℝ≥0 => (t : ℝ≥0∞))
            (by norm_num : (1/32:ℝ≥0)*16=1/2)
          simpa [ENNReal.coe_div (by norm_num : (32:ℝ≥0)≠0),
            ENNReal.coe_div (by norm_num : (2:ℝ≥0)≠0)] using h0
        rw [he]
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hs) ?_
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]
  norm_num
  exact ENNReal.mul_lt_top hC (by norm_num)

#print axioms dyadic_entropy_envelope
#print axioms log_cover_budget
end GWCover
