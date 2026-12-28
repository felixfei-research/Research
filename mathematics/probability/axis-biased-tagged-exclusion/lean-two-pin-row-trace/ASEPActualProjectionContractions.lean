import ASEPActualLowConveyorRowEnergy
open Finset BigOperators ENNReal MeasureTheory Set
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem actualOrbitProjectionContraction (δ:ℝ) (u:OrbitSeq):
    (∑' k:ℤ,‖actualOrbitMomentumProjection δ u k‖^2)≤∑' k:ℤ,‖u k‖^2:=by
  rw [←actualSpectrumParseval (actualOrbitMomentumProjection δ u),←actualSpectrumParseval u]
  unfold actualOrbitMomentumProjection
  rw [momentumSpectrum_inverse]
  apply integral_mono_ae
  · have hi:Integrable (fun t=>‖bandSpectrum δ (momentumSpectrum u) t‖^(2:ℝ≥0∞).toReal) AddCircle.haarAddCircle:=
      (Lp.memLp (bandSpectrum δ (momentumSpectrum u))).integrable_norm_rpow (by norm_num) (by norm_num)
    simpa using hi
  · have hi:Integrable (fun t=>‖momentumSpectrum u t‖^(2:ℝ≥0∞).toReal) AddCircle.haarAddCircle:=
      (Lp.memLp (momentumSpectrum u)).integrable_norm_rpow (by norm_num) (by norm_num)
    simpa using hi
  · filter_upwards [bandSpectrum_ae δ (momentumSpectrum u)] with t ht
    rw [ht]
    by_cases hm:t∈momentumBand δ
    · rw [Set.indicator_of_mem hm]
    · rw [Set.indicator_of_notMem hm,norm_zero,zero_pow (by decide : 2≠0)]
      exact sq_nonneg _

theorem actualProjectedConveyorCrossLow (n:ℕ) (hn:0<n) (δ:ℝ) (hd0:0≤δ) (hd:δ<Real.pi)
    (f g:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2) (S:Finset (Finset Site)) (hc:∀ B∈S,B.card=n):
    ENNReal.ofReal (‖crossForm (actualCloudMomentumProjection n hn δ f hf) g S‖^2)≤
      ENNReal.ofReal (2*(δ/Real.pi))*(n:ℝ≥0∞)^2*complexExchangeEnergy n g*complexExchangeEnergy n f:=by
  have h:=actualTranslationConveyorCross n (actualCloudMomentumProjection n hn δ f hf) g S hc
  apply h.trans
  calc
    _ ≤ (n:ℝ≥0∞)^2*complexExchangeEnergy n g*(ENNReal.ofReal (2*(δ/Real.pi))*complexExchangeEnergy n f):=
      mul_le_mul_left' (actualProjectedConveyorRowEnergy n hn δ hd0 hd f hf) _
    _ = _ := by ring

#print axioms actualOrbitProjectionContraction
#print axioms actualProjectedConveyorCrossLow
end
end ASEPTwoPin
