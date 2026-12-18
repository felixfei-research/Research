import GWActualFringeMean

open scoped BigOperators ENNReal NNReal
open MeasureTheory Filter Set
noncomputable section
namespace GWCover

theorem add_pow_bound {u v : ℝ} (hu : 0≤u) (hv : 0≤v) (q : ℕ) :
    (u+v)^q≤2^q*(u^q+v^q) := by
  rcases le_total u v with h|h
  · calc
      _ ≤ (2*v)^q := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (by have := pow_nonneg hu q; linarith) (by positivity)
  · calc
      _ ≤ (2*u)^q := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (by have := pow_nonneg hv q; linarith) (by positivity)

def annealedConstant (b d : ℝ) (q : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((d*b^2)^q * 2^(2*q) * 2^(2*q)) *
    (1 + ENNReal.ofReal ((2*q).factorial * Real.exp ((Real.log 32+1+logSlope)/2)))

theorem annealedConstant_lt_top (b d : ℝ) (q : ℕ) : annealedConstant b d q < ⊤ :=
  ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨by norm_num,ENNReal.ofReal_lt_top⟩)

theorem annealed_quenched_mean_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (N : Ω→ℝ→ℝ) (D Z A T : Ω→ℝ)
    (hN0 : ∀ x u,0≤N x u) (hN : ∀ x,Antitone (N x))
    (hD : ∀ x,1≤D x) (hZ : ∀ x,0≤Z x) (hZm : AEMeasurable Z μ) (hDm : AEMeasurable D μ)
    (hA : ∀ x,0≤A x) (hT : ∀ x,0≤T x)
    (hScale : ∀ x (j:ℕ),N x ((1/4:ℝ)^j)≤32^j*Z x)
    (hInt1 : ∀ x,IntervalIntegrable (entropyIntegrand (N x)) volume 0 1)
    (hInt2 : ∀ x,IntervalIntegrable (entropyIntegrand (N x)) volume 1 (Real.sqrt (D x)))
    (b d : ℝ) (hb : 0≤b) (hd : 0≤d)
    (hDudley : ∀ x, A x ≤ b * (∫ u in (0:ℝ)..Real.sqrt (D x), entropyIntegrand (N x) u))
    (hDLP : ∀ x, T x ≤ d*A x^2) (q : ℕ) (C H : ℝ≥0∞)
    (hC : (∫⁻ x, ENNReal.ofReal (Z x) ∂μ)≤C)
    (hH : (∫⁻ x, ENNReal.ofReal (D x^(2*q)) ∂μ)≤H) :
    (∫⁻ x, ENNReal.ofReal (T x^q) ∂μ) ≤ annealedConstant b d q*(H+1+C) := by
  let c : ℝ := (Real.log 32 + 1 + logSlope)/2
  have hc : 0≤c := by
    have hp := Real.log_nonneg (show 1≤(32:ℝ) by norm_num)
    have hs := logSlope_nonneg
    dsimp [c]
    linarith
  let K : ℝ := (d*b^2)^q * 2^(2*q) * 2^(2*q)
  have hK : 0≤K := by positivity
  have hPoint (x : Ω) : T x^q ≤ K*(D x^(2*q)+(c+Real.log (1+Z x))^(2*q)) := by
    have hlog : 0≤Real.log (1+Z x) := Real.log_nonneg (by have := hZ x; linarith)
    let L := c+Real.log (1+Z x)
    have hL : 0≤L := add_nonneg hc hlog
    have hD0 : 0≤D x := zero_le_one.trans (hD x)
    have hI := entropy_integral_normalized (N x) (hN0 x) (hN x) (Z x) (hZ x)
      (hScale x) (D x) (hD x) (hInt1 x) (hInt2 x)
    have hU : A x≤b*(D x+2*L) := (hDudley x).trans (mul_le_mul_of_nonneg_left
      (show (∫ u in (0:ℝ)..Real.sqrt (D x), entropyIntegrand (N x) u)≤D x+2*L by
        dsimp [L,c]; linarith) hb)
    have hTT : T x ≤ (d*b^2) * (D x+2*L)^2 := by
      refine (hDLP x).trans ?_
      have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hA x) hU 2) hd
      simpa only [mul_pow,mul_assoc] using h2
    have hTq := pow_le_pow_left₀ (hT x) hTT q
    rw [mul_pow,←pow_mul] at hTq
    refine hTq.trans ?_
    have he : (D x+2*L)^(2*q) ≤ (2:ℝ)^(2*q)*(2^(2*q)*(D x^(2*q)+L^(2*q))) := by
      have he' := add_pow_bound hD0 (show 0≤2*L by positivity) (2*q)
      rw [mul_pow] at he'
      refine he'.trans ?_
      have hp : 1≤(2:ℝ)^(2*q) := one_le_pow₀ (by norm_num)
      have hp' := mul_le_mul_of_nonneg_right hp (pow_nonneg hD0 (2*q))
      have hv := mul_le_mul_of_nonneg_left (add_le_add_right hp' (2^(2*q)*L^(2*q))) (by positivity : 0≤(2:ℝ)^(2*q))
      simpa only [one_mul,mul_add] using hv
    have hs := mul_le_mul_of_nonneg_left he (show 0≤(d*b^2)^q by positivity)
    simpa only [K,mul_assoc] using hs
  let J := ENNReal.ofReal ((2*q).factorial*Real.exp c)
  change _ ≤ ENNReal.ofReal K * (1+J) * (H+1+C)
  have hlog := lintegral_log_envelope μ Z hZ hZm C hC c hc (2*q)
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (K*(D x^(2*q)+(c+Real.log (1+Z x))^(2*q))) ∂μ :=
      lintegral_mono fun x=> ENNReal.ofReal_le_ofReal (hPoint x)
    _ = ENNReal.ofReal K * ((∫⁻ x, ENNReal.ofReal (D x^(2*q)) ∂μ) +
        ∫⁻ x, ENNReal.ofReal ((c+Real.log (1+Z x))^(2*q)) ∂μ) := by
      have he : (∫⁻ x, ENNReal.ofReal (K*(D x^(2*q)+(c+Real.log (1+Z x))^(2*q))) ∂μ) =
          ∫⁻ x, ENNReal.ofReal K *
            (ENNReal.ofReal (D x^(2*q))+ENNReal.ofReal ((c+Real.log (1+Z x))^(2*q))) ∂μ := by
        apply lintegral_congr
        intro x
        rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_add
          (pow_nonneg ((show (0:ℝ)≤1 by norm_num).trans (hD x)) _)
          (pow_nonneg (add_nonneg hc (Real.log_nonneg (show 1≤1+Z x by have := hZ x; linarith))) _)]
      rw [he]
      have hDm' := (hDm.pow_const (2*q)).ennreal_ofReal
      have hm : AEMeasurable (fun x=>ENNReal.ofReal ((c+Real.log (1+Z x))^(2*q))) μ :=
        ((aemeasurable_const.add (Real.measurable_log.comp_aemeasurable
          (aemeasurable_const.add hZm))).pow_const (2*q)).ennreal_ofReal
      rw [lintegral_const_mul'' _ (hDm'.add hm),lintegral_add_left' hDm']
    _ ≤ ENNReal.ofReal K * (H+J*(1+C)) :=
      mul_le_mul_left' (add_le_add hH hlog) _
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_left'
      rw [show H+1+C=H+(1+C) by ac_rfl,add_mul,one_mul]
      exact add_le_add le_self_add (mul_le_mul_left' le_add_self _)

#print axioms annealed_quenched_mean_bound
end GWCover
