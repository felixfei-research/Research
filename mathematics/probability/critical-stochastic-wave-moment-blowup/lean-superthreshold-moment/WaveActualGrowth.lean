import WaveSpectralGrowth
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
open BCCCloud MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CriticalWave

theorem eventually_sinh_minus_linear {d k : ℝ} (hd : 0<d) (hk : 0<k) :
    ∀ᶠ T : ℝ in atTop, (d/4)*Real.exp (T*k) ≤ d*Real.sinh (T*k)-T := by
  have h0 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 k hk
  have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (2*k) (by linarith)
  have ha : Tendsto (fun T : ℝ => T*Real.exp (-k*T)) atTop (𝓝 0) := by simpa using h0
  have hb : Tendsto (fun T : ℝ => Real.exp (-(2*k)*T)) atTop (𝓝 0) := by simpa using h1
  have ht : Tendsto (fun T : ℝ => (d/2)*Real.exp (-(2*k)*T) + T*Real.exp (-k*T)) atTop (𝓝 0) := by
    simpa using (hb.const_mul (d/2)).add ha
  filter_upwards [ht.eventually_lt_const (by linarith : (0:ℝ)<d/4)] with T hT
  have h := mul_le_mul_of_nonneg_right hT.le (Real.exp_pos (T*k)).le
  simp only [add_mul,mul_assoc,← Real.exp_add,show -(2*k)*T+T*k=-(T*k) by ring,
    show -k*T+T*k=0 by ring,Real.exp_zero,mul_one] at h
  rw [Real.sinh_eq]
  linarith only [h]

theorem actual_positive_wave_growth {V g : R3→ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {lam M C : ℝ} (hlam : 0<lam) (hM : lam≤M) (hC : 0<C)
    (hV : Continuous V) (hg : Continuous g)
    (hVb : ∀ x,0≤V x ∧ V x≤M) (hGb : ∀ x,0≤g x ∧ g x≤C)
    (hGint : Integrable g volume) (hGpos : 0<∫ x,g x)
    (hSupp : ∀ᵐ s ∂ν,s≤M) (hMeanInt : Integrable id ν)
    (hMean : lam< ∫ s,s ∂ν)
    (hVelInt : ∀ T≥0,Integrable (fun x => g x*(∑' n,velocityIter V g n (T,x))) volume)
    (hSpectral : ∀ T≥0, Integrable (waveMultiplier T) ν ∧
      (∫ x,g x*(∑' n,velocityIter V g n (T,x))) = ∫ s,waveMultiplier T s ∂ν) :
    ∃ c>0, ∀ᶠ T : ℝ in atTop, ∃ y : R3, c/T*Real.exp (T*Real.sqrt lam)≤displacement V (T,y) := by
  have hσ := positive_spectral_mass ν hM hSupp hMeanInt hMean
  let d := (ν (Icc lam M)).toReal/Real.sqrt M
  have hd : 0<d := div_pos (ENNReal.toReal_pos hσ.ne' (measure_ne_top _ _)) (Real.sqrt_pos.2 (hlam.trans_le hM))
  let G := ∫ x,g x
  let c := d/(8*C*G)
  have hc : 0<c := div_pos hd (mul_pos (by positivity) hGpos)
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_sinh_minus_linear hd (Real.sqrt_pos.2 hlam),eventually_gt_atTop (0:ℝ)] with T hLower hT
  by_contra! hNo
  have hVel (x : R3) : (∑' n,velocityIter V g n (T,x)) ≤ (T*C)*displacement V (T,x) := by
    exact (actual_velocity_displacement_series V g hV hg M C (hlam.le.trans hM) hC.le hVb hGb T T x ⟨hT.le,le_rfl⟩).2
  have hUpper : (∫ x,g x*(∑' n,velocityIter V g n (T,x))) ≤
      (T*C*(c/T*Real.exp (T*Real.sqrt lam)))*G := by
    have hmi := (hGint.const_mul (T*C*(c/T*Real.exp (T*Real.sqrt lam))))
    rw [← integral_const_mul]
    refine integral_mono (hVelInt _ hT.le) hmi ?_
    intro x
    dsimp only
    rw [mul_comm _ (g x)]
    exact mul_le_mul_of_nonneg_left ((hVel _).trans <| mul_le_mul_of_nonneg_left (hNo _).le (by positivity)) (hGb _).1
  have h := (hLower.trans (spectral_integral_lower ν hlam (hlam.trans_le hM) hT.le (hSpectral _ hT.le).1))
  rw [← (hSpectral _ hT.le).2] at h
  have h' := h.trans hUpper
  have he : T*C*(c/T*Real.exp (T*Real.sqrt lam))*G=d/8*Real.exp (T*Real.sqrt lam) := by
    have hG0 : G≠0 := ne_of_gt hGpos
    dsimp [c]
    field_simp [hT.ne',hC.ne',hG0]
  rw [he] at h'
  nlinarith only [h',mul_pos hd (Real.exp_pos (T*Real.sqrt lam))]

end CriticalWave
