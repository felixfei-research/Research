import BCCWave
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
open BCCCloud MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CriticalWave

noncomputable def waveMultiplier (t s : ℝ) :=
  if 0<s then Real.sinh (t*Real.sqrt s)/Real.sqrt s
  else if s=0 then t else Real.sin (t*Real.sqrt (-s))/Real.sqrt (-s)

theorem multiplier_lower {t s : ℝ} (ht : 0≤t) : -t≤waveMultiplier t s := by
  unfold waveMultiplier
  split_ifs with hs hz
  · exact (neg_nonpos.2 ht).trans (div_nonneg
      (Real.sinh_nonneg_iff.2 (mul_nonneg ht (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _))
  · linarith
  · have hn : 0<Real.sqrt (-s) := Real.sqrt_pos.2 (neg_pos.2 (lt_of_le_of_ne (le_of_not_gt hs) hz))
    apply (le_div_iff₀ hn).2
    have h : |Real.sin (t*Real.sqrt (-s))|≤|t*Real.sqrt (-s)| := Real.abs_sin_le_abs
    rw [abs_of_nonneg (mul_nonneg ht hn.le)] at h
    nlinarith only [(neg_le_abs _).trans h]

theorem positive_spectral_mass (ν : Measure ℝ) [IsProbabilityMeasure ν] {lam M : ℝ} (hlam : lam≤M)
    (hM : ∀ᵐ s ∂ν,s≤M) (hi : Integrable id ν) (hmean : lam<∫ s,s ∂ν) :
    0<ν (Icc lam M) := by
  by_contra! hn
  have hzero : ν (Icc lam M)=0 := nonpos_iff_eq_zero.mp hn
  have h' : ∀ᵐ s ∂ν,s∉Icc lam M := ae_iff.2 (by simpa using hzero)
  have hx : ∀ᵐ s ∂ν, s≤lam := by
    filter_upwards [hM,h'] with s hs hn
    exact le_of_not_ge (fun h => hn ⟨h,hs⟩)
  have hm := integral_mono_ae hi (integrable_const lam) hx
  exact (not_lt_of_ge (by simpa using hm)) hmean

theorem spectral_integral_lower (ν : Measure ℝ) [IsProbabilityMeasure ν] {lam M t : ℝ}
    (hlam : 0<lam) (hM : 0<M) (ht : 0≤t)
    (hi : Integrable (waveMultiplier t) ν) :
    (ν (Icc lam M)).toReal/Real.sqrt M*Real.sinh (t*Real.sqrt lam)-t ≤
      ∫ s,waveMultiplier t s ∂ν := by
  let E := Icc lam M
  let K := Real.sinh (t*Real.sqrt lam)/Real.sqrt M
  have hK : 0≤K := div_nonneg (Real.sinh_nonneg_iff.2 (by positivity)) (Real.sqrt_nonneg _)
  have hL (s : ℝ) (hs : s∈E) : K≤waveMultiplier t s := by
    have hs0 := hlam.trans_le hs.1
    unfold waveMultiplier
    rw [if_pos hs0]
    exact (div_le_div_of_nonneg_right (Real.sinh_le_sinh.2 (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt hs.1) ht)) (Real.sqrt_nonneg M)).trans <|
      div_le_div_of_nonneg_left (Real.sinh_nonneg_iff.2 (by positivity)) (Real.sqrt_pos.2 hs0) (Real.sqrt_le_sqrt hs.2)
  have hEq : ∫ s, E.indicator (fun _=>K) s - t ∂ν = (ν E).toReal*K-t := by
    rw [integral_sub ((integrable_const K).indicator measurableSet_Icc) (integrable_const _),
      integral_indicator measurableSet_Icc, setIntegral_const, integral_const]
    simp [smul_eq_mul,E,mul_comm,measureReal_def]
  rw [show (ν (Icc lam M)).toReal / Real.sqrt M * Real.sinh (t*Real.sqrt lam)-t =
    (ν E).toReal*K-t by dsimp [E,K]; ring, ← hEq]
  refine integral_mono ((integrable_const K).indicator measurableSet_Icc |>.sub (integrable_const _)) hi ?_
  intro s
  dsimp only
  by_cases hs : s∈E
  · rw [indicator_of_mem hs]
    exact (sub_le_self K ht).trans (hL _ hs)
  · rw [indicator_of_notMem hs,zero_sub]
    exact multiplier_lower ht

end CriticalWave
