import KleinGordonCompleteDiskEquation

open scoped ENNReal NNReal
open Set Filter MeasureTheory
open Classical
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1200000

noncomputable def firstOddResonance : ℝ := Real.sqrt 8

theorem firstOddResonance_sq : firstOddResonance^2=8 := Real.sq_sqrt (by norm_num)
theorem firstOddResonance_range : 2<firstOddResonance ∧ firstOddResonance<3 := by
  have hs := firstOddResonance_sq
  have h0 : 0≤firstOddResonance := Real.sqrt_nonneg 8
  constructor <;> nlinarith

noncomputable def actualRealBorelRay (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) (t : ℝ) : Wiener :=
  if 0≤t then diskExtendedBorel c C q hc3 hC hq hc (t:ℂ) else 0

theorem actualRealBorelRay_causal (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) :
    Causal (actualRealBorelRay c C q hc3 hC hq hc) := by
  intro t ht;simp [actualRealBorelRay,not_le.mpr ht]

theorem first_disk_real_good (t : ℝ) (ht : 0<t) (hu : t<firstOddResonance) : diskRayGood 1 (t:ℂ) := by
  refine ⟨by exact_mod_cast ht.ne',?_⟩
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,one_pow,mul_one,←firstOddResonance_sq]
  exact (sq_lt_sq₀ ht.le (ht.le.trans hu.le)).2 hu

theorem actualRealBorelRay_continuous (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) :
    ContinuousOn (actualRealBorelRay c C q hc3 hC hq hc) (Ico 0 firstOddResonance) := by
  let U := diskExtendedBorel c C q hc3 hC hq hc
  have hU : ∀ t∈Ico 0 firstOddResonance, AnalyticAt ℂ U (t:ℂ) := by
    intro t ht
    by_cases hz : t=0
    · subst t
      obtain ⟨_,hr,hg⟩ := actual_wiener_holomorphic_germ c C q hc3 hC hq hc
      simpa only [Complex.ofReal_zero] using (hg.analyticOnNhd 0 (by rw [EMetric.mem_ball,edist_self];exact hr)).congr (diskExtendedBorel_germ_overlap c C q hc3 hC hq hc).symm
    · exact diskExtendedBorel_analyticAt_nonzero_disk c C q hc3 hC hq hc _ (first_disk_real_good t (lt_of_le_of_ne ht.1 (Ne.symm hz)) ht.2)
  have hcU : ContinuousOn (fun t : ℝ=>U (t:ℂ)) (Ico 0 firstOddResonance) := by
    intro t ht
    exact ((hU t ht).continuousAt.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
  exact hcU.congr (fun t ht=>by simp [actualRealBorelRay,ht.1,U])

theorem actualRealBorelRay_mode_eq (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) (t : ℝ)
    (ht : 0<t) (hu : t<firstOddResonance) :
    let f := actualRealBorelRay c C q hc3 hC hq hc
    (WienerParity (f t) 1) ∧
    ∀ n : ℤ,((t:ℂ)^2-((n:ℂ)^2-1))*f t n=rayNonlinear (shiftedOddCoefficient c) f t n := by
  let f := actualRealBorelRay c C q hc3 hC hq hc
  let U := diskExtendedBorel c C q hc3 hC hq hc
  have hp := first_disk_real_good t ht hu
  obtain ⟨b,hb,g,hg,hmatch⟩ := actual_disk_aligned_history c C q hc3 hC hq hc (t:ℂ) hp
  have hft : g 1=(t:ℂ) • f t := by
    simpa [f,actualRealBorelRay,ht.le] using hmatch 1 ⟨zero_le_one,le_rfl⟩
  have hfo : WienerParity (f t) 1 := by
    intro n hn
    have h := hg.odd 1 n hn
    rw [hft,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,mul_eq_zero] at h
    exact h.resolve_left hp.1
  have hcausal := actualRealBorelRay_causal c C q hc3 hC hq hc
  have hm : ∀ s∈Icc 0 t, f s=(1:ℂ) • U ((s:ℂ)*1) := by
    intro s hs;simp [f,U,actualRealBorelRay,hs.1]
  have hE := actual_disk_integral_equation c C q hc3 hC hq hc (t:ℂ) hp
  have hs := hE.2.1
  have hSource := actual_ray_source_matches_complex c U 1 f t hcausal hm t ⟨ht.le,le_rfl⟩
    (by simpa only [mul_one] using hs)
  have hSource' : rayNonlinear (shiftedOddCoefficient c) f t=nonlinearAnalyticSource c U (t:ℂ) := by
    simpa only [mul_one,one_smul] using hSource
  refine ⟨hfo,?_⟩
  intro n
  rw [hSource']
  simpa [f,U,actualRealBorelRay,ht.le] using hE.2.2 n

end KGActual
#print axioms KGActual.actualRealBorelRay_continuous
#print axioms KGActual.actualRealBorelRay_mode_eq
