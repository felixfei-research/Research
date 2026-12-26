import KleinGordonRealLeftEndpoint

open scoped ENNReal NNReal
open Set Filter MeasureTheory intervalIntegral
open Classical
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1500000

noncomputable def complexDiskRayField (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (p : ℂ) (t : ℝ) : Wiener :=
  if 0≤t then p • diskExtendedBorel c C q hc3 hC hq hc ((t:ℂ)*p) else 0

theorem complexDiskRayField_causal (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) (p : ℂ) :
    Causal (complexDiskRayField c C q hc3 hC hq hc p) := by
  intro t ht;simp [complexDiskRayField,not_le.mpr ht]

theorem actual_diskExtendedBorel_analyticAt_inside (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) (p : ℂ) (hp : ‖p‖<firstOddResonance) :
    AnalyticAt ℂ (diskExtendedBorel c C q hc3 hC hq hc) p := by
  by_cases hzero : p=0
  · subst p
    obtain ⟨_,hr,hg⟩ := actual_wiener_holomorphic_germ c C q hc3 hC hq hc
    exact (hg.analyticOnNhd 0 (by rw [EMetric.mem_ball,edist_self];exact hr)).congr (diskExtendedBorel_germ_overlap c C q hc3 hC hq hc).symm
  · apply diskExtendedBorel_analyticAt_nonzero_disk c C q hc3 hC hq hc p
    refine ⟨hzero,?_⟩
    simpa only [one_pow,mul_one,firstOddResonance_sq] using (sq_lt_sq₀ (norm_nonneg p) (norm_nonneg p |>.trans hp.le)).2 hp

theorem complexDiskRayField_continuous (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) (p : ℂ) (b : ℝ)
    (hb : 0≤b) (hp : ‖p‖*b<firstOddResonance) :
    ContinuousOn (complexDiskRayField c C q hc3 hC hq hc p) (Icc 0 b) := by
  let U := diskExtendedBorel c C q hc3 hC hq hc
  have hU : ContinuousOn (fun t : ℝ=>U ((t:ℂ)*p)) (Icc 0 b) := by
    intro t ht
    have hpt : ‖(t:ℂ)*p‖<firstOddResonance := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg p)).trans_lt (by simpa only [mul_comm] using hp)
    have hh := actual_diskExtendedBorel_analyticAt_inside c C q hc3 hC hq hc _ hpt
    have hmap : ContinuousAt (fun t : ℝ=>(t:ℂ)*p) t := by fun_prop
    have hUc : ContinuousAt U ((t:ℂ)*p) := hh.continuousAt
    exact (ContinuousAt.comp (f:=fun t : ℝ => (t:ℂ)*p) (g:=U) (x:=t) hUc hmap).continuousWithinAt
  exact ((continuousOn_const (c:=p)).smul hU).congr (fun t ht=>by simp [complexDiskRayField,ht.1,U])

theorem complexDiskRayHistory_bounded (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) (p : ℂ) (b : ℝ)
    (hb : 0≤b) (hp : ‖p‖*b<firstOddResonance) :
    BoundedIntegrable (rayHistory (complexDiskRayField c C q hc3 hC hq hc p) b) :=
  causal_history_bounded_on_segment _ (complexDiskRayField_causal c C q hc3 hC hq hc p) _ hb
    (complexDiskRayField_continuous c C q hc3 hC hq hc p b hb hp)

/-- The scaled complex disk ray obeys the full actual mode equation at each
positive parameter in the disk, with no assumption about a limiting ray. -/
theorem complex_disk_ray_mode_eq (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) (p : ℂ) (hp0 : p≠0)
    (t : ℝ) (ht : 0<t) (hp : ‖p‖*t<firstOddResonance) :
    let f := complexDiskRayField c C q hc3 hC hq hc p
    let U := diskExtendedBorel c C q hc3 hC hq hc
    WienerParity (f t) 1 ∧
      rayNonlinear (shiftedOddCoefficient c) f t=p • nonlinearAnalyticSource c U ((t:ℂ)*p) ∧
      ∀ n : ℤ,(((t:ℂ)*p)^2-((n:ℂ)^2-1))*f t n=rayNonlinear (shiftedOddCoefficient c) f t n := by
  let f := complexDiskRayField c C q hc3 hC hq hc p
  let U := diskExtendedBorel c C q hc3 hC hq hc
  let z := (t:ℂ)*p
  have hz0 : z≠0 := mul_ne_zero (by exact_mod_cast ht.ne') hp0
  have hz : ‖z‖<firstOddResonance := by
    simpa [z,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,mul_comm] using hp
  have hzD : diskRayGood 1 z := by
    refine ⟨hz0,?_⟩
    simpa only [one_pow,mul_one,firstOddResonance_sq] using (sq_lt_sq₀ (norm_nonneg z) (norm_nonneg z |>.trans hz.le)).2 hz
  obtain ⟨b,hb,g,hg,hmatch⟩ := actual_disk_aligned_history c C q hc3 hC hq hc z hzD
  have hgz : g 1=z • U z := by simpa only [Complex.ofReal_one,one_mul] using hmatch 1 ⟨zero_le_one,le_rfl⟩
  have hfo : WienerParity (f t) 1 := by
    intro n hn
    have h := hg.odd 1 n hn
    rw [hgz,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,mul_eq_zero] at h
    have h0 := h.resolve_left hz0
    simp [f,complexDiskRayField,ht.le,z,U] at h0 ⊢
    exact Or.inr h0
  have hm : ∀ s∈Icc 0 t, f s=p • U ((s:ℂ)*p) := fun s hs=>by simp [f,U,complexDiskRayField,hs.1]
  have he := actual_disk_integral_equation c C q hc3 hC hq hc z hzD
  have hS := actual_ray_source_matches_complex c U p f t (complexDiskRayField_causal c C q hc3 hC hq hc p) hm t ⟨ht.le,le_rfl⟩ he.2.1
  refine ⟨hfo,hS,?_⟩
  intro n
  change (z^2-((n:ℂ)^2-1))*f t n=rayNonlinear (shiftedOddCoefficient c) f t n
  rw [hS,hm t ⟨ht.le,le_rfl⟩,lp.coeFn_smul,lp.coeFn_smul,Pi.smul_apply,Pi.smul_apply]
  change (z^2-((n:ℂ)^2-1))*(p*U z n)=p*nonlinearAnalyticSource c U z n
  rw [←mul_assoc,mul_comm _ p,mul_assoc,he.2.2 n]

end KGActual
#print axioms KGActual.complex_disk_ray_mode_eq
