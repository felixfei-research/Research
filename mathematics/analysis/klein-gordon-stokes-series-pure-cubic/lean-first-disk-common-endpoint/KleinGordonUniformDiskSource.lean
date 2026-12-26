import KleinGordonComplexDiskForcing

open scoped ENNReal NNReal
open Set Filter MeasureTheory intervalIntegral
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1500000

theorem actual_disk_field_compact_bound (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) (r : ℝ)
    (hr : r<firstOddResonance) :
    ∃ B : ℝ,0≤B ∧ ∀ z : ℂ,‖z‖≤r→‖diskExtendedBorel c C q hc3 hC hq hc z‖≤B := by
  let U := diskExtendedBorel c C q hc3 hC hq hc
  have hU : ContinuousOn U (Metric.closedBall 0 r) := by
    intro z hz
    exact (actual_diskExtendedBorel_analyticAt_inside c C q hc3 hC hq hc z
      ((by simpa [Metric.mem_closedBall,dist_zero_right] using hz : ‖z‖≤r).trans_lt hr)).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:ℂ) r).exists_bound_of_continuousOn hU
  exact ⟨max B 0,le_max_right _ _,fun z hz=>(hB z (by simpa [Metric.mem_closedBall,dist_zero_right] using hz)).trans (le_max_left _ _)⟩

theorem complex_disk_cutoff_uniform_bound (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (a B : ℝ) (ha : 0≤a) (hB : 0≤B)
    (hUb : ∀ z : ℂ,‖z‖≤firstOddResonance*a→‖diskExtendedBorel c C q hc3 hC hq hc z‖≤B)
    (p : ℂ) (hp : ‖p‖≤firstOddResonance) (s : ℝ) :
    ‖rayHistory (complexDiskRayField c C q hc3 hC hq hc p) a s‖≤firstOddResonance*B := by
  let f := complexDiskRayField c C q hc3 hC hq hc p
  have hμ0 : 0≤firstOddResonance := (norm_nonneg p).trans hp
  by_cases hs : s≤a
  · rw [←rayHistory_agree f a s hs]
    by_cases h0 : 0≤s
    · dsimp only [f,complexDiskRayField];rw [if_pos h0,norm_smul]
      have hz : ‖(s:ℂ)*p‖≤firstOddResonance*a := by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h0]
        exact (mul_le_mul hs hp (norm_nonneg _) ha).trans_eq (mul_comm _ _)
      exact mul_le_mul hp (hUb _ hz) (norm_nonneg _) (norm_nonneg p |>.trans hp)
    · dsimp only [f,complexDiskRayField];rw [if_neg h0,norm_zero]
      positivity
  · rw [rayHistory,indicator_of_notMem (show s∉Iic a from hs),norm_zero]
    positivity

/-- One uniform bound for the full actual nonlinear ray source, for every
direction in the whole annulus of the first resonance disk. No dependence
on the angle to the real axis or on distance to the resonant circle. -/
theorem actual_disk_ray_source_uniform_bound (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) :
    ∃ a : ℝ, 1/2≤a ∧ a<1 ∧ ∃ M : ℝ,0≤M ∧
      ∀ p : ℂ,2≤‖p‖ → ‖p‖<firstOddResonance → ∀ t∈Icc a 1,
      ‖rayNonlinear (shiftedOddCoefficient c) (complexDiskRayField c C q hc3 hC hq hc p) t‖≤M := by
  let μ := firstOddResonance
  have hμ := firstOddResonance_range
  let d := shiftedOddCoefficient c
  obtain ⟨L,hL,hcoef⟩ := shiftedOddCoefficient_growth c C q hq hc
  obtain ⟨B0,hB0,hUb0⟩ := actual_disk_field_compact_bound c C q hc3 hC hq hc (μ*(1/2)) (by linarith [hμ.1])
  let Q := max L (μ*B0)
  have hQ : 1≤Q := hL.trans (le_max_left _ _)
  have hLQ : L≤Q := le_max_left _ _
  have hBQ : μ*B0≤Q := le_max_right _ _
  have hdQ : ∀ n,‖d n‖≤Q^(n+1) := fun n=>(hcoef n).trans (pow_le_pow_left₀ (by linarith) hLQ _)
  let K := ∑' n,rayEnvelope Q n
  have hK : 0≤K := tsum_nonneg (rayEnvelope_nonnegative Q hQ)
  let δ := min (1/4:ℝ) (1/(12*(K+1)))
  have hδ : 0<δ := by dsimp [δ];positivity
  have hδ1 : δ≤1/4 := min_le_left _ _
  have hδK : δ≤1/(12*(K+1)) := min_le_right _ _
  let a := 1-δ
  have ha : 1/2≤a := by dsimp [a];linarith
  have ha1 : a<1 := by dsimp [a];linarith
  have ha0 : 0≤a := by linarith
  have ha2 : 1≤2*a := by linarith
  obtain ⟨B1,hB1,hUb1⟩ := actual_disk_field_compact_bound c C q hc3 hC hq hc (μ*a)
    (by nlinarith [mul_pos (show 0<μ by linarith [hμ.1]) (sub_pos.mpr ha1)])
  let Q1 := max L (μ*B1)
  have hQ1 : 1≤Q1 := hL.trans (le_max_left _ _)
  have hLQ1 : L≤Q1 := le_max_left _ _
  have hBQ1 : μ*B1≤Q1 := le_max_right _ _
  have hdQ1 : ∀ n,‖d n‖≤Q1^(n+1) := fun n=>(hcoef n).trans (pow_le_pow_left₀ (by linarith) hLQ1 _)
  let H := ∑' n,rayEnvelope Q1 n
  have hH : 0≤H := tsum_nonneg (rayEnvelope_nonnegative Q1 hQ1)
  have hsmall : 3*K*δ≤1/2 := by
    have h := (le_div_iff₀ (by positivity : 0<12*(K+1))).1 hδK
    nlinarith [mul_nonneg hK hδ.le]
  refine ⟨a,ha,ha1,2*H,by positivity,?_⟩
  intro p hp hpμ T hT
  have hp0 : p≠0 := norm_pos_iff.mp (by linarith)
  let f := complexDiskRayField c C q hc3 hC hq hc p
  let G := rayNonlinear d f
  have hfc := complexDiskRayField_causal c C q hc3 hC hq hc p
  let g0 := rayHistory f (1/2)
  let g := rayHistory f a
  have hg0 : BoundedIntegrable g0 := complexDiskRayHistory_bounded c C q hc3 hC hq hc p (1/2) (by norm_num)
    (by nlinarith [norm_nonneg p,hμ.1])
  have hg0c : Causal g0 := rayHistory_causal f hfc (1/2)
  have hg : BoundedIntegrable g := complexDiskRayHistory_bounded c C q hc3 hC hq hc p a ha0
    ((mul_le_mul_of_nonneg_left ha1.le (norm_nonneg p)).trans_lt (by simpa using hpμ))
  have hgc : Causal g := rayHistory_causal f hfc a
  have hgg0 : AgreeThrough g g0 (1/2) := fun s hs=>(rayHistory_agree f a s (hs.trans ha)).symm.trans (rayHistory_agree f (1/2) s hs)
  have hg0Q : ∀ s,‖g0 s‖≤Q := fun s=>(complex_disk_cutoff_uniform_bound c C q hc3 hC hq hc (1/2) B0 (by norm_num) hB0 hUb0 p hpμ.le s).trans hBQ
  have hgQ : ∀ s,‖g s‖≤Q1 := fun s=>(complex_disk_cutoff_uniform_bound c C q hc3 hC hq hc a B1 ha0 hB1 hUb1 p hpμ.le s).trans hBQ1
  have hk : ∀ w∈Icc 0 δ,‖rayDerivativeKernel d g w‖≤w*K := by
    intro w hw
    have hw1 : w≤1/2 := by linarith [hw.2]
    rw [rayKernel_agreeThrough d g g0 (1/2) hgc hg0c hgg0 w hw1]
    exact actual_ray_kernel_linear_bound g0 hg0 hg0c d Q hQ (fun s _=>hg0Q s) hdQ w ⟨hw.1,by linarith⟩
  have hF : ∀ s∈Icc 0 1,‖rayNonlinear d g s‖≤H := by
    intro s hs
    have hbnd := rayNonlinear_term_bound g hg hgc d Q1 hQ1 (fun s _=>hgQ s) hdQ1 s ⟨hs.1,hs.2.trans hQ1⟩
    have hsumm := (rayEnvelope_summable Q1).of_nonneg_of_le (fun _=>norm_nonneg _) hbnd
    exact (norm_tsum_le_tsum_norm hsumm).trans (hsumm.tsum_le_tsum hbnd (rayEnvelope_summable Q1))
  have hGc : ContinuousOn G (Icc a T) :=
    (actual_complex_source_continuousOn c C q hc3 hC hq hc p T (by linarith [hT.1])
      ((mul_le_mul_of_nonneg_left hT.2 (norm_nonneg p)).trans_lt (by simpa using hpμ))).mono (fun s hs=>⟨by linarith [hs.1],hs.2⟩)
  obtain ⟨u,hu,hmax⟩ := isCompact_Icc.exists_isMaxOn (s:=Icc a T) ⟨a,le_rfl,hT.1⟩ hGc.norm
  let P := ‖G u‖
  have hP : 0≤P := norm_nonneg _
  have hbP : ∀ s∈Icc a T,‖G s‖≤P := fun s hs=>hmax hs
  have hu1 : u≤1 := hu.2.trans hT.2
  have hpu : ‖p‖*u<μ := (mul_le_mul_of_nonneg_left hu1 (norm_nonneg p)).trans_lt (by simpa using hpμ)
  have hsplit := actual_complex_source_split c C q hc3 hC hq hc p a u ha0 hu.1 hpu (hu1.trans ha2)
  change G u=rayNonlinear d g u+∫ s in a..u,wienerConvolution (f s) (rayDerivativeKernel d g (u-s)) at hsplit
  have hiBound : ‖∫ s in a..u,wienerConvolution (f s) (rayDerivativeKernel d g (u-s))‖≤3*K*P*(u-a) := by
    rw [←abs_of_nonneg (sub_nonneg.mpr hu.1)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s hs
    rw [uIoc_of_le hu.1] at hs
    have hsT : s∈Icc a T := ⟨hs.1.le,hs.2.trans hu.2⟩
    have hs1 : s≤1 := hsT.2.trans hT.2
    have hsμ : ‖p‖*s<μ := (mul_le_mul_of_nonneg_left hs1 (norm_nonneg p)).trans_lt (by simpa using hpμ)
    have hμs : 0<μ-‖p‖*s := sub_pos.mpr hsμ
    have hw : u-s∈Icc 0 δ := ⟨by linarith [hs.2],by dsimp [a] at hsT;linarith [hsT.1,hu1]⟩
    have hps : 1≤‖p‖*s := by
      calc
        1 = (2:ℝ)*(1/2) := by norm_num
        _ ≤ ‖p‖*s := mul_le_mul hp (ha.trans hsT.1) (by norm_num) (norm_nonneg p)
    have hf := actual_complex_disk_resonance_inverse_bound c C q hc3 hC hq hc p hp0 s (by linarith [hsT.1,ha]) hps hsμ
    change ‖f s‖≤3/(μ-‖p‖*s)*‖G s‖ at hf
    have hfb : ‖f s‖≤3/(μ-‖p‖*s)*P := hf.trans (mul_le_mul_of_nonneg_left (hbP s hsT) (by positivity))
    calc
      _ ≤ ‖f s‖*‖rayDerivativeKernel d g (u-s)‖ := wienerConvolution_norm_le _ _
      _ ≤ (3/(μ-‖p‖*s)*P)*((u-s)*K) := mul_le_mul hfb (hk _ hw) (norm_nonneg _) (by positivity)
      _ = (3*K*P)*((u-s)/(μ-‖p‖*s)) := by ring
      _ ≤ 3*K*P := by
        have hr : (u-s)/(μ-‖p‖*s)≤1 := by
          apply (div_le_one hμs).2
          nlinarith [mul_nonneg (show 0≤‖p‖-1 by linarith) (show 0≤1-s by linarith)]
        simpa using mul_le_mul_of_nonneg_left hr (show 0≤3*K*P by positivity)
  have hPbound : P≤H+3*K*P*(u-a) := by
    change ‖G u‖≤_
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add (hF u ⟨by linarith [hu.1],hu1⟩) hiBound)
  have huδ : u-a≤δ := by dsimp [a];linarith
  have hprod : 3*K*P*(u-a)≤P/2 := by
    have h := mul_le_mul_of_nonneg_left huδ (show 0≤3*K*P by positivity)
    have h' := mul_le_mul_of_nonneg_right hsmall hP
    nlinarith
  have hP2 : P≤2*H := by linarith
  exact (hbP T ⟨hT.1,le_rfl⟩).trans hP2

/-- The actual analytic nonlinear source is uniformly bounded over the
entire first-resonance disk annulus, not just along the real approach. -/
theorem actual_complex_first_disk_source_bounded (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) :
    ∃ M : ℝ,0≤M ∧ ∀ p : ℂ,2≤‖p‖→‖p‖<firstOddResonance→
    ‖nonlinearAnalyticSource c (diskExtendedBorel c C q hc3 hC hq hc) p‖≤M := by
  obtain ⟨a,ha,ha1,M,hM,hB⟩ := actual_disk_ray_source_uniform_bound c C q hc3 hC hq hc
  refine ⟨M,hM,?_⟩
  intro p hp hμ
  have h := hB p hp hμ 1 ⟨ha1.le,le_rfl⟩
  obtain ⟨_,he,_⟩ := complex_disk_ray_mode_eq c C q hc3 hC hq hc p (norm_pos_iff.mp (by linarith)) 1 zero_lt_one (by simpa using hμ)
  rw [he,Complex.ofReal_one,one_mul,norm_smul] at h
  nlinarith [norm_nonneg (nonlinearAnalyticSource c (diskExtendedBorel c C q hc3 hC hq hc) p)]

end KGActual
#print axioms KGActual.actual_disk_ray_source_uniform_bound
#print axioms KGActual.actual_complex_first_disk_source_bounded
