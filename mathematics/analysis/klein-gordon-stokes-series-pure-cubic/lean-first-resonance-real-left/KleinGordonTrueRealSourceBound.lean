import KleinGordonRealResonanceInverse

open scoped ENNReal NNReal
open Set Filter MeasureTheory intervalIntegral
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1800000

/-- The actual full nonlinear source is bounded right up to the first
positive resonance on the real left side. The singular inverse is absorbed
by the linear vanishing of the genuine short-lag kernel. The constants
come from an interior cutoff of this actual Borel continuation. -/
theorem actual_first_resonance_real_left_source_bounded (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) :
    ∃ a : ℝ,1≤a ∧ a<firstOddResonance ∧ ∃ M : ℝ,0≤M ∧
      ∀ t∈Ico a firstOddResonance,
        ‖rayNonlinear (shiftedOddCoefficient c) (actualRealBorelRay c C q hc3 hC hq hc) t‖≤M := by
  let μ := firstOddResonance
  have hμ : 2<μ ∧ μ<3 := firstOddResonance_range
  let f := actualRealBorelRay c C q hc3 hC hq hc
  let d := shiftedOddCoefficient c
  let G := rayNonlinear d f
  have hfc := actualRealBorelRay_causal c C q hc3 hC hq hc
  let g0 := rayHistory f 1
  have hg0 : BoundedIntegrable g0 := actual_real_history_bounded c C q hc3 hC hq hc 1 zero_le_one (by linarith [hμ.1])
  have hg0c : Causal g0 := rayHistory_causal f hfc 1
  obtain ⟨hi,B,hB,hg0B⟩ := hg0
  obtain ⟨L,hL,hcoef⟩ := shiftedOddCoefficient_growth c C q hq hc
  let Q := max L B
  have hQ : 1≤Q := hL.trans (le_max_left _ _)
  have hBQ : B≤Q := le_max_right _ _
  have hLQ : L≤Q := le_max_left _ _
  have hdQ : ∀ n,‖d n‖≤Q^(n+1) := fun n=>(hcoef n).trans (pow_le_pow_left₀ (by linarith) hLQ _)
  let K := ∑' n,rayEnvelope Q n
  have hK : 0≤K := tsum_nonneg (rayEnvelope_nonnegative Q hQ)
  let δ := min (1/2:ℝ) (1/(12*(K+1)))
  have hδ : 0<δ := by dsimp [δ];positivity
  have hδ1 : δ≤1/2 := min_le_left _ _
  have hδK : δ≤1/(12*(K+1)) := min_le_right _ _
  let a := μ-δ
  have ha : 1≤a := by dsimp [a];linarith [hμ.1]
  have haμ : a<μ := by dsimp [a];linarith
  have ha2 : μ≤2*a := by dsimp [a];linarith [hμ.1]
  let g := rayHistory f a
  have hgc := rayHistory_causal f hfc a
  have hgg0 : AgreeThrough g g0 1 := fun s hs=>(rayHistory_agree f a s (hs.trans ha)).symm.trans (rayHistory_agree f 1 s hs)
  have hk : ∀ w∈Icc 0 δ,‖rayDerivativeKernel d g w‖≤w*K := by
    intro w hw
    have hw1 : w≤1 := by linarith [hw.2]
    rw [rayKernel_agreeThrough d g g0 1 hgc hg0c hgg0 w hw1]
    exact actual_ray_kernel_linear_bound g0 ⟨hi,B,hB,hg0B⟩ hg0c d Q hQ
      (fun s _=>(hg0B s).trans hBQ) hdQ w ⟨hw.1,hw1.trans hQ⟩
  have hFcont : Continuous (rayNonlinear d g) := actual_real_cutoff_source_continuous c C q hc3 hC hq hc a (by linarith) haμ
  obtain ⟨H,hH⟩ := isCompact_Icc.exists_bound_of_continuousOn (s:=Icc a μ) hFcont.continuousOn
  let A := max H 0
  have hA : 0≤A := le_max_right _ _
  have hHA : ∀ s∈Icc a μ,‖rayNonlinear d g s‖≤A := fun s hs=>(hH s hs).trans (le_max_left _ _)
  have hsmall : 3*K*δ≤1/2 := by
    have h := (le_div_iff₀ (by positivity : 0<12*(K+1))).1 hδK
    nlinarith [mul_nonneg hK hδ.le]
  refine ⟨a,ha,haμ,2*A,by positivity,?_⟩
  intro T hT
  have hGc : ContinuousOn G (Icc a T) :=
    (actual_real_source_continuousOn c C q hc3 hC hq hc T (by linarith [hT.1]) hT.2).mono (fun s hs=>⟨by linarith [hs.1],hs.2⟩)
  obtain ⟨u,hu,hmax⟩ := isCompact_Icc.exists_isMaxOn (s:=Icc a T) ⟨a,le_rfl,hT.1⟩ hGc.norm
  let P := ‖G u‖
  have hP : 0≤P := norm_nonneg _
  have hbP : ∀ s∈Icc a T,‖G s‖≤P := fun s hs=>hmax hs
  have huμ : u<μ := hu.2.trans_lt hT.2
  have hsplit := actual_real_source_split c C q hc3 hC hq hc a u (by linarith) hu.1 huμ (huμ.le.trans ha2)
  change G u=rayNonlinear d g u+∫ s in a..u,wienerConvolution (f s) (rayDerivativeKernel d g (u-s)) at hsplit
  have hiBound : ‖∫ s in a..u,wienerConvolution (f s) (rayDerivativeKernel d g (u-s))‖≤3*K*P*(u-a) := by
    rw [←abs_of_nonneg (sub_nonneg.mpr hu.1)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s hs
    rw [uIoc_of_le hu.1] at hs
    have hsT : s∈Icc a T := ⟨hs.1.le,hs.2.trans hu.2⟩
    have hsμ : s<μ := hsT.2.trans_lt hT.2
    have hμs : 0<μ-s := sub_pos.mpr hsμ
    have hw : u-s∈Icc 0 δ := ⟨by linarith [hs.2],by dsimp [a] at hsT;linarith [hsT.1,huμ]⟩
    have hf := actual_real_resonance_inverse_bound c C q hc3 hC hq hc s (ha.trans hsT.1) hsμ
    change ‖f s‖≤3/(μ-s)*‖G s‖ at hf
    have hfb : ‖f s‖≤3/(μ-s)*P := hf.trans (mul_le_mul_of_nonneg_left (hbP s hsT) (by positivity))
    calc
      _ ≤ ‖f s‖*‖rayDerivativeKernel d g (u-s)‖ := wienerConvolution_norm_le _ _
      _ ≤ (3/(μ-s)*P)*((u-s)*K) := mul_le_mul hfb (hk _ hw) (norm_nonneg _) (by positivity)
      _ ≤ 3*K*P := by
        have hr : (u-s)/(μ-s)≤1 := (div_le_one hμs).2 (by linarith)
        have h := mul_le_mul_of_nonneg_left hr (show 0≤3*K*P by positivity)
        calc
          _ = (3*K*P)*((u-s)/(μ-s)) := by ring
          _ ≤ 3*K*P := by simpa using h
  have hPbound : P≤A+3*K*P*(u-a) := by
    change ‖G u‖≤_
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add (hHA u ⟨hu.1,huμ.le⟩) hiBound)
  have huδ : u-a≤δ := by dsimp [a];linarith
  have hprod : 3*K*P*(u-a)≤P/2 := by
    have h := mul_le_mul_of_nonneg_left huδ (show 0≤3*K*P by positivity)
    have h' := mul_le_mul_of_nonneg_right hsmall hP
    nlinarith
  have hP2 : P≤2*A := by linarith
  exact (hbP T ⟨hT.1,le_rfl⟩).trans hP2

end KGActual
#print axioms KGActual.actual_first_resonance_real_left_source_bounded
