import KleinGordonAnalyticPhysicalSource
import Mathlib.Analysis.Complex.RemovableSingularity

open scoped ENNReal NNReal
open Set Filter MeasureTheory intervalIntegral
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1500000

theorem analyticPhysicalDerivativeKernel_zero (c : ℕ→ℂ) (U : ℂ→Wiener) :
    analyticPhysicalDerivativeKernel c U 0=0 := by
  unfold analyticPhysicalDerivativeKernel
  simp [analyticBorelFold]

/-- The actual complex physical kernel vanishes linearly near zero. The
small factor comes from each of the at least two true convolution inputs,
with the entire analytic nonlinearity summed by the factorial bound. -/
theorem actual_physical_kernel_linear_zero (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) :
    ∃ A : ℝ,0≤A ∧ ∀ p : ℂ,‖p‖≤1→
      ‖analyticPhysicalDerivativeKernel c (diskExtendedBorel c C q hc3 hC hq hc) p‖≤A*‖p‖ := by
  let U := diskExtendedBorel c C q hc3 hC hq hc
  let d := shiftedOddCoefficient c
  obtain ⟨B,hB,hU⟩ := actual_disk_field_compact_bound c C q hc3 hC hq hc 1 (by linarith [firstOddResonance_range.1])
  obtain ⟨L,hL,hcoef⟩ := shiftedOddCoefficient_growth c C q hq hc
  let S := max (3*L) B
  have hS : 1≤S := (by linarith : 1≤3*L).trans (le_max_left _ _)
  have hLS : 3*L≤S := le_max_left _ _
  have hBS : B≤S := le_max_right _ _
  let A := ∑' n,rayEnvelope S n
  have hA : 0≤A := tsum_nonneg (rayEnvelope_nonnegative S hS)
  refine ⟨A,hA,?_⟩
  intro p hp
  by_cases hp0 : p=0
  · subst p
    simp [analyticPhysicalDerivativeKernel_zero]
  have hpμ : ‖p‖*1<firstOddResonance := by simpa using hp.trans_lt (by linarith [firstOddResonance_range.1] : 1<firstOddResonance)
  let f := complexDiskRayField c C q hc3 hC hq hc p
  let g := rayHistory f 1
  have hg := complexDiskRayHistory_bounded c C q hc3 hC hq hc p 1 zero_le_one hpμ
  have hgc := rayHistory_causal f (complexDiskRayField_causal c C q hc3 hC hq hc p) 1
  have hbound : ∀ s∈Icc 0 1,‖g s‖≤‖p‖*B := by
    intro s hs
    rw [show g s=f s from (rayHistory_agree f 1 s hs.2).symm]
    change ‖complexDiskRayField c C q hc3 hC hq hc p s‖≤_
    rw [complexDiskRayField,if_pos hs.1,norm_smul]
    apply mul_le_mul_of_nonneg_left (hU _ ?_) (norm_nonneg _)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs.1]
    exact (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg p)).trans_eq (one_mul _)|>.trans hp
  have hmatch : ∀ s∈Icc 0 1, g s=p • U ((s:ℂ)*p) := by
    intro s hs
    rw [show g s=f s from (rayHistory_agree f 1 s hs.2).symm]
    simp [f,U,complexDiskRayField,hs.1]
  let Aterm : ℕ→Wiener := fun n=>historyKernelCoeff d n • rayFold g (n+2) 1
  have hbA : ∀ n,‖Aterm n‖≤‖p‖^2*rayEnvelope S n := by
    intro n
    have hf := rayFold_factorial_bound g hg hgc (‖p‖*B) 1 (by positivity) hbound (n+1) 1 ⟨zero_le_one,le_rfl⟩
    rw [one_pow,mul_one] at hf
    have hcoefS : ‖historyKernelCoeff d n‖≤S^(n+1) :=
      (historyKernelCoeff_growth d L hL hcoef n).trans (pow_le_pow_left₀ (by positivity) hLS _)
    have hpow : ‖p‖^n≤1 := by simpa using pow_le_pow_left₀ (norm_nonneg p) hp n
    have hbS : ‖p‖*B≤‖p‖*S := mul_le_mul_of_nonneg_left hBS (norm_nonneg p)
    calc
      _ ≤ ‖historyKernelCoeff d n‖*((‖p‖*B)^(n+2)/((n+1).factorial:ℝ)) := by
        unfold Aterm
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left hf (norm_nonneg _)
      _ ≤ S^(n+1)*((‖p‖*S)^(n+2)/((n+1).factorial:ℝ)) :=
        mul_le_mul hcoefS (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbS _) (by positivity)) (by positivity) (by positivity)
      _ = ‖p‖^2*‖p‖^n*(S^(2*n+3)/((n+1).factorial:ℝ)) := by
        rw [mul_pow,show 2*n+3=n+1+(n+2) by omega,pow_add,show n+2=2+n by omega,pow_add]
        ring
      _ ≤ ‖p‖^2*(S^(2*n+3)/((n+1).factorial:ℝ)) := by
        gcongr
        exact mul_le_of_le_one_right (by positivity) hpow
      _ ≤ ‖p‖^2*rayEnvelope S n := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hden : (0:ℝ)<(n.factorial:ℝ) := by positivity
        have hfac : (n.factorial:ℝ)≤((n+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_le (by omega : n≤n+1)
        have hmono : S^(2*n+3)≤S^(3*n+6) := pow_le_pow_right₀ hS (by omega)
        have hs : S^(3*n+6)/((n.factorial:ℝ))≤rayEnvelope S n := by
          unfold rayEnvelope
          rw [show 3*n+6=6+3*n by omega,pow_add,pow_mul]
          have h0 : 0≤S^6*(S^3)^n/(n.factorial:ℝ) := by positivity
          calc
            _ = S^6*((S^3)^n/(n.factorial:ℝ)) := by ring
            _ ≤ 3*S^6*((S^3)^n/(n.factorial:ℝ)) := by nlinarith [mul_nonneg (show 0≤S^6 by positivity) (show 0≤(S^3)^n/(n.factorial:ℝ) by positivity)]
        exact (div_le_div_of_nonneg_left (by positivity) hden hfac).trans
          ((div_le_div_of_nonneg_right hmono hden.le).trans hs)
  have hsA : Summable (fun n=>‖Aterm n‖) := ((rayEnvelope_summable S).mul_left (‖p‖^2)).of_nonneg_of_le (fun _=>norm_nonneg _) hbA
  have hG : ‖rayDerivativeKernel d g 1‖≤‖p‖^2*A := by
    unfold rayDerivativeKernel
    change ‖∑' n,Aterm n‖≤‖p‖^2*A
    exact (norm_tsum_le_tsum_norm hsA).trans ((hsA.tsum_le_tsum hbA ((rayEnvelope_summable S).mul_left (‖p‖^2))).trans_eq (by rw [tsum_mul_left]))
  let Q := max L (‖p‖*B)
  have hQ : 1≤Q := hL.trans (le_max_left _ _)
  have hBQ : ‖p‖*B≤Q := le_max_right _ _
  have hLQ : L≤Q := le_max_left _ _
  have hdQ : ∀ n,‖d n‖≤Q^(n+1) := fun n=>(hcoef n).trans (pow_le_pow_left₀ (by linarith) hLQ _)
  have hgB : ∀ s∈Icc 0 Q,‖g s‖≤Q := by
    intro s hs
    by_cases h : s≤1
    · exact (hbound s ⟨hs.1,h⟩).trans hBQ
    · rw [show g s=0 from indicator_of_notMem (show s∉Iic 1 from h) _ ,norm_zero]
      linarith
  have he := actual_ray_kernel_matches_complex c U p hp0 g hg hgc 1 1 Q ⟨zero_le_one,le_rfl⟩ hQ hQ hgB hdQ hmatch
  rw [Complex.ofReal_one,one_mul] at he
  rw [he,norm_smul] at hG
  have hn : 0<‖p‖ := norm_pos_iff.mpr hp0
  apply (mul_le_mul_iff_left₀ hn).mp
  nlinarith [hG]

/-- Actual complex derivative kernel is holomorphic at the apparent
normalization singularity zero, with genuine value zero there. -/
theorem actual_physical_kernel_analyticAt_zero (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) :
    AnalyticAt ℂ (analyticPhysicalDerivativeKernel c (diskExtendedBorel c C q hc3 hC hq hc)) 0 := by
  let K := analyticPhysicalDerivativeKernel c (diskExtendedBorel c C q hc3 hC hq hc)
  obtain ⟨A,hA,hbound⟩ := actual_physical_kernel_linear_zero c C q hc3 hC hq hc
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
  · have hnear : ∀ᶠ p : ℂ in nhds 0,‖p‖<firstOddResonance :=
      continuous_norm.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds (by simpa using (by linarith [firstOddResonance_range.1] : 0<firstOddResonance)))
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin (a:=(0:ℂ)) (s:={0}ᶜ)] with p hp h0
    exact (actual_physical_kernel_analyticAt_nonzero c C q hc3 hC hq hc p (Or.inr hp) h0).differentiableAt
  · change Tendsto K (nhds 0) (nhds (K 0))
    rw [show K 0=0 from analyticPhysicalDerivativeKernel_zero _ _]
    have hupper : Tendsto (fun p : ℂ=>A*‖p‖) (nhds 0) (nhds 0) := by
      have hN : Tendsto (fun p : ℂ=>‖p‖) (nhds 0) (nhds ‖(0:ℂ)‖) := continuous_norm.continuousAt.tendsto
      have hC : Tendsto (fun _ : ℂ=>A) (nhds 0) (nhds A) := tendsto_const_nhds
      simpa using hC.mul hN
    apply squeeze_zero_norm' _ hupper
    have hnear : ∀ᶠ p : ℂ in nhds 0,‖p‖<1 := continuous_norm.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds (by simp))
    filter_upwards [hnear] with p hp
    exact hbound p hp.le

end KGActual
#print axioms KGActual.actual_physical_kernel_linear_zero
#print axioms KGActual.actual_physical_kernel_analyticAt_zero
