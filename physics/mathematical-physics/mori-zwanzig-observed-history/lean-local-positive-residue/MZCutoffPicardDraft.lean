import MZVolterraDraft
import Mathlib.Analysis.Normed.Group.FunctionSeries

open Set MeasureTheory Filter
open scoped Topology BigOperators Matrix.Norms.Elementwise ComplexOrder
namespace MZResidue
set_option maxHeartbeats 600000

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℂ

noncomputable def picardTerm (B : ℝ → Mat) : ℕ → ℝ → Mat
  | 0 => fun _ => 1
  | n+1 => forwardMatrix B (picardTerm B n)

private theorem continuousForwardGlob {B C : ℝ → Mat} (hB : Continuous B) (hC : Continuous C) :
    Continuous (forwardMatrix B C) := by
  have ho : Continuous (Function.uncurry (fun t s : ℝ => B s*C (t-s))) :=
    (hB.comp continuous_snd).mul (hC.comp (continuous_fst.sub continuous_snd))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous ho continuous_id

theorem picardTerm_continuous {B : ℝ → Mat} (hB : Continuous B) (n : ℕ) :
    Continuous (picardTerm B n) := by
  induction n with
  | zero => exact continuous_const
  | succ n hn => exact continuousForwardGlob hB hn

private noncomputable def picardMajor (q : ℝ) (n : Nat) (t : ℝ) :=
  ‖(1:Mat)‖ * ((q*t)^n/(n.factorial:ℝ))

private theorem picardMajor_integral (q t : ℝ) (n : ℕ) :
    (∫ s : ℝ in 0..t, q*picardMajor (I := I) q n (t-s)) =
      picardMajor (I := I) q (n+1) t := by
  change (∫ s : ℝ in 0..t,(fun u : ℝ => q*picardMajor (I := I) q n u) (t-s)) = _
  rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ => q*picardMajor (I := I) q n u) t]
  simp only [sub_self,sub_zero,picardMajor,mul_pow]
  have e (u : ℝ) : q * (‖(1:Mat)‖ * (q^n*u^n/(n.factorial:ℝ))) =
      (q*‖(1:Mat)‖*q^n/(n.factorial:ℝ))*u^n := by ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul,integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero n),sub_zero,Nat.factorial_succ,Nat.cast_mul,
    Nat.cast_succ,pow_succ']
  have hne : (n.factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hn : (n:ℝ)+1≠0 := by positivity
  field_simp

theorem picardTerm_factorial {B : ℝ → Mat} (hB : Continuous B) (M : ℝ) (hM : 0≤M)
    (hb : ∀ t≥0,‖B t‖≤M) (n : ℕ) (t : ℝ) (ht : 0≤t) :
    ‖picardTerm B n t‖≤picardMajor (I := I) ((Fintype.card I:ℝ)*M) n t := by
  let q := (Fintype.card I:ℝ)*M
  have hq : 0≤q := by positivity
  induction n generalizing t with
  | zero => simp [picardTerm,picardMajor]
  | succ n ih =>
    show ‖∫ s : ℝ in 0..t,B s*picardTerm B n (t-s)‖ ≤ _
    calc
      _ ≤ ∫ s : ℝ in 0..t, ‖B s*picardTerm B n (t-s)‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht
      _ ≤ ∫ s : ℝ in 0..t, q*picardMajor (I := I) q n (t-s) := by
        apply intervalIntegral.integral_mono_on ht
        · exact ((hB.mul ((picardTerm_continuous hB n).comp (continuous_const.sub continuous_id))).norm).intervalIntegrable _ _
        · exact (show Continuous (fun s : ℝ => q*picardMajor (I := I) q n (t-s)) by
            unfold picardMajor
            fun_prop).intervalIntegrable _ _
        · intro s hs
          have u := sub_nonneg.mpr hs.2
          have hj := ih (t-s) u
          calc
            _ ≤ (Fintype.card I:ℝ)*(‖B s‖*‖picardTerm B n (t-s)‖) := mat_norm_mul_dim _ _
            _ ≤ (Fintype.card I:ℝ)*(M*picardMajor (I := I) q n (t-s)) := by
              gcongr
              exact hb s hs.1
            _ = _ := by dsimp [q]; ring
      _ = _ := picardMajor_integral q t n

noncomputable def picardResponse (B : ℝ → Mat) (t : ℝ) : Mat :=
  ∑' n : ℕ,picardTerm B n t

private theorem summable_picardMajor (q t : ℝ) :
    Summable (fun n => picardMajor (I := I) q n t) :=
  (Real.summable_pow_div_factorial (q*t)).mul_left ‖(1:Mat)‖

theorem picardResponse_cont_on {B : ℝ → Mat} (hB : Continuous B) (M : ℝ) (hM : 0≤M)
    (hb : ∀ t≥0,‖B t‖≤M) : ContinuousOn (picardResponse B) (Ici 0) := by
  let q := (Fintype.card I:ℝ)*M
  have hq : 0≤q := by positivity
  have hL (a : ℝ) : ContinuousOn (picardResponse B) (Icc 0 a) := by
    apply continuousOn_tsum (fun n => (picardTerm_continuous hB n).continuousOn)
      (summable_picardMajor (I := I) q a)
    intro n t ht
    apply (picardTerm_factorial hB M hM hb n t ht.1).trans
    unfold picardMajor
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg hq ht.1) (mul_le_mul_of_nonneg_left ht.2 hq) n)
      (by positivity)) (norm_nonneg _)
  intro t ht
  have h' := hL (t+1) t ⟨ht,by linarith⟩
  have hh : Ici (0:ℝ) ∩ Iio (t+1) ∈ 𝓝[Ici (0:ℝ)] t :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show t<t+1 by linarith)))
  apply h'.mono_left
  apply le_inf nhdsWithin_le_nhds
  apply le_principal_iff.mpr
  exact mem_of_superset hh (fun x hx => ⟨hx.1,hx.2.le⟩)

private noncomputable def leftMulCLM (A : Mat) : Mat →L[ℝ] Mat :=
  ((LinearMap.mul ℝ Mat) A).mkContinuous ((Fintype.card I : ℝ)*‖A‖)
    (fun B => (mat_norm_mul_dim A B).trans_eq (by ring))

@[simp] private theorem leftMulCLM_apply (A B : Mat) : leftMulCLM A B=A*B := rfl

private theorem picardTerm_norm_summable {B : ℝ → Mat} (hB : Continuous B) (M : ℝ) (hM : 0≤M)
    (hb : ∀ t≥0,‖B t‖≤M) (t : ℝ) (ht : 0≤t) :
    Summable (fun n => ‖picardTerm B n t‖) :=
  (summable_picardMajor (I := I) ((Fintype.card I:ℝ)*M) t).of_nonneg_of_le
    (fun n => norm_nonneg _) (fun n => picardTerm_factorial hB M hM hb n t ht)

private theorem picardSummable {B : ℝ → Mat} (hB : Continuous B) (M : ℝ) (hM : 0≤M)
    (hb : ∀ t≥0,‖B t‖≤M) (t : ℝ) (ht : 0≤t) : Summable (fun n => picardTerm B n t) :=
  (picardTerm_norm_summable hB M hM hb t ht).of_norm

theorem picardResponse_global_bound {B : ℝ → Mat} (hB : Continuous B) (M : ℝ) (hM : 0≤M)
    (hb : ∀ t≥0,‖B t‖≤M) (t : ℝ) (ht : 0≤t) :
    ‖picardResponse B t‖≤‖(1:Mat)‖*Real.exp (((Fintype.card I:ℝ)*M)*t) := by
  let q := (Fintype.card I:ℝ)*M
  unfold picardResponse
  calc
    _ ≤ ∑' n, ‖picardTerm B n t‖ := norm_tsum_le_tsum_norm (picardTerm_norm_summable hB M hM hb t ht)
    _ ≤ ∑' n, picardMajor (I := I) q n t :=
      Summable.tsum_le_tsum (fun n => picardTerm_factorial hB M hM hb n t ht)
        (picardTerm_norm_summable hB M hM hb t ht) (summable_picardMajor (I := I) q t)
    _ = _ := by
      simp only [picardMajor,tsum_mul_left,Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div,q]

theorem picardResponse_integrated_equation {B : ℝ → Mat} (hB : Continuous B) (M : ℝ) (hM : 0≤M)
    (hb : ∀ t≥0,‖B t‖≤M) (t : ℝ) (ht : 0≤t) :
    picardResponse B t=1+forwardMatrix B (picardResponse B) t := by
  let q := (Fintype.card I:ℝ)*M
  have hq : 0≤q := by positivity
  let g := fun n s => B s*picardTerm B n (t-s)
  let μ : Measure ℝ := volume.restrict (Ioc 0 t)
  have hgc (n : ℕ) : Continuous (g n) :=
    hB.mul ((picardTerm_continuous hB n).comp (continuous_const.sub continuous_id))
  have idg (n : ℕ) : Integrable (g n) μ :=
    (hgc n).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hdom (n : ℕ) (s : ℝ) (hs : s∈Ioc 0 t) :
      ‖g n s‖≤q*picardMajor (I := I) q n t := by
    have hns : 0≤t-s := sub_nonneg.mpr hs.2
    have ht' : t-s≤t := sub_le_self _ hs.1.le
    have hj : picardMajor (I := I) q n (t-s) ≤ picardMajor (I := I) q n t := by
      unfold picardMajor
      gcongr
    have hTerm := (picardTerm_factorial hB M hM hb n (t-s) hns).trans hj
    calc
      _ ≤ (Fintype.card I:ℝ)*(‖B s‖*‖picardTerm B n (t-s)‖) := mat_norm_mul_dim _ _
      _ ≤ (Fintype.card I:ℝ)*(M*picardMajor (I := I) q n t) := by
        gcongr
        exact hb s hs.1.le
      _ = _ := by dsimp [q]; ring
  have hSum : Summable (fun n => ∫ s : ℝ, ‖g n s‖ ∂μ) := by
    have hComm (n : ℕ) : (∫ s : ℝ, ‖g n s‖ ∂μ) ≤ (t*q)*picardMajor (I := I) q n t := by
      change (∫ s : ℝ in Ioc 0 t, ‖g n s‖) ≤ _
      calc
        _ ≤ ∫ s : ℝ in Ioc 0 t,q*picardMajor (I := I) q n t := by
          apply setIntegral_mono_on (idg n).norm
            (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc
          exact hdom n
        _ = _ := by simp [Real.volume_Ioc,ht, mul_comm t, mul_assoc, mul_left_comm]
    exact ((summable_picardMajor (I := I) q t).mul_left (t*q)).of_nonneg_of_le
      (fun n => integral_nonneg fun _ => norm_nonneg _) hComm
  have hi : (∫ s : ℝ, (∑' n, g n s) ∂μ) = ∑' n, (∫ s : ℝ, g n s ∂μ) :=
    (integral_tsum_of_summable_integral_norm idg hSum).symm
  have htIntegral : forwardMatrix B (picardResponse B) t = ∑' n, picardTerm B (n+1) t := by
    unfold forwardMatrix
    rw [intervalIntegral.integral_of_le ht]
    calc
      _ = ∫ s : ℝ, (∑' n, g n s) ∂μ := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro s hs
        have hg := (leftMulCLM (B s)).map_tsum
          (picardSummable hB M hM hb (t-s) (sub_nonneg.mpr hs.2))
        simpa only [g,leftMulCLM_apply,picardResponse] using hg
      _ = _ := hi
      _ = _ := by
        congr 1
        funext n
        change (∫ s in Ioc 0 t, B s*picardTerm B n (t-s)) =
          ∫ s in (0:ℝ)..t,B s*picardTerm B n (t-s)
        exact (intervalIntegral.integral_of_le ht).symm
  rw [htIntegral]
  exact (picardSummable hB M hM hb t ht).tsum_eq_zero_add

noncomputable def cutoffIntegratedKernel (K : ℝ → Mat) (D : Mat) (τ t : ℝ) : Mat :=
  D - (∫ s : ℝ in 0..min t τ, K s)

theorem sharp_cutoff_integrated_solution (K : ℝ → Mat) (D : Mat) (τ M : ℝ)
    (hτ : 0≤τ) (hM : 0≤M) (hK : Continuous K) (hKb : ∀ t>0,‖K t‖≤M) :
    ∃ Cτ : ℝ → Mat, ContinuousOn Cτ (Ici 0) ∧ Cτ 0=1 ∧
      (∀ t≥0, Cτ t=1+forwardMatrix (cutoffIntegratedKernel K D τ) Cτ t) ∧
      ∀ t≥0,‖Cτ t‖≤‖(1:Mat)‖ * Real.exp (((Fintype.card I:ℝ)*(‖D‖+τ*M))*t) := by
  let B := cutoffIntegratedKernel K D τ
  have hB : Continuous B := by
    unfold B cutoffIntegratedKernel
    apply continuous_const.sub
    exact (intervalIntegral.continuous_primitive (fun a b => hK.intervalIntegrable a b) 0).comp
      (continuous_id.min continuous_const)
  have hb (t : ℝ) (ht : 0≤t) : ‖B t‖≤‖D‖+τ*M := by
    have h0 : 0≤min t τ := le_min ht hτ
    have hNorm :
        ‖∫ s : ℝ in (0:ℝ)..min t τ, K s‖ ≤ M*|min t τ-0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const
        (fun s hs => by rw [Set.uIoc_of_le h0] at hs; exact hKb s hs.1)
    have hNorm' : ‖∫ s : ℝ in (0:ℝ)..min t τ, K s‖ ≤ τ*M := by
      simp only [sub_zero,abs_of_nonneg h0] at hNorm
      exact hNorm.trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) hM).trans_eq (mul_comm _ _))
    exact (norm_sub_le _ _).trans (add_le_add_left hNorm' _)
  have hMB : 0≤‖D‖+τ*M := by positivity
  refine ⟨picardResponse B,picardResponse_cont_on hB _ hMB hb,?_,
    picardResponse_integrated_equation hB _ hMB hb,picardResponse_global_bound hB _ hMB hb⟩
  simpa [forwardMatrix] using picardResponse_integrated_equation hB _ hMB hb 0 le_rfl

noncomputable def sharpCutoffKernel (K : ℝ → Mat) (τ : ℝ) : ℝ → Mat :=
  (Iic τ).indicator K

private theorem cutoff_measurable {K : ℝ → Mat} (hK : Continuous K) (τ : ℝ) :
    AEStronglyMeasurable (sharpCutoffKernel K τ) :=
  hK.aestronglyMeasurable.indicator measurableSet_Iic

private theorem cutoff_integral_split (K : ℝ → Mat) (hK : Continuous K)
    (τ t : ℝ) (hτ : 0≤τ) (ht : 0≤t) :
    (∫ s : ℝ in (0:ℝ)..t, sharpCutoffKernel K τ s) = ∫ s : ℝ in (0:ℝ)..min t τ,K s := by
  by_cases h : t≤τ
  · rw [min_eq_left h]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    exact indicator_of_mem (show s∈Iic τ from hs.2.trans h) K
  · have hle := (lt_of_not_ge h).le
    rw [min_eq_right hle, intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le hτ]
    have hset : (Ioc (0:ℝ) t) ∩ Iic τ = Ioc (0:ℝ) τ := by
      ext s
      simp only [mem_inter_iff,mem_Ioc,mem_Iic]
      exact ⟨fun hs => ⟨hs.1.1,hs.2⟩,fun hs => ⟨⟨hs.1,hs.2.trans hle⟩,hs.2⟩⟩
    unfold sharpCutoffKernel
    rw [setIntegral_indicator measurableSet_Iic,hset]

private theorem integrated_cutoff_eq (K : ℝ → Mat) (hK : Continuous K) (D : Mat)
    (τ t : ℝ) (hτ : 0≤τ) (ht : 0≤t) :
    cutoffIntegratedKernel K D τ t =
      D-forwardMatrix (sharpCutoffKernel K τ) (fun _ => (1:Mat)) t := by
  unfold cutoffIntegratedKernel forwardMatrix
  simp_rw [mul_one]
  rw [cutoff_integral_split K hK τ t hτ ht]

private noncomputable def cutoffWeight (z : ℂ) (f : ℝ → Mat) (t : ℝ) : Mat :=
  Complex.exp (-z*(t:ℂ)) • f t

private theorem cutoff_weight_integrable {f : ℝ → Mat} {M γ : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (h : ∀ t>0, ‖f t‖≤M*Real.exp (-γ*t))
    (z : ℂ) (hz : 0<γ+z.re) : IntegrableOn (cutoffWeight z f) (Ioi 0) := by
  refine ((integrableOn_exp_mul_Ioi (a := -(γ+z.re)) (by linarith) 0).const_mul M).mono' ?_ ?_
  · exact ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable).smul hf
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    unfold cutoffWeight
    rw [norm_smul,Complex.norm_exp]
    simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    have q := mul_le_mul_of_nonneg_left (h t ht) (Real.exp_nonneg (-z.re*t))
    rw [show -(γ+z.re)*t=-z.re*t+ -γ*t by ring,Real.exp_add]
    exact q.trans_eq (by ring)

private theorem vectorLaplace_constant (D : Mat) (z : ℂ) (hz : 0<z.re) :
    vectorLaplace (fun _ => D) z = z⁻¹ • D := by
  unfold vectorLaplace
  rw [integral_smul_const, integral_exp_mul_complex_Ioi (show (-z).re<0 by simp [hz])]
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,neg_div,one_div]
  rw [←inv_neg,neg_neg]

private noncomputable def cutoffMulL : Mat →L[ℝ] Mat →L[ℝ] Mat :=
  (LinearMap.mul ℝ Mat).mkContinuous₂ (Fintype.card I:ℝ) (fun A B =>
    (mat_norm_mul_dim A B).trans_eq (by ring))

@[simp] private theorem cutoffMulL_apply (A B : Mat) : cutoffMulL A B=A*B := rfl

private theorem weight_forward_cutoff (F G : ℝ → Mat) (z : ℂ) (t : ℝ) :
    cutoffWeight z (forwardMatrix F G) t =
      ∫ s : ℝ in 0..t,cutoffMulL (cutoffWeight z F s) (cutoffWeight z G (t-s)) := by
  unfold cutoffWeight forwardMatrix
  rw [←intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro s _
  simp only [cutoffMulL_apply,Matrix.smul_mul,Matrix.mul_smul,smul_smul,←Complex.exp_add,Complex.ofReal_sub]
  congr 2
  ring

private theorem cutoff_forward_int (F G : ℝ → Mat) (z : ℂ)
    (hF : IntegrableOn (cutoffWeight z F) (Ioi 0))
    (hG : IntegrableOn (cutoffWeight z G) (Ioi 0)) :
    IntegrableOn (cutoffWeight z (forwardMatrix F G)) (Ioi 0) := by
  have h := integrable_posConvolution (μ := volume) (ν := volume) hF hG cutoffMulL
  apply h.integrableOn.congr_fun ?_ measurableSet_Ioi
  intro t ht
  rw [weight_forward_cutoff,posConvolution,indicator_of_mem ht]

private theorem vectorLaplace_add_cutoff (F G : ℝ → Mat) (z : ℂ)
    (hF : IntegrableOn (cutoffWeight z F) (Ioi 0))
    (hG : IntegrableOn (cutoffWeight z G) (Ioi 0)) :
    vectorLaplace (fun t => F t+G t) z = vectorLaplace F z+vectorLaplace G z := by
  change (∫ t : ℝ in Ioi 0, cutoffWeight z (fun t => F t+G t) t) =
    (∫ t : ℝ in Ioi 0, cutoffWeight z F t)+(∫ t : ℝ in Ioi 0, cutoffWeight z G t)
  simpa only [cutoffWeight,smul_add] using integral_add hF hG

private theorem vectorLaplace_sub_cutoff (F G : ℝ → Mat) (z : ℂ)
    (hF : IntegrableOn (cutoffWeight z F) (Ioi 0))
    (hG : IntegrableOn (cutoffWeight z G) (Ioi 0)) :
    vectorLaplace (fun t => F t-G t) z = vectorLaplace F z-vectorLaplace G z := by
  change (∫ t : ℝ in Ioi 0, cutoffWeight z (fun t => F t-G t) t) =
    (∫ t : ℝ in Ioi 0, cutoffWeight z F t)-(∫ t : ℝ in Ioi 0, cutoffWeight z G t)
  simpa only [cutoffWeight,smul_sub] using integral_sub hF hG

private theorem weight_const_integrable (D : Mat) (z : ℂ) (hz : 0<z.re) :
    IntegrableOn (cutoffWeight z (fun _ => D)) (Ioi 0) := by
  apply cutoff_weight_integrable (M := ‖D‖) (γ := 0) continuous_const.aestronglyMeasurable
  · intro t ht
    simp
  · simpa

private theorem cutoff_weight_bound (K : ℝ → Mat) (hK : Continuous K) (τ M : ℝ)
    (hM : 0≤M) (hb : ∀ t>0, ‖K t‖≤M) (z : ℂ) (hz : 0<z.re) :
    IntegrableOn (cutoffWeight z (sharpCutoffKernel K τ)) (Ioi 0) := by
  apply cutoff_weight_integrable (M := M) (γ := 0) ((cutoff_measurable hK τ).restrict)
  · intro t ht
    by_cases h : t≤τ
    · simpa [sharpCutoffKernel,indicator_of_mem (show t∈Iic τ from h)] using hb t ht
    · simp [sharpCutoffKernel,indicator_of_notMem (show t∉Iic τ from h),hM]
  · simpa

theorem exact_cutoff_integrated_transform (K : ℝ → Mat) (D : Mat) (τ M : ℝ)
    (hτ : 0≤τ) (hM : 0≤M) (hK : Continuous K) (hKb : ∀ t>0,‖K t‖≤M)
    (z : ℂ) (hz : 0<z.re) :
    vectorLaplace (cutoffIntegratedKernel K D τ) z =
      z⁻¹ • (D-vectorLaplace (sharpCutoffKernel K τ) z) := by
  let Kτ := sharpCutoffKernel K τ
  have hI := cutoff_weight_bound K hK τ M hM hKb z hz
  have hIone := weight_const_integrable (1:Mat) z hz
  have hID := weight_const_integrable D z hz
  have hIf := cutoff_forward_int Kτ (fun _ => (1:Mat)) z hI hIone
  calc
    _ = vectorLaplace (fun t => D-forwardMatrix Kτ (fun _ => (1:Mat)) t) z := by
      unfold vectorLaplace
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only
      rw [integrated_cutoff_eq K hK D τ t hτ ht.le]
    _ = _ := by
      rw [vectorLaplace_sub_cutoff _ _ z hID hIf, actual_laplace_forward Kτ _ z hI hIone,
        vectorLaplace_constant D z hz,vectorLaplace_constant (1:Mat) z hz,
        Matrix.mul_smul,mul_one,smul_sub]

noncomputable def discardedKernel (K : ℝ → Mat) (τ : ℝ) (s : ℝ) : Mat :=
  K s-sharpCutoffKernel K τ s

private theorem discarded_eq_indicator (K : ℝ → Mat) (τ : ℝ) :
    discardedKernel K τ = (Ioi τ).indicator K := by
  funext s
  unfold discardedKernel sharpCutoffKernel
  by_cases h : s≤τ
  · rw [indicator_of_mem (show s∈Iic τ from h),indicator_of_notMem (show s∉Ioi τ from not_lt_of_ge h),sub_self]
  · rw [indicator_of_notMem (show s∉Iic τ from h), indicator_of_mem (show s∈Ioi τ from lt_of_not_ge h),sub_zero]

private theorem cutoff_forward_error_formula (C K : ℝ → Mat) (τ t : ℝ)
    (hτ : 0≤τ) (ht : 0≤t) :
    forwardMatrix C (discardedKernel K τ) t =
      ∫ s : ℝ in τ..max t τ,C (t-s)*K s := by
  unfold forwardMatrix
  have hh : (∫ s : ℝ in (0:ℝ)..t,C s*discardedKernel K τ (t-s)) =
      (∫ s : ℝ in (0:ℝ)..t,(fun u : ℝ => C (t-u)*discardedKernel K τ u) (t-s)) := by
    apply intervalIntegral.integral_congr
    intro s hs
    dsimp only
    rw [show t-(t-s)=s by ring]
  rw [hh]
  rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ => C (t-u)*discardedKernel K τ u) t,
    sub_self,sub_zero,discarded_eq_indicator]
  by_cases h : t≤τ
  · rw [max_eq_right h,intervalIntegral.integral_same,intervalIntegral.integral_of_le ht]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [indicator_of_notMem (show s∉Ioi τ from not_lt_of_ge (hs.2.trans h)),mul_zero,Pi.zero_apply]
  · have h' := (lt_of_not_ge h).le
    rw [max_eq_left h',intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le h']
    have hf : (fun s => C (t-s) * (Ioi τ).indicator K s) =
        (Ioi τ).indicator (fun s => C (t-s)*K s) := by
      funext s
      by_cases hs : s∈Ioi τ
      · rw [indicator_of_mem hs,indicator_of_mem hs]
      · rw [indicator_of_notMem hs,indicator_of_notMem hs,mul_zero]
    rw [hf,setIntegral_indicator measurableSet_Ioi]
    have he : Ioi τ ∩ Ioc 0 t = Ioc τ t := by
      ext s
      simp only [mem_inter_iff,mem_Ioi,mem_Ioc]
      exact ⟨fun hs => ⟨hs.1,hs.2.2⟩,fun hs => ⟨hs.1,hτ.trans_lt hs.1,hs.2⟩⟩
    rw [inter_comm,he]

private theorem cutoff_forward_error_continuous (C K : ℝ → Mat) (τ : ℝ) (hτ : 0≤τ)
    (hC : ContinuousOn C (Ici 0)) (hK : Continuous K) :
    ContinuousOn (forwardMatrix C (discardedKernel K τ)) (Ici 0) := by
  let Ce := fun t => C (max 0 t)
  have hCe : Continuous Ce :=
    hC.comp_continuous (continuous_const.max continuous_id) (fun x => le_max_left 0 x)
  have hf : Continuous (Function.uncurry (fun t s : ℝ => Ce (t-s)*K s)) :=
    (hCe.comp (continuous_fst.sub continuous_snd)).mul (hK.comp continuous_snd)
  have hh : Continuous (fun t : ℝ => ∫ s in τ..max t τ, Ce (t-s)*K s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf
      (continuous_id.max continuous_const)
  apply hh.continuousOn.congr
  intro t ht
  rw [cutoff_forward_error_formula C K τ t hτ ht]
  dsimp only
  by_cases h : t≤τ
  · simp [max_eq_right h]
  · have h' := (lt_of_not_ge h).le
    rw [max_eq_left h']
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le h'] at hs
    simp [Ce,max_eq_right (sub_nonneg.mpr hs.2)]

theorem exact_cutoff_before_agreement_at_variation (C Cτ K : ℝ → Mat) (τ : ℝ)
    (hτ : 0≤τ)
    (hvar : ∀ t≥0,Cτ t=C t+forwardMatrix (forwardMatrix C (discardedKernel K τ)) Cτ t) :
    ∀ t∈Icc (0:ℝ) τ,Cτ t=C t := by
  intro t ht
  rw [hvar t ht.1]
  have hE : forwardMatrix (forwardMatrix C (discardedKernel K τ)) Cτ t = 0 := by
    unfold forwardMatrix
    calc
      _ = ∫ s : ℝ in (0:ℝ)..t,(0:Mat) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [Set.uIcc_of_le ht.1] at hs
        dsimp only
        rw [show (∫ v : ℝ in (0:ℝ)..s, C v * discardedKernel K τ (s-v)) =
            forwardMatrix C (discardedKernel K τ) s from rfl,
          cutoff_forward_error_formula C K τ s hτ hs.1,
          max_eq_right (hs.2.trans ht.2),intervalIntegral.integral_same,zero_mul]
      _ = _ := by simp
  exact congrArg (fun M : Mat => C t+M) hE |>.trans (add_zero _)

private theorem resolvent_of_integrated_equation (K Cτ : ℝ → Mat) (D : Mat)
    (τ M Q : ℝ) (hτ : 0≤τ) (hM : 0≤M) (hK : Continuous K)
    (hKb : ∀ t>0, ‖K t‖≤M) (hc : ContinuousOn Cτ (Ici 0))
    (hg : ∀ t≥0, ‖Cτ t‖≤‖(1:Mat)‖ * Real.exp (Q*t))
    (heq : ∀ t≥0,Cτ t=1+forwardMatrix (cutoffIntegratedKernel K D τ) Cτ t)
    (z : ℂ) (hz : 0<z.re) (hzQ : Q<z.re) :
    (z • (1:Mat)-D+vectorLaplace (sharpCutoffKernel K τ) z)*vectorLaplace Cτ z=1 := by
  let B := cutoffIntegratedKernel K D τ
  have hB : Continuous B := by
    unfold B cutoffIntegratedKernel
    apply continuous_const.sub
    exact (intervalIntegral.continuous_primitive (fun a b => hK.intervalIntegrable a b) 0).comp
      (continuous_id.min continuous_const)
  have hb (t : ℝ) (ht : 0<t) : ‖B t‖≤(‖D‖+τ*M)*Real.exp (-(0:ℝ)*t) := by
    have h0 : 0≤min t τ := le_min ht.le hτ
    have he := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := K) (a := 0) (b := min t τ) (C := M)
      (fun s hs => by rw [Set.uIoc_of_le h0] at hs; exact hKb s hs.1)
    simp only [sub_zero,abs_of_nonneg h0] at he
    have q := (he.trans (mul_le_mul_of_nonneg_left (min_le_right t τ) hM)).trans_eq (mul_comm _ _)
    simpa [B,cutoffIntegratedKernel] using
      (norm_sub_le D (∫ s : ℝ in (0:ℝ)..min t τ,K s)).trans (add_le_add_left q ‖D‖)
  have ib := cutoff_weight_integrable hB.aestronglyMeasurable hb z (by simpa using hz)
  have ic := cutoff_weight_integrable ((hc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    (γ := -Q) (fun t ht => by simpa only [neg_neg] using hg t ht.le) z (by linarith)
  have ifwd := cutoff_forward_int B Cτ z ib ic
  have ione := weight_const_integrable (1:Mat) z hz
  let H := vectorLaplace Cτ z
  let E := vectorLaplace (sharpCutoffKernel K τ) z
  have hEq : H = z⁻¹ • ((1:Mat)+(D-E)*H) := by
    calc
      _ = vectorLaplace (fun t => 1+forwardMatrix B Cτ t) z := by
        unfold H vectorLaplace
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        dsimp only
        rw [heq t ht.le]
      _ = _ := by
        rw [vectorLaplace_add_cutoff _ _ z ione ifwd,actual_laplace_forward _ _ z ib ic,
          vectorLaplace_constant (1:Mat) z hz, exact_cutoff_integrated_transform K D τ M hτ hM hK hKb z hz,
          Matrix.smul_mul,smul_add]
  have zn : z≠0 := fun h => by simp [h] at hz
  have h := congrArg (fun M : Mat => z • M) hEq
  change z • H = z • (z⁻¹ • ((1:Mat)+(D-E)*H)) at h
  rw [smul_smul,mul_inv_cancel₀ zn,one_smul,sub_mul] at h
  change (z • (1:Mat)-D+E)*H=1
  rw [add_mul,sub_mul,Matrix.smul_mul,one_mul,h]
  abel

private theorem forward_cont_both (A C : ℝ → Mat)
    (hA : ContinuousOn A (Ici 0)) (hC : ContinuousOn C (Ici 0)) :
    ContinuousOn (forwardMatrix A C) (Ici 0) := by
  let Ac := fun s => A (max 0 s)
  let Cc := fun s => C (max 0 s)
  have hAc : Continuous Ac :=
    hA.comp_continuous (continuous_const.max continuous_id) (fun s => le_max_left 0 s)
  have hCc : Continuous Cc :=
    hC.comp_continuous (continuous_const.max continuous_id) (fun s => le_max_left 0 s)
  apply (continuousForwardGlob hAc hCc).continuousOn.congr
  intro t ht
  unfold forwardMatrix
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_le ht] at hs
  simp [Ac,Cc,max_eq_right hs.1,max_eq_right (sub_nonneg.mpr hs.2)]

/-- The actual cutoff solution and exact matrix-ordered variation (M.8),
with agreement before the cutoff. No candidate evolution or variation formula
is supplied as an extra assumption. -/
theorem actual_sharp_cutoff_variation (C K : ℝ → Mat) (D : Mat) (γ M_C M_K τ : ℝ)
    (hγ : 0<γ) (hM_C : 0≤M_C) (hM_K : 0≤M_K) (hτ : 0≤τ)
    (hC : ContinuousOn C (Ici 0)) (hK : Continuous K)
    (hCb : ∀ t>0,‖C t‖≤M_C*Real.exp (-γ*t)) (hKb : ∀ t>0,‖K t‖≤M_K)
    (hdet : ∀ z,0<z.re → (vectorLaplace C z).det≠0)
    (hKsym : ∀ z,0<z.re → vectorLaplace K z = (vectorLaplace C z)⁻¹-z • (1:Mat)+D) :
    ∃ Cτ : ℝ → Mat, ContinuousOn Cτ (Ici 0) ∧ Cτ 0=1 ∧
      (∀ t≥0,Cτ t=1+forwardMatrix (cutoffIntegratedKernel K D τ) Cτ t) ∧
      (∀ t≥0, Cτ t=C t+forwardMatrix (forwardMatrix C (discardedKernel K τ)) Cτ t) ∧
      ∀ t∈Icc (0:ℝ) τ,Cτ t=C t := by
  obtain ⟨Cτ,hc,hc0,heq,hg⟩ := sharp_cutoff_integrated_solution K D τ M_K hτ hM_K hK hKb
  let Q := (Fintype.card I:ℝ)*(‖D‖+τ*M_K)
  let Kτ := sharpCutoffKernel K τ
  let E := discardedKernel K τ
  let V := forwardMatrix (forwardMatrix C E) Cτ
  let res := fun t => Cτ t-C t-V t
  have hFc := cutoff_forward_error_continuous C K τ hτ hC hK
  have hres : ContinuousOn res (Ici 0) := (hc.sub hC).sub (forward_cont_both _ _ hFc hc)
  have hi (z : ℂ) (hz : 0<z.re) (hQ : Q<z.re) :
      IntegrableOn (cutoffWeight z Cτ) (Ioi 0) ∧
      IntegrableOn (cutoffWeight z C) (Ioi 0) ∧
      IntegrableOn (cutoffWeight z K) (Ioi 0) ∧
      IntegrableOn (cutoffWeight z Kτ) (Ioi 0) ∧
      IntegrableOn (cutoffWeight z E) (Ioi 0) := by
    have hCτ := cutoff_weight_integrable ((hc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
      (γ := -Q) (fun t ht => by simpa only [neg_neg] using hg t ht.le) z (by linarith)
    have hCI := cutoff_weight_integrable ((hC.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
      hCb z (add_pos hγ hz)
    have hKI := cutoff_weight_integrable hK.aestronglyMeasurable (γ := 0)
      (fun t ht => by simpa using hKb t ht) z (by simpa using hz)
    have hKτI := cutoff_weight_bound K hK τ M_K hM_K hKb z hz
    have hEI : IntegrableOn (cutoffWeight z E) (Ioi 0) := by
      have i : IntegrableOn (fun t => cutoffWeight z K t-cutoffWeight z Kτ t) (Ioi 0) :=
        hKI.sub hKτI
      apply i.congr_fun ?_ measurableSet_Ioi
      intro t _
      change Complex.exp (-z*(t:ℂ)) • K t - Complex.exp (-z*(t:ℂ)) • Kτ t =
        Complex.exp (-z*(t:ℂ)) • (K t-Kτ t)
      rw [smul_sub]
    exact ⟨hCτ,hCI,hKI,hKτI,hEI⟩
  have hresInt (z : ℂ) (hz : 0<z.re) (hQ : Q<z.re) :
      IntegrableOn (cutoffWeight z res) (Ioi 0) := by
    obtain ⟨hCτ,hCI,hKI,hKτI,hEI⟩ := hi z hz hQ
    have hVI := cutoff_forward_int _ _ z (cutoff_forward_int _ _ z hCI hEI) hCτ
    have i : IntegrableOn (fun t => cutoffWeight z Cτ t-cutoffWeight z C t-cutoffWeight z V t) (Ioi 0) :=
      (hCτ.sub hCI).sub hVI
    apply i.congr_fun ?_ measurableSet_Ioi
    intro t _
    change Complex.exp (-z*(t:ℂ)) • Cτ t - Complex.exp (-z*(t:ℂ)) • C t -
       Complex.exp (-z*(t:ℂ)) • V t =
       Complex.exp (-z*(t:ℂ)) • (Cτ t-C t-V t)
    rw [smul_sub,smul_sub]
  have heq0 (z : ℂ) (hz : 0<z.re) (hQ : Q<z.re) : vectorLaplace res z=0 := by
    obtain ⟨hCτ,hCI,hKI,hKτI,hEI⟩ := hi z hz hQ
    have hfwdI := cutoff_forward_int _ _ z hCI hEI
    have hVI := cutoff_forward_int _ _ z hfwdI hCτ
    let G := vectorLaplace C z
    let H := vectorLaplace Cτ z
    let J := vectorLaplace E z
    have hJ : J = vectorLaplace K z-vectorLaplace Kτ z :=
      vectorLaplace_sub_cutoff K Kτ z hKI hKτI
    have hInv : (z • (1:Mat)-D+vectorLaplace Kτ z)*H=1 :=
      resolvent_of_integrated_equation K Cτ D τ M_K Q hτ hM_K hK hKb hc hg heq z hz hQ
    have hV := actual_laplace_forward (forwardMatrix C E) Cτ z hfwdI hCτ
    rw [actual_laplace_forward C E z hCI hEI] at hV
    have he' : (G⁻¹-J)*H=1 := by
      rw [hJ,hKsym z hz]
      have hAlg : G⁻¹-((G⁻¹-z • (1:Mat)+D)-vectorLaplace Kτ z)=
          z • (1:Mat)-D+vectorLaplace Kτ z := by abel
      rw [hAlg]
      exact hInv
    have hR := congrArg (fun A : Mat => G*A) he'
    change G*((G⁻¹-J)*H)=G*1 at hR
    rw [←mul_assoc,mul_sub,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet z hz)),
      sub_mul,one_mul,mul_one] at hR
    have i : IntegrableOn (fun t => cutoffWeight z Cτ t-cutoffWeight z C t) (Ioi 0) :=
      hCτ.sub hCI
    have iSub : IntegrableOn (cutoffWeight z (fun t => Cτ t-C t)) (Ioi 0) := by
      apply i.congr_fun ?_ measurableSet_Ioi
      intro t _
      change Complex.exp (-z*(t:ℂ)) • Cτ t - Complex.exp (-z*(t:ℂ)) • C t =
        Complex.exp (-z*(t:ℂ)) • (Cτ t-C t)
      rw [smul_sub]
    change vectorLaplace (fun t => (Cτ t-C t)-V t) z=0
    rw [vectorLaplace_sub_cutoff _ _ z iSub hVI,
      vectorLaplace_sub_cutoff _ _ z hCτ hCI]
    change H-G-vectorLaplace (forwardMatrix (forwardMatrix C E) Cτ) z=0
    change vectorLaplace (forwardMatrix (forwardMatrix C E) Cτ) z=(G*J)*H at hV
    rw [hV]
    have hR' : H-G-(G*J)*H=H-(G*J)*H-G := by abel
    rw [hR',hR,sub_self]
  let δ := max 1 (Q+1)
  have hδ : 0<δ := zero_lt_one.trans_le (le_max_left _ _)
  have hδQ : Q<δ := (show Q<Q+1 by linarith).trans_le (le_max_right _ _)
  have hδI : IntegrableOn (fun t : ℝ => Complex.exp (-(δ:ℂ)*(t:ℂ)) • res t) (Ioi 0) :=
    hresInt (δ:ℂ) (by simpa) (by simpa)
  have hen : ∀ t>0,res t=0 := laplace_unique_positive_time res δ hδI
    (hres.mono Ioi_subset_Ici_self) (fun y =>
      heq0 _ (by simpa [Complex.add_re] using hδ) (by simpa [Complex.add_re] using hδQ))
  have heq₀ : EqOn res (fun _ => (0:Mat)) (Ici 0) :=
    (show EqOn res (fun _ => (0:Mat)) (Ioi 0) from fun t ht => hen t ht).of_subset_closure
      hres continuousOn_const Ioi_subset_Ici_self (by rw [closure_Ioi])
  have hvar (t : ℝ) (ht : 0≤t) :
      Cτ t=C t+forwardMatrix (forwardMatrix C (discardedKernel K τ)) Cτ t := by
    have H := heq₀ ht
    change Cτ t-C t-V t=0 at H
    change Cτ t=C t+V t
    apply sub_eq_zero.mp
    convert H using 1 <;> abel
  exact ⟨Cτ,hc,hc0,heq,hvar,exact_cutoff_before_agreement_at_variation C Cτ K τ hτ hvar⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I

/-- Construct the actual sharp-cutoff evolution for the paper's compressed
response and exact memory kernel, and derive (M.8) in its noncommuting order. -/
theorem observed_memory_sharp_cutoff_variation (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hcontU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hcU : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (C : ℕ → ℝ → Mat) (M : ℕ → ℝ) (γ γ₀ b : ℝ)
    (hM : ∀ k,0≤M k) (hγ₀ : 0<γ₀) (hgap : γ₀<γ) (hb : γ₀<b)
    (hC0 : ∀ t i j, C 0 t i j=compressedEntry U J i j t)
    (hcont : ∀ k≤6,∀ i j,ContinuousOn (fun t => C k t i j) (Ici 0))
    (hd : ∀ k<6,∀ i j t,0<t → HasDerivAt (fun s => C k s i j) (C (k+1) t i j) t)
    (hdec : ∀ k≤6,∀ i j t,0<t → ‖C k t i j‖≤M k*Real.exp (-γ*t)) :
    ∃ (P : Finset ℂ) (η : ℝ) (R : P → ℂ → Mat) (Kf K : ℝ → Mat), 0<η ∧
      (∀ z,z∈P ↔ z.re=0 ∧ (actualG U J z).det=0) ∧
      (∀ p : P, (R p 0).PosSemidef ∧
        Set.range (R p 0).mulVec = {u | (actualG U J p.val).mulVec u=0}) ∧
      Continuous Kf ∧ Continuous K ∧
      (∀ t,K t = purePoleTerms P (fun p => R p 0) t+Kf t) ∧
      (∃ E₀≥0,∀ t>0,‖Kf t‖≤E₀*Real.exp ((-η/2)*t)) ∧
      (∀ z,0<z.re → vectorLaplace K z = (actualG U J z)⁻¹-z • (1:Mat)+C 1 0) ∧
      (C 0 0=1) ∧ (∀ t≥0,C 1 t=C 1 0*C 0 t-forwardMatrix K (C 0) t) ∧
      ∀ τ≥0, ∃ Cτ : ℝ → Mat, ContinuousOn Cτ (Ici 0) ∧ Cτ 0=1 ∧
        (∀ t≥0,Cτ t=1+forwardMatrix (cutoffIntegratedKernel K (C 1 0) τ) Cτ t) ∧
        (∀ t≥0,Cτ t=C 0 t+forwardMatrix (forwardMatrix (C 0) (discardedKernel K τ)) Cτ t) ∧
        ∀ t∈Icc (0:ℝ) τ,Cτ t=C 0 t := by
  obtain ⟨P,η,R,T,V,Kf,K,hη,hP,hPSD,hFc,hKc,hFdef,hKdef,⟨A,hA,hKb⟩,hSym,hC0',hCeq⟩ :=
    actual_memory_volterra U J hcontU hcU hu h0 C M γ γ₀ b hM hγ₀ hgap hb hC0 hcont hd hdec
  have hc : ContinuousOn (C 0) (Ici 0) :=
    continuousOn_pi.mpr (fun i => continuousOn_pi.mpr (hcont 0 (by decide) i))
  have hcb (t : ℝ) (ht : 0<t) : ‖C 0 t‖≤M 0*Real.exp (-γ*t) :=
    (Matrix.norm_le_iff (mul_nonneg (hM 0) (Real.exp_nonneg _))).mpr
      (fun i j => hdec 0 (by decide) i j t ht)
  let M_K := (∑ p : P,‖R p 0‖)+A
  have hMK : 0≤M_K := add_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hA
  have hkb (t : ℝ) (ht : 0<t) : ‖K t‖≤M_K := by
    have hMode : ‖purePoleTerms P (fun p => R p 0) t‖≤∑ p : P,‖R p 0‖ := by
      simpa [purePoleTerms,norm_smul,Complex.norm_exp,Complex.mul_re,
        show ∀ p : P,p.val.re=0 from fun p => ((hP p.val).mp p.property).1] using
        (norm_sum_le Finset.univ (fun p : P => Complex.exp (p.val*(t:ℂ)) • R p 0))
    rw [hKdef]
    exact (norm_add_le _ _).trans
      (add_le_add hMode ((hKb t ht).trans
        ((mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith)) hA).trans_eq (mul_one _))))
  have hγ : 0<γ := hγ₀.trans hgap
  have hGL (z : ℂ) (hz : 0<z.re) : vectorLaplace (C 0) z=actualG U J z := by
    have hi := cutoff_weight_integrable
      ((hc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) hcb z (add_pos hγ hz)
    ext i j
    let F : Mat →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : I => ℂ) j).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : I => I → ℂ) i)
    have hh := F.integral_comp_comm hi
    change (∫ t : ℝ in Ioi 0, F (cutoffWeight z (C 0) t)) =
      F (∫ t : ℝ in Ioi 0,cutoffWeight z (C 0) t) at hh
    change (∫ t : ℝ in Ioi 0, cutoffWeight z (C 0) t) i j =
      laplace (compressedEntry U J i j) z
    rw [show (∫ t : ℝ in Ioi 0,cutoffWeight z (C 0) t) i j =
      F (∫ t : ℝ in Ioi 0,cutoffWeight z (C 0) t) by rfl, ←hh]
    change laplace (fun t => C 0 t i j) z=laplace (compressedEntry U J i j) z
    simp_rw [hC0]
  refine ⟨P,η,R,Kf,K,hη,hP,hPSD,hFc,hKc,hKdef,⟨A,hA,hKb⟩,hSym,hC0',hCeq,?_⟩
  intro τ ht
  refine actual_sharp_cutoff_variation (C 0) K (C 1 0) γ (M 0) M_K τ hγ (hM 0) hMK ht
    hc hKc hcb hkb ?_ ?_
  · intro z hz
    rw [hGL z hz]
    exact actualG_right_invertible U J hcontU hcU hu h0 z hz
  · intro z hz
    rw [hGL z hz]
    exact hSym z hz

#print axioms observed_memory_sharp_cutoff_variation
end MZResidue
