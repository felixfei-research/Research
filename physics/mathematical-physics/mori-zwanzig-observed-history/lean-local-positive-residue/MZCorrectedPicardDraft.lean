import MZCutoffFastTailDraft
import Mathlib.Analysis.Normed.Group.FunctionSeries

open Set MeasureTheory Filter
open scoped Topology BigOperators Matrix.Norms.Elementwise ComplexOrder
namespace MZResidue.Corrected
set_option maxHeartbeats 1000000

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℂ

noncomputable def picardTerm (B C : ℝ → Mat) : ℕ → ℝ → Mat
  | 0 => C
  | n+1 => forwardMatrix B (picardTerm B C n)

private theorem continuousForwardGlob {B C : ℝ → Mat} (hB : Continuous B) (hC : Continuous C) :
    Continuous (forwardMatrix B C) := by
  have ho : Continuous (Function.uncurry (fun t s : ℝ => B s*C (t-s))) :=
    (hB.comp continuous_snd).mul (hC.comp (continuous_fst.sub continuous_snd))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous ho continuous_id

theorem picardTerm_continuous {B C : ℝ → Mat} (hB : Continuous B) (hC : Continuous C) (n : ℕ) :
    Continuous (picardTerm B C n) := by
  induction n with
  | zero => exact hC
  | succ n hn => exact continuousForwardGlob hB hn

private noncomputable def picardMajor (M₀ q : ℝ) (n : Nat) (t : ℝ) :=
  M₀ * ((q*t)^n/(n.factorial:ℝ))

private theorem picardMajor_integral (M₀ q t : ℝ) (n : ℕ) :
    (∫ s : ℝ in 0..t, q*picardMajor M₀ q n (t-s)) =
      picardMajor M₀ q (n+1) t := by
  change (∫ s : ℝ in 0..t,(fun u : ℝ => q*picardMajor M₀ q n u) (t-s)) = _
  rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ => q*picardMajor M₀ q n u) t]
  simp only [sub_self,sub_zero,picardMajor,mul_pow]
  have e (u : ℝ) : q * (M₀ * (q^n*u^n/(n.factorial:ℝ))) =
      (q*M₀*q^n/(n.factorial:ℝ))*u^n := by ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul,integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero n),sub_zero,Nat.factorial_succ,Nat.cast_mul,
    Nat.cast_succ,pow_succ']
  have hne : (n.factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hn : (n:ℝ)+1≠0 := by positivity
  field_simp

theorem picardTerm_factorial {B C : ℝ → Mat} (hB : Continuous B) (hC : Continuous C) (M M₀ : ℝ) (hM : 0≤M) (hM₀ : 0≤M₀) (hC₀ : ∀ t≥0, ‖C t‖≤M₀)
    (hb : ∀ t≥0,‖B t‖≤M) (n : ℕ) (t : ℝ) (ht : 0≤t) :
    ‖picardTerm B C n t‖≤picardMajor M₀ ((Fintype.card I:ℝ)*M) n t := by
  let q := (Fintype.card I:ℝ)*M
  have hq : 0≤q := by positivity
  induction n generalizing t with
  | zero => simpa [picardTerm,picardMajor] using hC₀ t ht
  | succ n ih =>
    show ‖∫ s : ℝ in 0..t,B s*picardTerm B C n (t-s)‖ ≤ _
    calc
      _ ≤ ∫ s : ℝ in 0..t, ‖B s*picardTerm B C n (t-s)‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht
      _ ≤ ∫ s : ℝ in 0..t, q*picardMajor M₀ q n (t-s) := by
        apply intervalIntegral.integral_mono_on ht
        · exact ((hB.mul ((picardTerm_continuous hB hC n).comp (continuous_const.sub continuous_id))).norm).intervalIntegrable _ _
        · exact (show Continuous (fun s : ℝ => q*picardMajor M₀ q n (t-s)) by
            unfold picardMajor
            fun_prop).intervalIntegrable _ _
        · intro s hs
          have u := sub_nonneg.mpr hs.2
          have hj := ih (t-s) u
          calc
            _ ≤ (Fintype.card I:ℝ)*(‖B s‖*‖picardTerm B C n (t-s)‖) := mat_norm_mul_dim _ _
            _ ≤ (Fintype.card I:ℝ)*(M*picardMajor M₀ q n (t-s)) := by
              gcongr
              exact hb s hs.1
            _ = _ := by dsimp [q]; ring
      _ = _ := picardMajor_integral M₀ q t n

noncomputable def picardResponse (B C : ℝ → Mat) (t : ℝ) : Mat :=
  ∑' n : ℕ,picardTerm B C n t

private theorem summable_picardMajor (M₀ q t : ℝ) :
    Summable (fun n => picardMajor M₀ q n t) :=
  (Real.summable_pow_div_factorial (q*t)).mul_left M₀

theorem picardResponse_cont_on {B C : ℝ → Mat} (hB : Continuous B) (hC : Continuous C) (M M₀ : ℝ) (hM : 0≤M) (hM₀ : 0≤M₀) (hC₀ : ∀ t≥0, ‖C t‖≤M₀)
    (hb : ∀ t≥0,‖B t‖≤M) : ContinuousOn (picardResponse B C) (Ici 0) := by
  let q := (Fintype.card I:ℝ)*M
  have hq : 0≤q := by positivity
  have hL (a : ℝ) : ContinuousOn (picardResponse B C) (Icc 0 a) := by
    apply continuousOn_tsum (fun n => (picardTerm_continuous hB hC n).continuousOn)
      (summable_picardMajor M₀ q a)
    intro n t ht
    apply (picardTerm_factorial hB hC M M₀ hM hM₀ hC₀ hb n t ht.1).trans
    unfold picardMajor
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg hq ht.1) (mul_le_mul_of_nonneg_left ht.2 hq) n)
      (by positivity)) hM₀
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

private theorem picardTerm_norm_summable {B C : ℝ → Mat} (hB : Continuous B) (hC : Continuous C) (M M₀ : ℝ) (hM : 0≤M) (hM₀ : 0≤M₀) (hC₀ : ∀ t≥0, ‖C t‖≤M₀)
    (hb : ∀ t≥0,‖B t‖≤M) (t : ℝ) (ht : 0≤t) :
    Summable (fun n => ‖picardTerm B C n t‖) :=
  (summable_picardMajor M₀ ((Fintype.card I:ℝ)*M) t).of_nonneg_of_le
    (fun n => norm_nonneg _) (fun n => picardTerm_factorial hB hC M M₀ hM hM₀ hC₀ hb n t ht)

private theorem picardSummable {B C : ℝ → Mat} (hB : Continuous B) (hC : Continuous C) (M M₀ : ℝ) (hM : 0≤M) (hM₀ : 0≤M₀) (hC₀ : ∀ t≥0, ‖C t‖≤M₀)
    (hb : ∀ t≥0,‖B t‖≤M) (t : ℝ) (ht : 0≤t) : Summable (fun n => picardTerm B C n t) :=
  (picardTerm_norm_summable hB hC M M₀ hM hM₀ hC₀ hb t ht).of_norm

theorem picardResponse_global_bound {B C : ℝ → Mat} (hB : Continuous B) (hC : Continuous C) (M M₀ : ℝ) (hM : 0≤M) (hM₀ : 0≤M₀) (hC₀ : ∀ t≥0, ‖C t‖≤M₀)
    (hb : ∀ t≥0,‖B t‖≤M) (t : ℝ) (ht : 0≤t) :
    ‖picardResponse B C t‖≤M₀*Real.exp (((Fintype.card I:ℝ)*M)*t) := by
  let q := (Fintype.card I:ℝ)*M
  unfold picardResponse
  calc
    _ ≤ ∑' n, ‖picardTerm B C n t‖ := norm_tsum_le_tsum_norm (picardTerm_norm_summable hB hC M M₀ hM hM₀ hC₀ hb t ht)
    _ ≤ ∑' n, picardMajor M₀ q n t :=
      Summable.tsum_le_tsum (fun n => picardTerm_factorial hB hC M M₀ hM hM₀ hC₀ hb n t ht)
        (picardTerm_norm_summable hB hC M M₀ hM hM₀ hC₀ hb t ht) (summable_picardMajor M₀ q t)
    _ = _ := by
      simp only [picardMajor,tsum_mul_left,Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div,q]

theorem picardResponse_integrated_equation {B C : ℝ → Mat} (hB : Continuous B) (hC : Continuous C) (M M₀ : ℝ) (hM : 0≤M) (hM₀ : 0≤M₀) (hC₀ : ∀ t≥0, ‖C t‖≤M₀)
    (hb : ∀ t≥0,‖B t‖≤M) (t : ℝ) (ht : 0≤t) :
    picardResponse B C t=C t+forwardMatrix B (picardResponse B C) t := by
  let q := (Fintype.card I:ℝ)*M
  have hq : 0≤q := by positivity
  let g := fun n s => B s*picardTerm B C n (t-s)
  let μ : Measure ℝ := volume.restrict (Ioc 0 t)
  have hgc (n : ℕ) : Continuous (g n) :=
    hB.mul ((picardTerm_continuous hB hC n).comp (continuous_const.sub continuous_id))
  have idg (n : ℕ) : Integrable (g n) μ :=
    (hgc n).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hdom (n : ℕ) (s : ℝ) (hs : s∈Ioc 0 t) :
      ‖g n s‖≤q*picardMajor M₀ q n t := by
    have hns : 0≤t-s := sub_nonneg.mpr hs.2
    have ht' : t-s≤t := sub_le_self _ hs.1.le
    have hj : picardMajor M₀ q n (t-s) ≤ picardMajor M₀ q n t := by
      unfold picardMajor
      gcongr
    have hTerm := (picardTerm_factorial hB hC M M₀ hM hM₀ hC₀ hb n (t-s) hns).trans hj
    calc
      _ ≤ (Fintype.card I:ℝ)*(‖B s‖*‖picardTerm B C n (t-s)‖) := mat_norm_mul_dim _ _
      _ ≤ (Fintype.card I:ℝ)*(M*picardMajor M₀ q n t) := by
        gcongr
        exact hb s hs.1.le
      _ = _ := by dsimp [q]; ring
  have hSum : Summable (fun n => ∫ s : ℝ, ‖g n s‖ ∂μ) := by
    have hComm (n : ℕ) : (∫ s : ℝ, ‖g n s‖ ∂μ) ≤ (t*q)*picardMajor M₀ q n t := by
      change (∫ s : ℝ in Ioc 0 t, ‖g n s‖) ≤ _
      calc
        _ ≤ ∫ s : ℝ in Ioc 0 t,q*picardMajor M₀ q n t := by
          apply setIntegral_mono_on (idg n).norm
            (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc
          exact hdom n
        _ = _ := by simp [Real.volume_Ioc,ht, mul_comm t, mul_assoc, mul_left_comm]
    exact ((summable_picardMajor M₀ q t).mul_left (t*q)).of_nonneg_of_le
      (fun n => integral_nonneg fun _ => norm_nonneg _) hComm
  have hi : (∫ s : ℝ, (∑' n, g n s) ∂μ) = ∑' n, (∫ s : ℝ, g n s ∂μ) :=
    (integral_tsum_of_summable_integral_norm idg hSum).symm
  have htIntegral : forwardMatrix B (picardResponse B C) t = ∑' n, picardTerm B C (n+1) t := by
    unfold forwardMatrix
    rw [intervalIntegral.integral_of_le ht]
    calc
      _ = ∫ s : ℝ, (∑' n, g n s) ∂μ := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro s hs
        have hg := (leftMulCLM (B s)).map_tsum
          (picardSummable hB hC M M₀ hM hM₀ hC₀ hb (t-s) (sub_nonneg.mpr hs.2))
        simpa only [g,leftMulCLM_apply,picardResponse] using hg
      _ = _ := hi
      _ = _ := by
        congr 1
        funext n
        change (∫ s in Ioc 0 t, B s*picardTerm B C n (t-s)) =
          ∫ s in (0:ℝ)..t,B s*picardTerm B C n (t-s)
        exact (intervalIntegral.integral_of_le ht).symm
  rw [htIntegral]
  exact (picardSummable hB hC M M₀ hM hM₀ hC₀ hb t ht).tsum_eq_zero_add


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

private theorem fast_discarded_decay {K : ℝ → Mat} {τ a A : ℝ} (hτ : 0≤τ) (ha : 0<a)
    (hA : 0≤A) (hK : ∀ u>0,‖K u‖≤A*Real.exp (-(2*a)*u))
    (u : ℝ) : ‖discardedKernel K τ u‖≤A*Real.exp (-a*u)*Real.exp (-a*τ) := by
  by_cases hu : u≤τ
  · unfold discardedKernel sharpCutoffKernel
    rw [indicator_of_mem (show u∈Iic τ from hu),sub_self,norm_zero]
    positivity
  · have hlt := lt_of_not_ge hu
    unfold discardedKernel sharpCutoffKernel
    rw [indicator_of_notMem (show u∉Iic τ from hu),sub_zero]
    refine (hK u (hτ.trans_lt hlt)).trans ?_
    rw [mul_assoc,←Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hA

private theorem fast_left_forward_decay {C K : ℝ → Mat} {τ a M A u : ℝ}
    (hτ : 0≤τ) (ha : 0<a) (hM : 0≤M) (hA : 0≤A) (hu : 0≤u)
    (hCb : ∀ t>0,‖C t‖≤M*Real.exp (-a*t))
    (hKb : ∀ t>0,‖K t‖≤A*Real.exp (-(2*a)*t)) :
    ‖forwardMatrix C (discardedKernel K τ) u‖≤
      (Fintype.card I:ℝ)*M*A*(2/a)*Real.exp (-(a/2)*u)*Real.exp (-a*τ) := by
  let W := (Fintype.card I:ℝ)*M*A
  have hW : 0≤W := by positivity
  have hP (s : ℝ) (hs : s∈Ioc (0:ℝ) u) :
      ‖C s*discardedKernel K τ (u-s)‖≤W*Real.exp (-a*u)*Real.exp (-a*τ) := by
    calc
      _ ≤ (Fintype.card I:ℝ)*(‖C s‖*‖discardedKernel K τ (u-s)‖) := mat_norm_mul_dim _ _
      _ ≤ (Fintype.card I:ℝ)*((M*Real.exp (-a*s))*
          (A*Real.exp (-a*(u-s))*Real.exp (-a*τ))) := by
        gcongr
        exacts [hCb s hs.1,fast_discarded_decay hτ ha hA hKb (u-s)]
      _ = _ := by
        rw [show -a*u=(-a*s)+(-a*(u-s)) by ring, Real.exp_add]
        dsimp [W]; ring
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := u) (f := fun s => C s*discardedKernel K τ (u-s))
    (C := W*Real.exp (-a*u)*Real.exp (-a*τ))
    (fun s hs => by rw [uIoc_of_le hu] at hs; exact hP s hs)
  have he : u≤(2/a)*Real.exp ((a/2)*u) := by
    have hh : (a/2)*u≤Real.exp ((a/2)*u) := by
      simpa using Real.pow_div_factorial_le_exp ((a/2)*u) (by positivity) 1
    have ha' : 0<a/2 := by positivity
    have h := (div_le_div_of_nonneg_right hh ha'.le)
    calc
      _ = ((a/2)*u)/(a/2) := by field_simp
      _ ≤ _ := h
      _ = _ := by ring
  unfold forwardMatrix
  simp only [sub_zero,abs_of_nonneg hu] at h
  refine h.trans ?_
  calc
    _ ≤ (W*Real.exp (-a*u)*Real.exp (-a*τ))*((2/a)*Real.exp ((a/2)*u)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by
      have hn : Real.exp (-a*u)*Real.exp ((a/2)*u)=Real.exp (-(a/2)*u) := by
        rw [←Real.exp_add]; congr 1; ring
      calc
        _ = W*(2/a)*(Real.exp (-a*u)*Real.exp ((a/2)*u))*Real.exp (-a*τ) := by ring
        _ = _ := by rw [hn]


variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I
theorem observed_pole_preserving_cutoff_convergence (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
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
      (∃ (a B T W q : ℝ),0<a ∧ 0≤B ∧ 0≤T ∧ 0≤W ∧ 0≤q ∧
        ∃ X : ℝ → ℝ → Mat, ∀ τ≥0,
          ContinuousOn (X τ) (Ici 0) ∧ X τ 0=1 ∧
          (∀ t≥0,‖X τ t‖≤W*Real.exp (q*t)) ∧
          (∀ t≥0,X τ t=C 0 t+forwardMatrix
            (forwardMatrix (C 0) (fun s => K s -
              (purePoleTerms P (fun p => R p 0) s + sharpCutoffKernel Kf τ s))) (X τ) t) ∧
          (∀ t∈Icc (0:ℝ) τ,X τ t=C 0 t) ∧
          (T≤τ → ∀ t≥0,‖X τ t-C 0 t‖≤B*Real.exp (-a*τ))) := by
  classical
  obtain ⟨P,η,R,Kf,K,hη,hP,hPSD,hKf,hK,hmode,⟨A,hA,hKb⟩,hSym,hC0',hCeq,hExist⟩ :=
    observed_memory_sharp_cutoff_variation U J hcontU hcU hu h0 C M γ γ₀ b
      hM hγ₀ hgap hb hC0 hcont hd hdec
  refine ⟨P,η,R,Kf,K,hη,hP,hPSD,hKf,hK,hmode,⟨A,hA,hKb⟩,hSym,hC0',hCeq,?_⟩
  let a := min γ (η/4)
  have ha : 0<a := lt_min (hγ₀.trans hgap) (by linarith)
  have haγ : a≤γ := min_le_left _ _
  have haη : 2*a≤η/2 := by have H : a≤η/4 := min_le_right _ _; linarith
  let MC := M 0+‖(1:Mat)‖
  have hMC : 0≤MC := add_nonneg (hM 0) (norm_nonneg _)
  have hCbound (t : ℝ) (ht : 0≤t) : ‖C 0 t‖≤MC*Real.exp (-a*t) := by
    by_cases hz : t=0
    · subst t
      rw [hC0',mul_zero,Real.exp_zero,mul_one]
      exact le_add_of_nonneg_left (hM 0)
    · have hp : 0<t := lt_of_le_of_ne ht (Ne.symm hz)
      have hB : ‖C 0 t‖≤M 0*Real.exp (-γ*t) :=
        (Matrix.norm_le_iff (mul_nonneg (hM 0) (Real.exp_nonneg _))).mpr
          (fun i j => hdec 0 (by decide) i j t hp)
      exact hB.trans (mul_le_mul (le_add_of_nonneg_right (norm_nonneg (1:Mat)))
        (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr haγ) ht]))
        (Real.exp_nonneg _) hMC)
  have hFast (t : ℝ) (ht : 0<t) : ‖Kf t‖≤A*Real.exp (-(2*a)*t) := by
    exact (hKb t ht).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by nlinarith [mul_nonneg (sub_nonneg.mpr haη) ht.le])) hA)
  have hCmat : ContinuousOn (C 0) (Ici 0) :=
    continuousOn_pi.mpr (fun i => continuousOn_pi.mpr (hcont 0 (by decide) i))
  let Ce := fun t => C 0 (max 0 t)
  let L := fun τ t => forwardMatrix (C 0) (discardedKernel Kf τ) (max 0 t)
  let X := fun τ => picardResponse (L τ) Ce
  let N := (Fintype.card I:ℝ)*MC*A*(2/a)
  have hN : 0≤N := by positivity
  have hCe : Continuous Ce :=
    hCmat.comp_continuous (continuous_const.max continuous_id) (fun t => le_max_left 0 t)
  have hCeB : ∀ t≥0, ‖Ce t‖≤MC := by
    intro t ht
    change ‖C 0 (max 0 t)‖≤MC
    rw [max_eq_right ht]
    exact (hCbound t ht).trans (mul_le_of_le_one_right hMC
      (Real.exp_le_one_iff.mpr (by nlinarith)))
  let Q := (Fintype.card I:ℝ)^2*MC*A*(4/a^2)
  have hQ : 0≤Q := by positivity
  have hLim : Tendsto (fun τ : ℝ => Q*Real.exp (-a*τ)) atTop (𝓝 0) := by
    have H := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_const_mul_atTop_of_pos ha).2 tendsto_id)
    simpa [Function.comp_def,neg_mul] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => Q) atTop (𝓝 Q)).mul H
  obtain ⟨T,hSmall⟩ : ∃ T : ℝ,∀ τ≥T, Q*Real.exp (-a*τ)<1/2 :=
    eventually_atTop.mp (hLim.eventually_lt_const (by norm_num : (0:ℝ)<1/2))
  refine ⟨a,2*MC*Q,max T 0,MC,(Fintype.card I:ℝ)*N,ha,by positivity,le_max_right _ _,hMC,by positivity,X,?_⟩
  intro τ hτ0
  have hL : Continuous (L τ) :=
    (cutoff_forward_error_continuous (C 0) Kf τ hτ0 hCmat hKf).comp_continuous
      (continuous_const.max continuous_id) (fun t => le_max_left 0 t)
  have hLB : ∀ t≥0, ‖L τ t‖≤N := by
    intro t ht
    change ‖forwardMatrix (C 0) (discardedKernel Kf τ) (max 0 t)‖≤N
    rw [max_eq_right ht]
    refine (fast_left_forward_decay hτ0 ha hMC hA ht
      (fun t ht => hCbound t ht.le) hFast).trans ?_
    exact (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (by nlinarith))).trans
      (mul_le_of_le_one_right hN (Real.exp_le_one_iff.mpr (by nlinarith)))
  have hcτ : ContinuousOn (X τ) (Ici 0) :=
    picardResponse_cont_on hL hCe N MC hN hMC hCeB hLB
  have hv (t : ℝ) (ht : 0≤t) :
      X τ t=C 0 t+forwardMatrix (forwardMatrix (C 0) (discardedKernel Kf τ)) (X τ) t := by
    have hp := picardResponse_integrated_equation hL hCe N MC hN hMC hCeB hLB t ht
    change X τ t=Ce t+forwardMatrix (L τ) (X τ) t at hp
    rw [show Ce t = C 0 t by simp [Ce,max_eq_right ht]] at hp
    rw [hp]
    congr 1
    unfold forwardMatrix
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht] at hs
    simp [L,max_eq_right hs.1,forwardMatrix]
  have hdiff : (fun s => K s - (purePoleTerms P (fun p => R p 0) s +
      sharpCutoffKernel Kf τ s)) = discardedKernel Kf τ := by
    funext s
    rw [hmode s]
    unfold discardedKernel
    abel
  have hinit : X τ 0=1 := by rw [hv 0 le_rfl, hC0']; simp [forwardMatrix]
  refine ⟨hcτ,hinit,picardResponse_global_bound hL hCe N MC hN hMC hCeB hLB,?_,exact_cutoff_before_agreement_at_variation
    (C 0) (X τ) Kf τ hτ0 hv,?_⟩
  · intro t ht
    simpa only [hdiff] using hv t ht
  intro hτ t ht
  have hQsmall := hSmall τ ((le_max_left _ _).trans hτ)
  let q := Q*Real.exp (-a*τ)
  have hb : ‖X τ t-C 0 t‖≤MC*q/(1-q) :=
    actual_fast_tail_uniform_bound hτ0 ha hMC hA hCbound hFast hcτ hv (by linarith) t ht
  refine hb.trans ?_
  have hq₀ : 0≤q := by positivity
  have hden : 0<1-q := by linarith
  calc
    _ ≤ 2*(MC*q) := (div_le_iff₀ hden).mpr (by
      have hh : 0≤(MC*q)*(1-2*q) := mul_nonneg (mul_nonneg hMC hq₀) (by linarith)
      nlinarith)
    _ = _ := by dsimp [q]; ring


#print axioms picardResponse_integrated_equation
#print axioms observed_pole_preserving_cutoff_convergence
end MZResidue.Corrected
