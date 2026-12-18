import MZCorrectedIntegratedDraft

open Set Filter MeasureTheory
open scoped Topology BigOperators Matrix.Norms.Elementwise ComplexOrder Interval
namespace MZResidue.Weighted
set_option maxHeartbeats 1200000
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℂ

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

private theorem exact_prefix_integral_split (K : ℝ → Mat) (hK : Continuous K)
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
  rw [exact_prefix_integral_split K hK τ t hτ ht]

private theorem integral_iterateWeight (q N t : ℝ) (n : ℕ) :
    (∫ s : ℝ in 0..t, q*(N*((q*(t-s))^n/(n.factorial:ℝ)))) =
      N*((q*t)^(n+1)/((n+1).factorial:ℝ)) := by
  rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ => q*(N*((q*u)^n/(n.factorial:ℝ)))) t]
  simp only [sub_self,sub_zero,mul_pow]
  have e (u : ℝ) : q * (N * (q^n*u^n/(n.factorial:ℝ))) =
      (q*N*q^n/(n.factorial:ℝ))*u^n := by ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul,integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero n),sub_zero,Nat.factorial_succ,Nat.cast_mul,
    Nat.cast_succ,pow_succ']
  have hne : (n.factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hn : (n:ℝ)+1≠0 := by positivity
  field_simp

private theorem local_supremum_integrated {B C X : ℝ → Mat} (hB : Continuous B)
    (hC : ContinuousOn C (Ici 0)) (hX : ContinuousOn X (Ici 0))
    (h_eqC : ∀ t≥0, C t=1+forwardMatrix B C t)
    (h_eqX : ∀ t≥0, X t=1+forwardMatrix B X t) :
    ∀ t≥0, C t=X t := by
  intro T hT
  let δ := fun t => C t-X t
  have hcδ : ContinuousOn δ (Ici 0) := hC.sub hX
  have hd (t : ℝ) (ht : 0≤t) : δ t=forwardMatrix B δ t := by
    unfold δ
    rw [h_eqC t ht,h_eqX t ht]
    have hI (f : ℝ → Mat) (hf : ContinuousOn f (Ici 0)) :
        IntervalIntegrable (fun s => B s * f (t-s)) volume 0 t := by
      apply ContinuousOn.intervalIntegrable_of_Icc ht
      exact hB.continuousOn.mul
        (hf.comp (continuous_const.sub continuous_id).continuousOn (fun x hx => sub_nonneg.mpr hx.2))
    unfold forwardMatrix
    simp_rw [Matrix.mul_sub]
    rw [intervalIntegral.integral_sub (hI C hC) (hI X hX)]
    abel
  obtain ⟨p,hp,hM⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0:ℝ) T).Nonempty from ⟨0,le_rfl,hT⟩) (hB.norm.continuousOn)
  obtain ⟨v,hv,hN⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0:ℝ) T).Nonempty from ⟨0,le_rfl,hT⟩) ((hcδ.mono (fun s hs => hs.1)).norm)
  let M := ‖B p‖
  let N := ‖δ v‖
  let q := (Fintype.card I:ℝ)*M
  have hM₀ : 0≤M := norm_nonneg _
  have hN₀ : 0≤N := norm_nonneg _
  have hq : 0≤q := by positivity
  have hIter (n : ℕ) (t : ℝ) (ht : t∈Icc (0:ℝ) T) :
      ‖δ t‖≤ N*((q*t)^n/(n.factorial:ℝ)) := by
    induction n generalizing t with
    | zero => simpa using hN ht
    | succ n ih =>
      rw [hd t ht.1]
      unfold forwardMatrix
      calc
        _ ≤ ∫ s : ℝ in 0..t, ‖B s*δ (t-s)‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.1
        _ ≤ ∫ s : ℝ in 0..t, q*(N*((q*(t-s))^n/(n.factorial:ℝ))) := by
          rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
          apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            ((show Continuous (fun s : ℝ => q*(N*((q*(t-s))^n/(n.factorial:ℝ)))) by
              fun_prop).intervalIntegrable 0 t).1
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          have hs' : s∈Icc (0:ℝ) T := ⟨hs.1.le,hs.2.trans ht.2⟩
          have hu : t-s∈Icc (0:ℝ) T :=
            ⟨sub_nonneg.mpr hs.2,(sub_le_self _ hs.1.le).trans ht.2⟩
          calc
            _ ≤ (Fintype.card I:ℝ)*(‖B s‖*‖δ (t-s)‖) := mat_norm_mul_dim _ _
            _ ≤ (Fintype.card I:ℝ)*(M*(N*((q*(t-s))^n/(n.factorial:ℝ)))) := by
              gcongr
              exacts [hM hs',ih _ hu]
            _ = _ := by dsimp [q]; ring
        _ = _ := integral_iterateWeight q N t n
  have hL : Tendsto (fun n : ℕ => N*((q*T)^n/(n.factorial:ℝ))) atTop (𝓝 0) :=
    ((Real.summable_pow_div_factorial (q*T)).mul_left N).tendsto_atTop_zero
  have hev : ∀ᶠ n : ℕ in (atTop : Filter ℕ), ‖δ T‖≤N*((q*T)^n/(n.factorial:ℝ)) :=
    Eventually.of_forall fun n : ℕ => hIter n T ⟨hT,le_rfl⟩
  have ha : ‖δ T‖≤0 :=
    (isClosed_Ici (a := ‖δ T‖)).mem_of_tendsto hL hev
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm ha (norm_nonneg _)))


theorem corrected_family_from_actual_kernel (C K G Mode : ℝ → Mat) (D : Mat)
    (ρ a M A M_K : ℝ) (hρ : 0<ρ) (ha : 0<a) (hM : 0≤M) (hA : 0≤A)
    (hC : ContinuousOn C (Ici 0)) (hK : Continuous K) (hG : Continuous G) (hMode : Continuous Mode)
    (hSplit : ∀ t,K t=Mode t+G t) (hC₀ : C 0=1)
    (hCb : ∀ t≥0,‖C t‖≤M*Real.exp (-ρ*t)) (hGb : ∀ t>0,‖G t‖≤A*Real.exp (-a*t))
    (hKb : ∀ t>0,‖K t‖≤M_K)
    (hSym : ∀ z,0<z.re → vectorLaplace K z=(vectorLaplace C z)⁻¹-z • (1:Mat)+D)
    (hDet : ∀ z,0<z.re → (vectorLaplace C z).det≠0) :
    ∃ X : ℝ → ℝ → Mat, ∀ τ≥0,
      let B := fun t => cutoffIntegratedKernel G D τ t - ∫ s in (0:ℝ)..t,Mode s
      ContinuousOn (X τ) (Ici 0) ∧ X τ 0=1 ∧
      (∀ t≥0,X τ t=C t+forwardMatrix (forwardMatrix C (discardedKernel G τ)) (X τ) t) ∧
      (∀ t≥0,X τ t=1+forwardMatrix B (X τ) t) ∧
      (∀ Y : ℝ → Mat,ContinuousOn Y (Ici 0) →
        (∀ t≥0,Y t=1+forwardMatrix B Y t) → ∀ t≥0,Y t=X τ t) ∧
      ∀ t∈Icc (0:ℝ) τ,X τ t=C t := by
  let d := min ρ (a/2)
  have hd : 0<d := lt_min hρ (by positivity)
  have hdρ : d≤ρ := min_le_left _ _
  have hda : 2*d≤a := by have H : d≤a/2 := min_le_right _ _; linarith
  have hCbd (t : ℝ) (ht : 0≤t) : ‖C t‖≤M*Real.exp (-d*t) :=
    (hCb t ht).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by nlinarith [mul_nonneg (sub_nonneg.mpr hdρ) ht])) hM)
  have hGbd (t : ℝ) (ht : 0<t) : ‖G t‖≤A*Real.exp (-(2*d)*t) :=
    (hGb t ht).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by nlinarith [mul_nonneg (sub_nonneg.mpr hda) ht.le])) hA)
  let Ce := fun t => C (max 0 t)
  let L := fun τ t => forwardMatrix C (discardedKernel G τ) (max 0 t)
  let X := fun τ => Corrected.picardResponse (L τ) Ce
  let N := (Fintype.card I:ℝ)*M*A*(2/d)
  let Q := (Fintype.card I:ℝ)*N
  have hN : 0≤N := by positivity
  have hQ : 0≤Q := by positivity
  have hCe : Continuous Ce :=
    hC.comp_continuous (continuous_const.max continuous_id) (fun t => le_max_left 0 t)
  have hCeB (t : ℝ) (ht : 0≤t) : ‖Ce t‖≤M := by
    change ‖C (max 0 t)‖≤M
    rw [max_eq_right ht]
    exact (hCbd t ht).trans (mul_le_of_le_one_right hM (Real.exp_le_one_iff.mpr (by nlinarith)))
  refine ⟨X,?_⟩
  intro τ hτ
  let Tail := discardedKernel G τ
  have hL : Continuous (L τ) :=
    (cutoff_forward_error_continuous C G τ hτ hC hG).comp_continuous
      (continuous_const.max continuous_id) (fun t => le_max_left 0 t)
  have hLB (t : ℝ) (ht : 0≤t) : ‖L τ t‖≤N := by
    change ‖forwardMatrix C Tail (max 0 t)‖≤N
    rw [max_eq_right ht]
    refine (fast_left_forward_decay hτ hd hM hA ht (fun t ht => hCbd t ht.le) hGbd).trans ?_
    exact (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (by nlinarith))).trans
      (mul_le_of_le_one_right hN (Real.exp_le_one_iff.mpr (by nlinarith)))
  have hcτ : ContinuousOn (X τ) (Ici 0) :=
    Corrected.picardResponse_cont_on hL hCe N M hN hM hCeB hLB
  have hgτ (t : ℝ) (ht : 0≤t) : ‖X τ t‖≤M*Real.exp (Q*t) :=
    Corrected.picardResponse_global_bound hL hCe N M hN hM hCeB hLB t ht
  have hv (t : ℝ) (ht : 0≤t) :
      X τ t=C t+forwardMatrix (forwardMatrix C Tail) (X τ) t := by
    have hp := Corrected.picardResponse_integrated_equation hL hCe N M hN hM hCeB hLB t ht
    change X τ t=Ce t+forwardMatrix (L τ) (X τ) t at hp
    have hCeEq : Ce t = C t := by simp [Ce,max_eq_right ht]
    rw [hCeEq] at hp
    rw [hp]
    congr 1
    unfold forwardMatrix
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht] at hs
    simp [L,Tail,max_eq_right hs.1,forwardMatrix]
  have hinit : X τ 0=1 := by rw [hv 0 le_rfl,hC₀]; simp [forwardMatrix]
  let B := fun t => cutoffIntegratedKernel G D τ t - ∫ s in (0:ℝ)..t,Mode s
  have hBc : Continuous B := by
    apply Continuous.sub
    · apply continuous_const.sub
      exact (intervalIntegral.continuous_primitive (fun x y => hG.intervalIntegrable x y) 0).comp
        (continuous_id.min continuous_const)
    · exact intervalIntegral.continuous_primitive (fun x y => hMode.intervalIntegrable x y) 0
  have hsplit (t : ℝ) : K t-Tail t=Mode t+sharpCutoffKernel G τ t := by
    dsimp only [Tail,discardedKernel]
    rw [hSplit t]
    abel
  have hBdef (t : ℝ) (ht : 0≤t) :
      B t=D-forwardMatrix (fun s => K s-Tail s) (fun _ => (1:Mat)) t := by
    dsimp only [B]
    rw [integrated_cutoff_eq G hG D τ t hτ ht]
    unfold forwardMatrix
    simp_rw [mul_one,hsplit]
    have hi : IntervalIntegrable (sharpCutoffKernel G τ) volume 0 t := by
      apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2
      exact ((hG.integrableOn_Icc.mono_set Ioc_subset_Icc_self).indicator measurableSet_Iic)
    rw [intervalIntegral.integral_add (hMode.intervalIntegrable _ _) hi]
    abel
  have htailb (t : ℝ) (ht : 0<t) : ‖Tail t‖≤A := by
    have hb : ‖G t‖≤A := (hGb t ht).trans
      (mul_le_of_le_one_right hA (Real.exp_le_one_iff.mpr (by nlinarith)))
    dsimp only [Tail]
    rw [discarded_eq_indicator]
    by_cases hh : t∈Ioi τ
    · rwa [indicator_of_mem hh]
    · rw [indicator_of_notMem hh,norm_zero]
      exact hA
  have hxInt : ∀ t≥0,X τ t=1+forwardMatrix B (X τ) t := by
    apply Corrected.integrated_of_ordered_variation C (X τ) K Tail D B Q hBc hBdef hcτ
    · intro z hz
      have hp : 0<z.re := hQ.trans_lt hz
      refine ⟨cutoff_weight_integrable
        ((hC.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
        (fun t ht => hCb t ht.le) z (add_pos hρ hp),cutoff_weight_integrable
        ((hcτ.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) (γ := -Q)
        (fun t ht => by simpa only [neg_neg] using hgτ t ht.le) z (by linarith),
        cutoff_weight_integrable hK.aestronglyMeasurable (γ := 0) (fun t ht => by simpa using hKb t ht) z
        (by simpa),?_⟩
      apply cutoff_weight_integrable (γ := 0)
      · simpa only [Tail,discarded_eq_indicator] using
          ((hG.aestronglyMeasurable.indicator (measurableSet_Ioi (a := τ))).restrict :
            AEStronglyMeasurable ((Ioi τ).indicator G) (volume.restrict (Ioi (0:ℝ))))
      · intro t ht
        simpa using htailb t ht
      · simpa
    · exact hSym
    · exact hDet
    · exact hv
  exact ⟨hcτ,hinit,hv,hxInt,fun Y hY heq => local_supremum_integrated hBc hY hcτ heq hxInt,
    exact_cutoff_before_agreement_at_variation C (X τ) G τ hτ hv⟩

theorem actual_tail_convolution_continuous (C G : ℝ → Mat) (τ : ℝ) (hτ : 0≤τ)
    (hc : ContinuousOn C (Ici 0)) (hg : Continuous G) :
    ContinuousOn (forwardMatrix C (discardedKernel G τ)) (Ici 0) :=
  cutoff_forward_error_continuous C G τ hτ hc hg

end MZResidue.Weighted
