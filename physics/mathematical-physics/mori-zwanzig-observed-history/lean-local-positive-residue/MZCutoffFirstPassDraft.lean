import MZCutoffPicardDraft
import Mathlib.LinearAlgebra.Vandermonde

open Set MeasureTheory Filter
open scoped Topology BigOperators Matrix.Norms.Elementwise ComplexOrder
namespace MZResidue
set_option maxHeartbeats 600000

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℂ

noncomputable def firstPassTriangle (C F : ℝ → Mat) (s : ℝ) : Mat :=
  ∫ x : ℝ in 0..s, (∫ y : ℝ in 0..x,C (x-y)*F y) * C (s-x)

private theorem fp_discarded_eq_indicator (K : ℝ → Mat) (τ : ℝ) :
    discardedKernel K τ = (Ioi τ).indicator K := by
  funext s
  unfold discardedKernel sharpCutoffKernel
  by_cases h : s≤τ
  · rw [indicator_of_mem (show s∈Iic τ from h),indicator_of_notMem (show s∉Ioi τ from not_lt_of_ge h),sub_self]
  · rw [indicator_of_notMem (show s∉Iic τ from h), indicator_of_mem (show s∈Ioi τ from lt_of_not_ge h),sub_zero]

private theorem fp_cutoff_forward_error_formula (C K : ℝ → Mat) (τ t : ℝ)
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
    sub_self,sub_zero,fp_discarded_eq_indicator]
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

private theorem fp_cutoff_forward_error_continuous (C K : ℝ → Mat) (τ : ℝ) (hτ : 0≤τ)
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
  rw [fp_cutoff_forward_error_formula C K τ t hτ ht]
  dsimp only
  by_cases h : t≤τ
  · simp [max_eq_right h]
  · have h' := (lt_of_not_ge h).le
    rw [max_eq_left h']
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le h'] at hs
    simp [Ce,max_eq_right (sub_nonneg.mpr hs.2)]


theorem actual_first_passage_triangle (C Cτ K : ℝ → Mat) (τ s : ℝ)
    (hτ : 0≤τ) (hs : 0≤s) (hsmall : s≤τ)
    (hC : ContinuousOn C (Ici 0)) (hCτ : ContinuousOn Cτ (Ici 0)) (hK : Continuous K)
    (hvar : ∀ t≥0,Cτ t=C t+forwardMatrix (forwardMatrix C (discardedKernel K τ)) Cτ t)
    (hag : ∀ t∈Icc (0:ℝ) τ,Cτ t=C t) :
    Cτ (τ+s)-C (τ+s)=firstPassTriangle C (fun y => K (τ+y)) s := by
  let A := forwardMatrix C (discardedKernel K τ)
  let T := τ+s
  let g := fun u => A u*Cτ (T-u)
  have hT : 0≤T := add_nonneg hτ hs
  have hτT : τ≤T := by dsimp [T]; linarith
  have ha := fp_cutoff_forward_error_continuous C K τ hτ hC hK
  have hg : ContinuousOn g (Icc 0 T) := by
    apply (ha.mono (fun x hx => hx.1)).mul
    apply hCτ.comp (continuous_const.sub continuous_id).continuousOn
    exact fun x hx => sub_nonneg.mpr hx.2
  have h₁ : IntervalIntegrable g volume 0 τ :=
    (hg.mono (Icc_subset_Icc_right hτT)).intervalIntegrable_of_Icc hτ
  have h₂ : IntervalIntegrable g volume τ T :=
    (hg.mono (Icc_subset_Icc_left hτ)).intervalIntegrable_of_Icc hτT
  have hzero : (∫ u : ℝ in 0..τ,g u)=0 := by
    calc
      _ = ∫ u : ℝ in (0:ℝ)..τ,(0:Mat) := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le hτ] at hu
        unfold g A
        rw [fp_cutoff_forward_error_formula C K τ u hτ hu.1,
          max_eq_right hu.2,intervalIntegral.integral_same,zero_mul]
      _ = _ := by simp
  have hG : (∫ u in (0:ℝ)..T,g u) = ∫ u in τ..T,g u := by
    rw [←intervalIntegral.integral_add_adjacent_intervals h₁ h₂,hzero,zero_add]
  have hShift : (∫ u in τ..T,g u)=∫ x in (0:ℝ)..s,g (x+τ) := by
    rw [intervalIntegral.integral_comp_add_right g τ,zero_add]
    congr 2
    dsimp [T]
    ring
  calc
    _ = ∫ u in (0:ℝ)..T,g u := by
      change Cτ T-C T=forwardMatrix A Cτ T
      rw [hvar T hT, add_sub_cancel_left]
    _ = ∫ x in (0:ℝ)..s,g (x+τ) := hG.trans hShift
    _ = _ := by
      unfold firstPassTriangle
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hs] at hx
      have hxτ : 0≤x+τ := add_nonneg hx.1 hτ
      have hτx : τ≤x+τ := by linarith [hx.1]
      have hTx : T-(x+τ)=s-x := by dsimp [T]; ring
      unfold g A
      dsimp only
      rw [hTx,hag (s-x) ⟨sub_nonneg.mpr hx.2,(sub_le_self _ hx.1).trans hsmall⟩,
        fp_cutoff_forward_error_formula C K τ (x+τ) hτ hxτ,max_eq_left hτx]
      congr 1
      have hInner := intervalIntegral.integral_comp_add_right
        (fun y : ℝ => C (x+τ-y)*K y) (a := 0) (b := x) τ
      rw [zero_add] at hInner
      rw [←hInner]
      apply intervalIntegral.integral_congr
      intro y _
      dsimp only
      rw [show x+τ-(y+τ)=x-y by ring,add_comm y τ]

private theorem fp_inner_integrable {C F : ℝ → Mat} (hC : ContinuousOn C (Ici 0))
    (hF : ContinuousOn F (Ici 0)) (x : ℝ) (hx : 0≤x) :
    IntervalIntegrable (fun y => C (x-y)*F y) volume 0 x := by
  apply ContinuousOn.intervalIntegrable_of_Icc hx
  apply (hC.comp (continuous_const.sub continuous_id).continuousOn
    (fun y hy => sub_nonneg.mpr hy.2)).mul
  exact hF.mono (fun y hy => hy.1)

private theorem fp_inner_cont {C F : ℝ → Mat} (hC : ContinuousOn C (Ici 0))
    (hF : ContinuousOn F (Ici 0)) :
    ContinuousOn (fun x => ∫ y in (0:ℝ)..x,C (x-y)*F y) (Ici 0) := by
  let Ce := fun x => C (max 0 x)
  let Fe := fun x => F (max 0 x)
  have hCe : Continuous Ce :=
    hC.comp_continuous (continuous_const.max continuous_id) (fun x => le_max_left 0 x)
  have hFe : Continuous Fe :=
    hF.comp_continuous (continuous_const.max continuous_id) (fun x => le_max_left 0 x)
  have hp : Continuous (Function.uncurry (fun x y : ℝ => Ce (x-y)*Fe y)) :=
    (hCe.comp (continuous_fst.sub continuous_snd)).mul (hFe.comp continuous_snd)
  have hc : Continuous (fun x : ℝ => ∫ y in (0:ℝ)..x,Ce (x-y)*Fe y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hp continuous_id
  apply hc.continuousOn.congr
  intro x hx
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le hx] at hy
  simp [Ce,Fe,max_eq_right hy.1,max_eq_right (sub_nonneg.mpr hy.2)]

private theorem fp_outer_integrable {C F : ℝ → Mat} (hC : ContinuousOn C (Ici 0))
    (hF : ContinuousOn F (Ici 0)) (s : ℝ) (hs : 0≤s) :
    IntervalIntegrable (fun x => (∫ y in (0:ℝ)..x,C (x-y)*F y)*C (s-x)) volume 0 s := by
  apply ContinuousOn.intervalIntegrable_of_Icc hs
  apply ((fp_inner_cont hC hF).mono (fun x hx => hx.1)).mul
  exact hC.comp (continuous_const.sub continuous_id).continuousOn (fun x hx => sub_nonneg.mpr hx.2)

theorem firstPassTriangle_add (C F G : ℝ → Mat) (s : ℝ) (hs : 0≤s)
    (hC : ContinuousOn C (Ici 0)) (hF : ContinuousOn F (Ici 0)) (hG : ContinuousOn G (Ici 0)) :
    firstPassTriangle C (fun y => F y+G y) s =
      firstPassTriangle C F s+firstPassTriangle C G s := by
  unfold firstPassTriangle
  rw [←intervalIntegral.integral_add (fp_outer_integrable hC hF s hs)
     (fp_outer_integrable hC hG s hs)]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hs] at hx
  dsimp only
  simp_rw [mul_add]
  rw [intervalIntegral.integral_add (fp_inner_integrable hC hF x hx.1)
    (fp_inner_integrable hC hG x hx.1),add_mul]

theorem firstPassTriangle_norm (C F : ℝ → Mat) (s M_C M_F : ℝ)
    (hs : 0≤s) (hC₀ : 0≤M_C) (hF₀ : 0≤M_F)
    (hC : ∀ t∈Icc (0:ℝ) s,‖C t‖≤M_C)
    (hF : ∀ t∈Icc (0:ℝ) s,‖F t‖≤M_F) :
    ‖firstPassTriangle C F s‖ ≤ ((Fintype.card I:ℝ)^2*M_C^2*M_F)*s^2/2 := by
  let A := (Fintype.card I:ℝ)^2*M_C^2*M_F
  have hA : 0≤A := by positivity
  have hInner (x : ℝ) (hx : x∈Icc (0:ℝ) s) :
      ‖∫ y : ℝ in (0:ℝ)..x,C (x-y)*F y‖ ≤ ((Fintype.card I:ℝ)*M_C*M_F)*x := by
    have h₀ := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun y => C (x-y)*F y) (a := 0) (b := x) (C := (Fintype.card I:ℝ)*M_C*M_F)
      (fun y hy => by
        rw [Set.uIoc_of_le hx.1] at hy
        have ha : x-y∈Icc (0:ℝ) s := ⟨sub_nonneg.mpr hy.2,(sub_le_self x hy.1.le).trans hx.2⟩
        have hb : y∈Icc (0:ℝ) s := ⟨hy.1.le,hy.2.trans hx.2⟩
        exact (mat_norm_mul_dim _ _).trans (by
          calc
            _ ≤ (Fintype.card I:ℝ)*(M_C*M_F) := by gcongr; exacts [hC _ ha,hF _ hb]
            _ = _ := by ring))
    simpa only [sub_zero,abs_of_nonneg hx.1] using h₀
  have hPt (x : ℝ) (hx : x∈Icc (0:ℝ) s) :
      ‖(∫ y : ℝ in (0:ℝ)..x,C (x-y)*F y) * C (s-x)‖ ≤ A*x := by
    have hu : s-x∈Icc (0:ℝ) s := ⟨sub_nonneg.mpr hx.2,sub_le_self s hx.1⟩
    calc
      _ ≤ (Fintype.card I:ℝ)*(‖∫ y : ℝ in (0:ℝ)..x,C (x-y)*F y‖*‖C (s-x)‖) :=
        mat_norm_mul_dim _ _
      _ ≤ (Fintype.card I:ℝ)*(((Fintype.card I:ℝ)*M_C*M_F)*x*M_C) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hInner x hx) (hC _ hu) (norm_nonneg _) (by have hX := hx.1; positivity)) (by positivity)
      _ = _ := by dsimp [A]; ring
  unfold firstPassTriangle
  calc
    _ ≤ ∫ x : ℝ in (0:ℝ)..s, ‖(∫ y : ℝ in (0:ℝ)..x,C (x-y)*F y)*C (s-x)‖ :=
      intervalIntegral.norm_integral_le_integral_norm hs
    _ ≤ ∫ x : ℝ in (0:ℝ)..s,A*x := by
      rw [intervalIntegral.integral_of_le hs,intervalIntegral.integral_of_le hs]
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        (((continuous_const.mul continuous_id).intervalIntegrable 0 s).1)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact hPt x ⟨hx.1.le,hx.2⟩
    _ = _ := by rw [intervalIntegral.integral_const_mul,integral_id]; dsimp [A]; ring

noncomputable def phaseFamily (P : Finset ℂ) (R : P → Mat) (p : P → ℂ) (y : ℝ) : Mat :=
  ∑ j : P,(p j * Complex.exp (j.val*(y:ℂ))) • R j

private theorem phaseFamily_continuous (P : Finset ℂ) (R : P → Mat) (p : P → ℂ) :
    Continuous (phaseFamily P R p) := by unfold phaseFamily; fun_prop

private theorem purePole_shift (P : Finset ℂ) (R : P → Mat) (τ y : ℝ) :
    purePoleTerms P R (τ+y)=phaseFamily P R (fun j => Complex.exp (j.val*(τ:ℂ))) y := by
  unfold purePoleTerms phaseFamily
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.ofReal_add,mul_add,Complex.exp_add]

theorem actual_first_passage_remainder (C Cτ K Kf : ℝ → Mat) (P : Finset ℂ)
    (R : P → Mat) (τ s γ A M_C : ℝ) (hτ : 0<τ) (hs : 0≤s) (hsmall : s≤τ)
    (hγ : 0≤γ) (hA : 0≤A) (hM_C : 0≤M_C)
    (hC : ContinuousOn C (Ici 0)) (hCτ : ContinuousOn Cτ (Ici 0))
    (hK : Continuous K) (hKf : Continuous Kf) (hbC : ∀ r∈Icc (0:ℝ) s,‖C r‖≤M_C)
    (hbKf : ∀ t>0,‖Kf t‖≤A*Real.exp (-γ*t))
    (hmode : ∀ t,K t = purePoleTerms P R t+Kf t)
    (hvar : ∀ t≥0,Cτ t=C t+forwardMatrix (forwardMatrix C (discardedKernel K τ)) Cτ t)
    (hag : ∀ t∈Icc (0:ℝ) τ,Cτ t=C t) :
    ‖(Cτ (τ+s)-C (τ+s)) -
      firstPassTriangle C (phaseFamily P R (fun j => Complex.exp (j.val*(τ:ℂ)))) s‖ ≤
        ((Fintype.card I:ℝ)^2*M_C^2*A)*s^2/2*Real.exp (-γ*τ) := by
  have hp := actual_first_passage_triangle C Cτ K τ s hτ.le hs hsmall hC hCτ hK hvar hag
  simp_rw [hmode,purePole_shift] at hp
  have hkShift : Continuous (fun y : ℝ => Kf (τ+y)) :=
    hKf.comp (continuous_const.add continuous_id)
  rw [hp,firstPassTriangle_add C _ (fun y => Kf (τ+y)) s hs hC (phaseFamily_continuous _ _ _).continuousOn
    hkShift.continuousOn, add_sub_cancel_left]
  have hKfb (v : ℝ) (hv : v∈Icc (0:ℝ) s) : ‖Kf (τ+v)‖≤A*Real.exp (-γ*τ) := by
    refine (hbKf _ (hτ.trans_le (le_add_of_nonneg_right hv.1))).trans ?_
    apply mul_le_mul_of_nonneg_left _ hA
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hγ hv.1]
  exact (firstPassTriangle_norm C (fun v => Kf (τ+v)) s M_C (A*Real.exp (-γ*τ))
    hs hM_C (by positivity) hbC hKfb).trans_eq (by ring)

private noncomputable def modeMomentFn {J : Type*} [Fintype J] (p : J → ℂ)
    (A : J → Mat) (n : ℕ) (z : ℂ) : Mat :=
  ∑ j : J,(Complex.exp (p j*z)*(p j)^n) • A j

private theorem modeMoment_deriv {J : Type*} [Fintype J] (p : J → ℂ)
    (A : J → Mat) (n : ℕ) (z : ℂ) :
    HasDerivAt (modeMomentFn p A n) (modeMomentFn p A (n+1) z) z := by
  unfold modeMomentFn
  apply HasDerivAt.fun_sum
  intro j _
  have hD := ((((hasDerivAt_id z).const_mul (p j)).cexp).mul_const ((p j)^n)).smul_const (A j)
  convert hD using 2 <;> simp only [id_eq,mul_one,pow_succ] <;> ring

private theorem modeMoment_analytic {J : Type*} [Fintype J] (p : J → ℂ)
    (A : J → Mat) (n : ℕ) (z : ℂ) : AnalyticAt ℂ (modeMomentFn p A n) z := by
  unfold modeMomentFn
  apply Finset.analyticAt_fun_sum
  intro j _
  exact ((((analyticAt_const.mul analyticAt_id).cexp).mul analyticAt_const)).smul analyticAt_const

theorem no_zero_exponential_germ {J : Type*} [Fintype J] (p : J → ℂ) (hp : Function.Injective p)
    (A : J → Mat) (h : ∃ j,A j≠0) :
    ¬∀ᶠ z : ℂ in 𝓝 0, modeMomentFn p A 0 z=0 := by
  intro h₀
  have hE (n : ℕ) : ∀ᶠ z : ℂ in 𝓝 0, modeMomentFn p A n z=0 := by
    induction n with
    | zero => exact h₀
    | succ n hn =>
      have hh : modeMomentFn p A n =ᶠ[𝓝 (0:ℂ)] (fun _ => (0:Mat)) := hn
      filter_upwards [hh.deriv] with z hz
      change deriv (modeMomentFn p A n) z=deriv (fun _ : ℂ => (0:Mat)) z at hz
      rw [(modeMoment_deriv p A n z).deriv,deriv_const] at hz
      exact hz
  let e := Fintype.equivFin J
  have hp' : Function.Injective (fun j => p (e.symm j)) := hp.comp e.symm.injective
  obtain ⟨j,hj⟩ := h
  apply hj
  ext i k
  let v := fun j : Fin (Fintype.card J) => A (e.symm j) i k
  have hvn (m : Fin (Fintype.card J)) : (∑ j : Fin (Fintype.card J),v j*(p (e.symm j))^m.val)=0 := by
    have hh := (hE m.val).self_of_nhds
    have zz := congrArg (fun M : Mat => M i k) hh
    simp only [modeMomentFn,mul_zero,Complex.exp_zero,one_mul,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply] at zz
    rw [e.symm.sum_comp (fun j => A j i k*(p j)^m.val)]
    simpa only [mul_comm] using zz
  have hzero := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hp' hvn
  have hvj := congrFun hzero (e j)
  simpa [v] using hvj

theorem actual_phase_analytic_order (P : Finset ℂ) (R : P → Mat) (θ : P → ℂ)
    (h : ∃ j : P, θ j • R j≠0) :
    ∃ (n : ℕ) (G : ℂ → Mat), AnalyticAt ℂ G 0 ∧ G 0≠0 ∧
      ∀ᶠ z : ℂ in 𝓝 0, modeMomentFn (fun j : P => j.val) (fun j => θ j • R j) 0 z =
        z^n • G z := by
  let F := modeMomentFn (fun j : P => j.val) (fun j => θ j • R j) 0
  have hF : AnalyticAt ℂ F 0 := modeMoment_analytic _ _ _ _
  have hn : analyticOrderAt F 0 ≠ ⊤ := by
    intro he
    exact no_zero_exponential_germ _ Subtype.val_injective _ h
      (analyticOrderAt_eq_top.mp he)
  let n := analyticOrderNatAt F 0
  have hn' : analyticOrderAt F 0 = (n:ℕ∞) := (Nat.cast_analyticOrderNatAt hn).symm
  obtain ⟨G,ha,hne,he⟩ := hF.analyticOrderAt_eq_natCast.mp hn'
  exact ⟨n,G,ha,hne,by simpa only [sub_zero] using he⟩

private theorem phaseFamily_ofReal (P : Finset ℂ) (R : P → Mat) (θ : P → ℂ)
    (t : ℝ) :
    phaseFamily P R θ t =
      modeMomentFn (fun j : P => j.val) (fun j => θ j • R j) 0 (t:ℂ) := by
  unfold phaseFamily modeMomentFn
  simp only [pow_zero,mul_one,smul_smul]
  simp_rw [mul_comm]

private theorem picardResidue_ne_zero (G R : Mat) (hdet : G.det=0)
    (hr : Set.range R.mulVec={a | G.mulVec a=0}) : R≠0 := by
  intro hzero
  have hinj : Function.Injective G.mulVec := by
    intro a b hab
    apply sub_eq_zero.mp
    have hsub : G.mulVec (a-b)=0 := by rw [Matrix.mulVec_sub,hab,sub_self]
    have hm : a-b∈{a | G.mulVec a=0} := hsub
    rw [←hr] at hm
    obtain ⟨u,hu⟩ := hm
    rwa [hzero,Matrix.zero_mulVec,eq_comm] at hu
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)).ne_zero hdet

private noncomputable def fpRightMul (A : Mat) : Mat →L[ℝ] Mat :=
  ((LinearMap.mul ℝ Mat).flip A).mkContinuous ((Fintype.card I:ℝ)*‖A‖)
    (fun B => (mat_norm_mul_dim B A).trans_eq (by ring))

@[simp] private theorem fpRightMul_apply (A B : Mat) : fpRightMul A B=B*A := rfl

private theorem fp_int_nat_pow (x : ℝ) (n : ℕ) :
    (∫ y : ℝ in (0:ℝ)..x, y^n)=x^(n+1)/((n:ℝ)+1) := by
  rw [integral_pow,zero_pow (Nat.succ_ne_zero _),sub_zero]

private noncomputable def triNat (n : ℕ) (s : ℝ) : ℝ :=
  s^(n+2)/(((n:ℝ)+1)*((n:ℝ)+2))

private theorem integral_triNat (n : ℕ) (s : ℝ) :
    (∫ x : ℝ in (0:ℝ)..s, x^(n+1)/((n:ℝ)+1))=triNat n s := by
  have h (x : ℝ) : x^(n+1)/((n:ℝ)+1)=((n:ℝ)+1)⁻¹*x^(n+1) := by ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul,fp_int_nat_pow]
  unfold triNat
  push_cast
  rw [show (n:ℝ)+1+1=(n:ℝ)+2 by ring]
  have h₁ : (n:ℝ)+1≠0 := by positivity
  have h₂ : (n:ℝ)+2≠0 := by positivity
  field_simp

private theorem fp_scalar_triple_approx (C F : ℝ → Mat) (A : Mat) (b s : ℝ) (n : ℕ)
    (hs : 0≤s) (hb : 0≤b) (hC : ContinuousOn C (Ici 0)) (hF : ContinuousOn F (Ici 0))
    (hPt : ∀ x∈Icc (0:ℝ) s,∀ y∈Icc (0:ℝ) x,
      ‖C (x-y)*F y*C (s-x)-(y^n:ℝ) • A‖ ≤ b*y^n) :
    ‖firstPassTriangle C F s-triNat n s • A‖≤b*triNat n s := by
  let e := fun x y : ℝ => C (x-y)*F y*C (s-x)-(y^n:ℝ) • A
  have hc (x : ℝ) (hx : 0≤x) : ContinuousOn (fun y => e x y) (Icc 0 x) := by
    have hCx : ContinuousOn (fun y : ℝ => C (x-y)) (Icc 0 x) :=
      hC.comp (continuous_const.sub continuous_id).continuousOn (fun y hy => sub_nonneg.mpr hy.2)
    unfold e
    exact ((hCx.mul (hF.mono (fun y hy => hy.1))).mul continuousOn_const).sub (by fun_prop)
  have hR : (∫ x : ℝ in (0:ℝ)..s, (x^(n+1)/((n:ℝ)+1)) • A)=triNat n s • A := by
    rw [intervalIntegral.integral_smul_const,integral_triNat]
  have hEq : firstPassTriangle C F s-triNat n s • A =
      ∫ x : ℝ in (0:ℝ)..s, (∫ y : ℝ in (0:ℝ)..x,e x y) := by
    unfold firstPassTriangle
    rw [←hR,←intervalIntegral.integral_sub (fp_outer_integrable hC hF s hs)
      ((show Continuous (fun x : ℝ => (x^(n+1)/((n:ℝ)+1)) • A) by fun_prop).intervalIntegrable 0 s)]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hs] at hx
    dsimp only
    have hi := (fpRightMul (C (s-x))).intervalIntegral_comp_comm (fp_inner_integrable hC hF x hx.1)
    simp only [fpRightMul_apply] at hi
    rw [←hi]
    unfold e
    have h₁ : IntervalIntegrable (fun y => C (x-y)*F y*C (s-x)) volume 0 x :=
      (((hC.comp (continuous_const.sub continuous_id).continuousOn
        (fun y (hy : y∈Icc (0:ℝ) x) => sub_nonneg.mpr hy.2)).mul
        (hF.mono (fun y hy => hy.1))).mul continuousOn_const).intervalIntegrable_of_Icc hx.1
    have h₂ : IntervalIntegrable (fun y : ℝ => (y^n:ℝ) • A) volume 0 x :=
      (show Continuous (fun y : ℝ => (y^n:ℝ) • A) by fun_prop).intervalIntegrable 0 x
    rw [intervalIntegral.integral_sub h₁ h₂,intervalIntegral.integral_smul_const,fp_int_nat_pow]
  have hdom (x : ℝ) (hx : x∈Icc (0:ℝ) s) :
      ‖∫ y : ℝ in (0:ℝ)..x,e x y‖ ≤ b*(x^(n+1)/((n:ℝ)+1)) := by
    calc
      _ ≤ ∫ y : ℝ in (0:ℝ)..x, ‖e x y‖ := intervalIntegral.norm_integral_le_integral_norm hx.1
      _ ≤ ∫ y : ℝ in (0:ℝ)..x, b*y^n := by
        rw [intervalIntegral.integral_of_le hx.1,intervalIntegral.integral_of_le hx.1]
        apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          (((continuous_const.mul (continuous_id.pow n)).intervalIntegrable 0 x).1)
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        exact hPt x hx y ⟨hy.1.le,hy.2⟩
      _ = _ := by rw [intervalIntegral.integral_const_mul,fp_int_nat_pow]
  rw [hEq]
  calc
    _ ≤ ∫ x : ℝ in (0:ℝ)..s, ‖∫ y : ℝ in (0:ℝ)..x,e x y‖ :=
      intervalIntegral.norm_integral_le_integral_norm hs
    _ ≤ ∫ x : ℝ in (0:ℝ)..s,b*(x^(n+1)/((n:ℝ)+1)) := by
      rw [intervalIntegral.integral_of_le hs,intervalIntegral.integral_of_le hs]
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        ((show Continuous (fun x : ℝ => b*(x^(n+1)/((n:ℝ)+1))) by fun_prop).intervalIntegrable 0 s).1
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact hdom x ⟨hx.1.le,hx.2⟩
    _ = _ := by rw [intervalIntegral.integral_const_mul,integral_triNat]

theorem actual_first_passage_mode_nonzero (P : Finset ℂ) (R : P → Mat) (θ : P → ℂ)
    (h : ∃ j : P, θ j • R j≠0)
    (C : ℝ → Mat) (hC : ContinuousOn C (Ici 0)) (h0 : C 0=1) (S : ℝ) (hS : 0<S) :
    ∃ s ∈ Icc (0:ℝ) S, 0<‖firstPassTriangle C (phaseFamily P R θ) s‖ := by
  obtain ⟨n,G,hG,hGn,hEq⟩ := actual_phase_analytic_order P R θ h
  let A := G 0
  have hA : 0<‖A‖ := norm_pos_iff.mpr hGn
  obtain ⟨ρ,hρ,h₁⟩ := Metric.eventually_nhds_iff_ball.mp hEq
  let Ce := fun x => C (max 0 x)
  have hc : Continuous Ce := hC.comp_continuous (continuous_const.max continuous_id)
    (fun x => le_max_left 0 x)
  let f := fun q : ℝ × ℝ × ℝ => Ce q.1 * G (q.2.1:ℂ) * Ce q.2.2
  have hf : ContinuousAt f (0:ℝ × ℝ × ℝ) := by
    apply ((hc.continuousAt.comp continuous_fst.continuousAt).mul ?_).mul
      (hc.continuousAt.comp (continuous_snd.snd).continuousAt)
    have hg2 : Continuous (fun q : ℝ × ℝ × ℝ => (q.2.1:ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_snd.fst)
    have hg' : ContinuousAt G ((0:ℝ × ℝ × ℝ).2.1:ℂ) := by simpa using hG.continuousAt
    exact ContinuousAt.comp' (f := fun q : ℝ × ℝ × ℝ => (q.2.1:ℂ))
      (x := (0:ℝ × ℝ × ℝ)) hg' hg2.continuousAt
  have hf0 : f 0=A := by simp [f,Ce,h0,A]
  obtain ⟨δ,hδ,h₂⟩ := Metric.continuousAt_iff.mp hf (‖A‖/2) (by positivity)
  let s := min S (min (ρ/2) (δ/2))
  have hs : 0<s := lt_min hS (lt_min (by linarith) (by linarith))
  have hsS : s≤S := min_le_left _ _
  have hsρ : s<ρ := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hsδ : s<δ := (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith))
  have hPt (x : ℝ) (hx : x∈Icc (0:ℝ) s) (y : ℝ) (hy : y∈Icc (0:ℝ) x) :
      ‖C (x-y)*phaseFamily P R θ y*C (s-x)-(y^n:ℝ) • A‖≤(‖A‖/2)*y^n := by
    have hye := hy.2.trans hx.2
    have hyρ : (y:ℂ)∈Metric.ball (0:ℂ) ρ := by
      rw [Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hy.1]
      exact hye.trans_lt hsρ
    have hPhase : phaseFamily P R θ y=(y^n:ℝ) • G (y:ℂ) := by
      rw [phaseFamily_ofReal,h₁ (y:ℂ) hyρ]
      change (y:ℂ)^n • G (y:ℂ) = _
      norm_cast
    have ha : 0≤x-y := sub_nonneg.mpr hy.2
    have hb : 0≤s-x := sub_nonneg.mpr hx.2
    have hxa : x-y<δ := (sub_le_self _ hy.1).trans_lt (hx.2.trans_lt hsδ)
    have hyδ : y<δ := hye.trans_lt hsδ
    have hxb : s-x<δ := (sub_le_self _ hx.1).trans_lt hsδ
    have hd : dist (x-y,y,s-x) (0:ℝ × ℝ × ℝ)<δ := by
      simp only [dist_zero_right,Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg ha,
        abs_of_nonneg hy.1,abs_of_nonneg hb,max_lt_iff]
      exact ⟨hxa,hyδ,hxb⟩
    have hcG := h₂ hd
    rw [hf0,dist_eq_norm] at hcG
    have hB : ‖C (x-y)*G (y:ℂ)*C (s-x)-A‖<‖A‖/2 := by
      simpa [f,Ce,max_eq_right ha,max_eq_right hb] using hcG
    rw [hPhase,Matrix.mul_smul,Matrix.smul_mul,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hy.1 _)]
    exact (mul_le_mul_of_nonneg_left hB.le (pow_nonneg hy.1 _)).trans_eq (mul_comm _ _)
  have hErr := fp_scalar_triple_approx C (phaseFamily P R θ) A (‖A‖/2) s n
    hs.le (by positivity) hC (phaseFamily_continuous _ _ _).continuousOn hPt
  have hg : 0<triNat n s := by unfold triNat; positivity
  refine ⟨s,⟨hs.le,hsS⟩,?_⟩
  by_contra! hle
  have hz : firstPassTriangle C (phaseFamily P R θ) s=0 :=
    norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  rw [hz,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos hg] at hErr
  nlinarith [mul_pos hg hA]

private theorem continuous_in_phase (C : ℝ → Mat) (hC : ContinuousOn C (Ici 0))
    (P : Finset ℂ) (R : P → Mat) (s : ℝ) (hs : 0≤s) :
    Continuous (fun θ : P → ℂ => firstPassTriangle C (phaseFamily P R θ) s) := by
  let Ce := fun t => C (max 0 t)
  have hCe : Continuous Ce := hC.comp_continuous (continuous_const.max continuous_id)
    (fun x => le_max_left 0 x)
  let In := fun q : (P → ℂ) × ℝ => ∫ y in (0:ℝ)..q.2,Ce (q.2-y)*phaseFamily P R q.1 y
  have hIn : Continuous In := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous _ continuous_snd
    apply (hCe.comp (continuous_fst.snd.sub continuous_snd)).mul
    unfold phaseFamily
    fun_prop
  have hOut : Continuous (Function.uncurry (fun (θ : P → ℂ) (x : ℝ) => In (θ,x)*Ce (s-x))) :=
    hIn.mul (hCe.comp (continuous_const.sub continuous_snd))
  have h : Continuous (fun θ : P → ℂ => ∫ x : ℝ in (0:ℝ)..s, In (θ,x)*Ce (s-x)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hOut 0 s
  apply h.congr
  intro θ
  unfold firstPassTriangle
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hs] at hx
  dsimp only [In]
  rw [show Ce (s-x)=C (s-x) by simp [Ce,max_eq_right (sub_nonneg.mpr hx.2)]]
  congr 1
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le hx.1] at hy
  simp [Ce,max_eq_right (sub_nonneg.mpr hy.2)]

theorem uniform_phase_first_passage_lower (C : ℝ → Mat) (hC : ContinuousOn C (Ici 0))
    (hC₀ : C 0=1) (P : Finset ℂ) (hP : P.Nonempty) (R : P → Mat)
    (hR : ∀ j,R j≠0) (S : ℝ) (hS : 0<S) :
    ∃ μ>0,∀ θ : P → ℂ, (∀ j,‖θ j‖=1) →
      ∃ s∈Icc (0:ℝ) S, μ≤‖firstPassTriangle C (phaseFamily P R θ) s‖ := by
  classical
  let phases : Set (P → ℂ) := {θ | ∀ j, ‖θ j‖=1}
  have hComp : IsCompact phases := by
    unfold phases
    simpa only [Metric.mem_sphere,dist_zero_right] using
      (isCompact_pi_infinite (s := fun _ : P => Metric.sphere (0:ℂ) 1)
        (fun _ => isCompact_sphere (0:ℂ) 1))
  have hex (θ : phases) : ∃ s∈Icc (0:ℝ) S,
      0<‖firstPassTriangle C (phaseFamily P R θ.val) s‖ := by
    obtain ⟨j,hj⟩ := hP
    let p : P := ⟨j,hj⟩
    have hn : θ.val p≠0 := norm_ne_zero_iff.mp (by rw [θ.property p]; exact one_ne_zero)
    exact actual_first_passage_mode_nonzero P R θ.val
      ⟨p,smul_ne_zero hn (hR p)⟩ C hC hC₀ S hS
  choose s hs hpos using hex
  let m := fun θ : phases => ‖firstPassTriangle C (phaseFamily P R θ.val) (s θ)‖/2
  have hm (θ : phases) : 0<m θ := by have H := hpos θ; dsimp [m]; positivity
  let U := fun θ : phases => {φ : P → ℂ | m θ<‖firstPassTriangle C (phaseFamily P R φ) (s θ)‖}
  have hOpen (θ : phases) : IsOpen (U θ) :=
    isOpen_lt continuous_const ((continuous_in_phase C hC P R (s θ) (hs θ).1).norm)
  have hCov : phases⊆⋃ θ : phases,U θ := by
    intro φ hφ
    apply mem_iUnion.mpr
    refine ⟨⟨φ,hφ⟩,?_⟩
    change ‖firstPassTriangle C (phaseFamily P R φ) (s ⟨φ,hφ⟩)‖/2 < _
    have hh := hpos ⟨φ,hφ⟩
    linarith
  obtain ⟨W,hW⟩ := hComp.elim_finite_subcover U hOpen hCov
  have hfmin (V' : Finset phases) : ∃ ε>0, ∀ θ∈V', ε≤m θ := by
    induction V' using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one,by simp⟩
    | @insert θ V' hθ ih =>
      obtain ⟨ε,hε,hle⟩ := ih
      refine ⟨min (m θ) ε,lt_min (hm θ) hε,?_⟩
      intro φ hφ
      rcases Finset.mem_insert.mp hφ with rfl|hφ
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hle φ hφ)
  obtain ⟨ε,hε,hmin⟩ := hfmin W
  refine ⟨ε,hε,?_⟩
  intro φ hφ
  obtain ⟨θ,hθ⟩ := mem_iUnion.mp (hW hφ)
  obtain ⟨hWθ,hUθ⟩ := mem_iUnion.mp hθ
  exact ⟨s θ,hs θ,(hmin θ hWθ).trans (le_of_lt hUθ)⟩

theorem actual_persistent_cutoff_obstruction {C K Kf : ℝ → Mat}
    (P : Finset ℂ) (hP : P.Nonempty) (R : P → Mat)
    (hR : ∀ j,R j≠0) (him : ∀ p : P,p.val.re=0)
    (hC₀ : C 0=1) (hC : ContinuousOn C (Ici 0)) (hK : Continuous K) (hKf : Continuous Kf)
    (hmode : ∀ t,K t=purePoleTerms P R t+Kf t)
    (A γ M_C S : ℝ) (hA : 0≤A) (hγ : 0<γ) (hM_C : 0≤M_C) (hS : 0<S)
    (hCb : ∀ t∈Icc (0:ℝ) S,‖C t‖≤M_C)
    (hKb : ∀ t>0,‖Kf t‖≤A*Real.exp (-γ*t)) :
    ∃ ε>0, ∃ T, ∀ τ≥T, ∀ (Cτ : ℝ → Mat), ContinuousOn Cτ (Ici 0) →
      (∀ t≥0,Cτ t=C t+forwardMatrix (forwardMatrix C (discardedKernel K τ)) Cτ t) →
      (∀ t∈Icc (0:ℝ) τ,Cτ t=C t) →
      ∃ s∈Icc (0:ℝ) S,ε≤‖Cτ (τ+s)-C (τ+s)‖ := by
  obtain ⟨μ,hμ,hLower⟩ := uniform_phase_first_passage_lower C hC hC₀ P hP R hR S hS
  let W := ((Fintype.card I:ℝ)^2*M_C^2*A)*S^2/2
  have hW : 0≤W := by positivity
  have hT : Tendsto (fun τ : ℝ => W*Real.exp (-γ*τ)) atTop (𝓝 0) := by
    have hE := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_const_mul_atTop_of_pos hγ).2 tendsto_id)
    have H := (tendsto_const_nhds : Tendsto (fun _ : ℝ => W) atTop (𝓝 W)).mul hE
    simpa [Function.comp_def,neg_mul] using H
  obtain ⟨T,hT⟩ : ∃ T : ℝ, ∀ τ≥T,W*Real.exp (-γ*τ)<μ/2 :=
    eventually_atTop.mp (hT.eventually_lt_const (by linarith : 0<μ/2))
  refine ⟨μ/2,by positivity,max T S,?_⟩
  intro τ hτ Cτ hcτ hvar hag
  have hτS : S≤τ := (le_max_right _ _).trans hτ
  have hτ0 := hS.trans_le hτS
  let θ := fun j : P => Complex.exp (j.val*(τ:ℂ))
  have hθ (j : P) : ‖θ j‖=1 := by
    simp [θ,Complex.norm_exp,Complex.mul_re,him j]
  obtain ⟨s,hs,hMode⟩ := hLower θ hθ
  have hErr := actual_first_passage_remainder C Cτ K Kf P R τ s γ A M_C
    hτ0 hs.1 (hs.2.trans hτS) hγ.le hA hM_C hC hcτ hK hKf
    (fun t ht => hCb t ⟨ht.1,ht.2.trans hs.2⟩) hKb hmode hvar hag
  have hWsmall : ((Fintype.card I:ℝ)^2*M_C^2*A)*s^2/2*Real.exp (-γ*τ)≤
      W*Real.exp (-γ*τ) := by
    dsimp [W]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hs.2 2) (by positivity)
  have hSmall := hErr.trans_lt (hWsmall.trans_lt (hT τ ((le_max_left _ _).trans hτ)))
  let X := Cτ (τ+s)-C (τ+s)
  let Y := firstPassTriangle C (phaseFamily P R θ) s
  have hh : ‖Y‖≤‖X‖+‖X-Y‖ := by
    calc
      _ = ‖X-(X-Y)‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  change ‖X-Y‖<μ/2 at hSmall
  change μ≤‖Y‖ at hMode
  exact ⟨s,hs,by change μ/2≤‖X‖; linarith⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I

/-- Persistent-residue side of Theorem 5: constructed actual sharp cutoff
cannot converge uniformly in time if a response pole survives the cutoff. -/
theorem observed_persistent_sharp_cutoff_obstruction (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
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
      (P.Nonempty → ∀ S>0, ∃ ε>0, ∃ T,0≤T ∧
        ∀ τ≥T, ∃ Cτ : ℝ → Mat,
          ContinuousOn Cτ (Ici 0) ∧ Cτ 0=1 ∧
          (∀ t≥0,Cτ t=1+forwardMatrix (cutoffIntegratedKernel K (C 1 0) τ) Cτ t) ∧
          (∀ t≥0,Cτ t=C 0 t+forwardMatrix (forwardMatrix (C 0) (discardedKernel K τ)) Cτ t) ∧
          (∀ t∈Icc (0:ℝ) τ,Cτ t=C 0 t) ∧
          ∃ s∈Icc (0:ℝ) S, ε≤‖Cτ (τ+s)-C 0 (τ+s)‖) := by
  obtain ⟨P,η,R,Kf,K,hη,hP,hPSD,hKf,hK,hmode,⟨A,hA,hKb⟩,hSym,hC0',hCeq,hExist⟩ :=
    observed_memory_sharp_cutoff_variation U J hcontU hcU hu h0 C M γ γ₀ b
      hM hγ₀ hgap hb hC0 hcont hd hdec
  refine ⟨P,η,R,Kf,K,hη,hP,hPSD,?_⟩
  intro hn S hS
  let M_C := M 0+‖(1:Mat)‖
  have hMC : 0≤M_C := add_nonneg (hM 0) (norm_nonneg _)
  have hγ : 0<γ := hγ₀.trans hgap
  have hCb (t : ℝ) (ht : t∈Icc (0:ℝ) S) : ‖C 0 t‖≤M_C := by
    by_cases hz : t=0
    · subst t
      rw [hC0']
      exact le_add_of_nonneg_left (hM 0)
    · have hp : 0<t := lt_of_le_of_ne ht.1 (Ne.symm hz)
      have hB : ‖C 0 t‖≤M 0*Real.exp (-γ*t) :=
        (Matrix.norm_le_iff (mul_nonneg (hM 0) (Real.exp_nonneg _))).mpr
          (fun i j => hdec 0 (by decide) i j t hp)
      have hE : Real.exp (-γ*t)≤1 := Real.exp_le_one_iff.mpr (by nlinarith)
      exact (hB.trans ((mul_le_mul_of_nonneg_left hE (hM 0)).trans_eq (mul_one _))).trans
        (le_add_of_nonneg_right (norm_nonneg _))
  have hR (p : P) : R p 0≠0 :=
    picardResidue_ne_zero _ _ ((hP p.val).mp p.property).2 (hPSD p).2
  have hc : ContinuousOn (C 0) (Ici 0) :=
    continuousOn_pi.mpr (fun i => continuousOn_pi.mpr (hcont 0 (by decide) i))
  obtain ⟨ε,hε,T,hT⟩ := actual_persistent_cutoff_obstruction P hn (fun p => R p 0)
    hR (fun p => ((hP p.val).mp p.property).1) hC0' hc hK hKf hmode
    A (η/2) M_C S hA (by positivity) hMC hS hCb
    (fun t ht => by simpa only [neg_div] using hKb t ht)
  refine ⟨ε,hε,max 0 T,le_max_left _ _,?_⟩
  intro τ hτ
  obtain ⟨Cτ,hcτ,hcτ0,heq,hvar,hag⟩ := hExist τ ((le_max_left _ _).trans hτ)
  exact ⟨Cτ,hcτ,hcτ0,heq,hvar,hag,hT τ ((le_max_right _ _).trans hτ) Cτ hcτ hvar hag⟩

#print axioms observed_persistent_sharp_cutoff_obstruction
end MZResidue
