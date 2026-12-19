import MZUnrestrictedDatumHorizon

open Set Filter MeasureTheory MZResidue
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace MZFeedbackUnrestricted
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "L2" => MeasureTheory.Lp E 2 (volume : Measure ℝ)
local notation "F2" => HorizonL2 E
abbrev Friction := {ρ : ℝ // 0<ρ}

theorem feedback_primitive_eq_on_horizon {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A]
    {T t : ℝ} (ht : t∈Icc 0 T) {f g : ℝ→A} (he : f=ᵐ[HorizonMeasure T] g) :
    MZRaw.prim f t=MZRaw.prim g t := by
  unfold MZRaw.prim
  rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
  exact integral_congr_ae (he.filter_mono (ae_mono
    (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl)))

theorem OriginalFeedbackHistoryOn.ae_congr
    {U : ℝ → H →L[ℂ] H} {J : E →ₗᵢ[ℂ] H} {ρ T : ℝ}
    {g : H} {F r F' r' : ℝ→E} {q : ℝ→H}
    (h : OriginalFeedbackHistoryOn U J ρ T g F r q)
    (hF : LocallyIntegrable F' volume) (hr : LocallyIntegrable r' volume)
    (hf : F'=ᵐ[HorizonMeasure T] F) (he : r'=ᵐ[HorizonMeasure T] r) :
    OriginalFeedbackHistoryOn U J ρ T g F' r' q := by
  obtain ⟨hq,hq0,_,_,hqo,hG⟩ := h
  refine ⟨hq,hq0,hr,hF,hqo,fun t ht=>?_⟩
  have hh : (fun s => q s+J (r' s)) =ᵐ[HorizonMeasure T] (fun s=>q s+J (r s)) := by
    filter_upwards [he] with t ht
    rw [ht]
  rw [feedback_primitive_eq_on_horizon ht hh,feedback_primitive_eq_on_horizon ht he,
    feedback_primitive_eq_on_horizon ht hf]
  exact hG t ht

theorem OriginalFeedbackHistoryOn.change_friction
    {U : ℝ → H →L[ℂ] H} {J : E →ₗᵢ[ℂ] H} {ρ α T : ℝ}
    {g : H} {F r : ℝ→E} {q : ℝ→H}
    (h : OriginalFeedbackHistoryOn U J ρ T g F r q) :
    OriginalFeedbackHistoryOn U J α T g (F+((α-ρ:ℝ):ℂ) • r) r q := by
  obtain ⟨hq,hq0,hr,hF,hqo,hG⟩ := h
  refine ⟨hq,hq0,hr,hF.add (hr.smul _),hqo,fun t ht=>?_⟩
  rw [feedback_primitive_add_loc _ _ hF (hr.smul _),feedback_primitive_const_smul]
  have he : (α:ℂ) • MZRaw.prim r t-(MZRaw.prim F t+((α-ρ:ℝ):ℂ) • MZRaw.prim r t)=
      (ρ:ℂ) • MZRaw.prim r t-MZRaw.prim F t := by
    push_cast
    rw [sub_smul]
    abel
  rw [he]
  exact hG t ht

structure ClosedFeedbackFamily (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (T : ℝ) (g : H) where
  R : Friction → F2 T →L[ℂ] F2 T
  C : Friction → F2 T →L[ℂ] (ℝ →ᵇ H)
  r : Friction → F2 T
  q : Friction → ℝ →ᵇ H
  boundR : ∀ a f, ‖R a f‖≤a.1⁻¹*‖f‖
  boundC : ∀ a f, ‖C a f‖≤(Real.sqrt (2*a.1))⁻¹*‖f‖
  zero_init : ∀ a f, OriginalFeedbackHistoryOn U J a.1 T 0
    (extendHorizon T f) (extendHorizon T (R a f)) (C a f)
  zero_force : ∀ a, OriginalFeedbackHistoryOn U J a.1 T g 0 (extendHorizon T (r a)) (q a)


theorem closedFeedbackFamily_nonempty
    (K : Submodule ℂ H) [CompleteSpace K] [K.HasOrthogonalProjection]
    (L : H →ₗ.[ℂ] H) (U : ℝ → H →L[ℂ] H)
    (hgen : MZRawDyson.GeneratedBy L U) (hU : MZRawDyson.SemigroupOnPositive U)
    (hc : ∀ t≥0,∀ z,‖U t z‖≤‖z‖) (T : ℝ) (g : K) :
    Nonempty (ClosedFeedbackFamily U (J K) T (g:H)) := by
  choose S C R hS hcS hC hR hForced hInit using fun a : Friction =>
    original_unrestricted_feedback K L U hgen hU hc a.1 a.2
  choose q r hq hr hrel hgenInit using fun a : Friction => hInit a g
  let Rt (a : Friction) : HorizonL2 (Kᗮ : Type _) T →L[ℂ] HorizonL2 (Kᗮ : Type _) T :=
    (restrictHorizonCLM T).comp ((R a).comp (extendHorizonCausal T))
  let Ct (a : Friction) : HorizonL2 (Kᗮ : Type _) T →L[ℂ] (ℝ →ᵇ H) :=
    (C a).comp (extendHorizonCausal T)
  refine ⟨⟨Rt,Ct,fun a=>restrictHorizon T (r a),q,?_,?_,?_,?_⟩⟩
  · intro a f
    change ‖restrictHorizon T (R a (extendHorizonCausal T f))‖ ≤ a.1⁻¹*‖f‖
    apply (norm_restrictHorizon _ _).trans ((R a).le_opNorm _ |>.trans ?_)
    change ‖R a‖*‖extendHorizon T f‖≤_
    rw [norm_extendHorizon]
    exact mul_le_mul_of_nonneg_right (hR a) (norm_nonneg _)
  · intro a f
    change ‖C a (extendHorizonCausal T f)‖≤_
    apply ((C a).le_opNorm _).trans
    change ‖C a‖*‖extendHorizon T f‖≤_
    rw [norm_extendHorizon]
    exact mul_le_mul_of_nonneg_right (hC a) (norm_nonneg _)
  · intro a f
    let x := extendHorizonCausal T f
    exact (((hForced a x).history hgen).on_horizon T).ae_congr
      (lp_locally_integrable _) (lp_locally_integrable _) Filter.EventuallyEq.rfl
      (extend_restrictHorizon_local T _)
  · intro a
    have hh := (hrel a).history hgen
    have hz := Lp.coeFn_zero (Kᗮ : Type _) 2 (volume : Measure ℝ)
    have hh' := hh.force_primitive_congr locallyIntegrable_zero
      (fun _ _ => intervalIntegral.integral_congr_ae (hz.mono (fun _ hs _ => hs)))
    exact (hh'.on_horizon T).ae_congr locallyIntegrable_zero (lp_locally_integrable _)
      Filter.EventuallyEq.rfl (extend_restrictHorizon_local T _)

theorem closedFeedbackFamily.readout_eq
    {U : ℝ → H →L[ℂ] H} {J : E →ₗᵢ[ℂ] H} {T : ℝ} (hT : 0<T)
    {L : H →ₗ.[ℂ] H} (hgen : MZRawDyson.GeneratedBy L U) (hL : MZYosida.Dissipative L)
    {a : Friction} {g : H} {f r r' : F2 T} {q q' : ℝ→H}
    (h : OriginalFeedbackHistoryOn U J a.1 T g (extendHorizon T f) (extendHorizon T r) q)
    (h' : OriginalFeedbackHistoryOn U J a.1 T g (extendHorizon T f) (extendHorizon T r') q') : r=r' := by
  have he := (h.unique hgen hL a.2 hT h').2
  exact Lp.ext ((extendHorizon_ae_local T r).symm.trans (he.trans (extendHorizon_ae_local T r')))

theorem closedFeedbackFamily.resolvent_identity
    {U : ℝ → H →L[ℂ] H} {J : E →ₗᵢ[ℂ] H} {T : ℝ} (hT : 0<T)
    {L : H →ₗ.[ℂ] H} (hgen : MZRawDyson.GeneratedBy L U) (hL : MZYosida.Dissipative L) {g : H}
    (A : ClosedFeedbackFamily U J T g) (a b : Friction) (f : F2 T) :
    A.R a f - A.R b f = ((b.1-a.1:ℝ):ℂ) • A.R a (A.R b f) := by
  let t : ℂ := ((a.1-b.1:ℝ):ℂ)
  let f' := f+t • A.R b f
  have h := (A.zero_init b f).change_friction (α:=a.1)
  have he : (extendHorizon T f' : ℝ→E)=ᵐ[HorizonMeasure T]
      ((extendHorizon T f : ℝ→E)+t • (extendHorizon T (A.R b f) : ℝ→E)) := by
    have hu := extendHorizon_ae_local T f'
    have hv := (extendHorizon_ae_local T f).add ((extendHorizon_ae_local T (A.R b f)).const_smul t)
    exact hu.trans ((Lp.coeFn_add f (t • A.R b f)).trans
      ((Filter.EventuallyEq.rfl.add (Lp.coeFn_smul t (A.R b f))).trans hv.symm))
  have hh : OriginalFeedbackHistoryOn U J a.1 T 0 (extendHorizon T f')
      (extendHorizon T (A.R b f)) (A.C b f) :=
    h.ae_congr (lp_locally_integrable _) (lp_locally_integrable _) he Filter.EventuallyEq.rfl
  have hE := closedFeedbackFamily.readout_eq hT hgen hL hh (A.zero_init a f')
  change A.R b f=A.R a (f+t • A.R b f) at hE
  rw [map_add,map_smul] at hE
  have hte : ((b.1-a.1:ℝ):ℂ) = -t := by unfold t; push_cast; ring
  rw [hte,neg_smul]
  nth_rw 1 [hE]
  abel

theorem OriginalFeedbackHistoryOn.neg
    {U : ℝ → H →L[ℂ] H} {J : E →ₗᵢ[ℂ] H} {ρ T : ℝ}
    {g : H} {F r : ℝ→E} {q : ℝ→H} (h : OriginalFeedbackHistoryOn U J ρ T g F r q) :
    OriginalFeedbackHistoryOn U J ρ T (-g) (-F) (-r) (-q) := by
  have hz : OriginalFeedbackHistoryOn U J ρ T 0 0 0 0 := by
    refine ⟨continuous_const,rfl,locallyIntegrable_zero,locallyIntegrable_zero,by simp,?_⟩
    intro t ht
    simp [MZRaw.prim,InGeneratorGraph,hasDerivWithinAt_const]
  simpa only [zero_sub] using hz.sub h

theorem OriginalFeedbackHistoryOn.add
    {U : ℝ → H →L[ℂ] H} {J : E →ₗᵢ[ℂ] H} {ρ T : ℝ}
    {g₀ g₁ : H} {F₀ F₁ r₀ r₁ : ℝ→E} {q₀ q₁ : ℝ→H}
    (h : OriginalFeedbackHistoryOn U J ρ T g₀ F₀ r₀ q₀)
    (h' : OriginalFeedbackHistoryOn U J ρ T g₁ F₁ r₁ q₁) :
    OriginalFeedbackHistoryOn U J ρ T (g₀+g₁) (F₀+F₁) (r₀+r₁) (q₀+q₁) := by
  simpa only [sub_neg_eq_add] using h.sub h'.neg

theorem closedFeedbackFamily.initial_resolvent_identity
    {U : ℝ → H →L[ℂ] H} {J : E →ₗᵢ[ℂ] H} {T : ℝ} (hT : 0<T)
    {L : H →ₗ.[ℂ] H} (hgen : MZRawDyson.GeneratedBy L U) (hL : MZYosida.Dissipative L) {g : H}
    (A : ClosedFeedbackFamily U J T g) (a b : Friction) :
    A.r a - A.r b = ((b.1-a.1:ℝ):ℂ) • A.R a (A.r b) := by
  let t : ℂ := ((a.1-b.1:ℝ):ℂ)
  let f := t • A.r b
  have hp₀ := (A.zero_force b).change_friction (α:=a.1)
  have hp := (A.zero_force a).add (A.zero_init a f)
  have he : (extendHorizon T f : ℝ→E)=ᵐ[HorizonMeasure T]
      ((0:ℝ→E)+t • (extendHorizon T (A.r b) : ℝ→E)) := by
    simpa only [zero_add] using (extendHorizon_ae_local T f).trans
      ((Lp.coeFn_smul t (A.r b)).trans ((extendHorizon_ae_local T (A.r b)).const_smul t).symm)
  have hp₁ : OriginalFeedbackHistoryOn U J a.1 T g (extendHorizon T f)
      (extendHorizon T (A.r b)) (A.q b) :=
    hp₀.ae_congr (lp_locally_integrable _) (lp_locally_integrable _) he Filter.EventuallyEq.rfl
  have hr : (extendHorizon T (A.r a+A.R a f) : ℝ→E)=ᵐ[HorizonMeasure T]
      ((extendHorizon T (A.r a) : ℝ→E)+(extendHorizon T (A.R a f) : ℝ→E)) :=
    (extendHorizon_ae_local T (A.r a+A.R a f)).trans
      ((Lp.coeFn_add (A.r a) (A.R a f)).trans
        ((extendHorizon_ae_local T (A.r a)).add (extendHorizon_ae_local T (A.R a f))).symm)
  have hp₂ : OriginalFeedbackHistoryOn U J a.1 T g (extendHorizon T f)
      (extendHorizon T (A.r a+A.R a f)) ((A.q a : ℝ→H)+(A.C a f : ℝ→H)) :=
    (show OriginalFeedbackHistoryOn U J a.1 T g (extendHorizon T f)
        ((extendHorizon T (A.r a) : ℝ→E)+(extendHorizon T (A.R a f) : ℝ→E))
        ((A.q a : ℝ→H)+(A.C a f : ℝ→H)) from by simpa only [add_zero,zero_add] using hp).ae_congr
      (lp_locally_integrable _) (lp_locally_integrable _) Filter.EventuallyEq.rfl hr
  have hE := closedFeedbackFamily.readout_eq hT hgen hL hp₁ hp₂
  change A.r b=A.r a+A.R a (t • A.r b) at hE
  rw [map_smul] at hE
  have hte : ((b.1-a.1:ℝ):ℂ) = -t := by unfold t; push_cast; ring
  rw [hte,neg_smul]
  nth_rw 1 [hE]
  abel

#print axioms closedFeedbackFamily.resolvent_identity
#print axioms closedFeedbackFamily.initial_resolvent_identity
end MZFeedbackUnrestricted
