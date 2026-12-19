import MZUnrestrictedObservedH5
import MZFeedbackFiniteUnique

open MeasureTheory Set Filter MZResidue
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace MZFeedbackUnrestricted
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "L2" => Lp E 2 (volume : Measure ℝ)
def OriginalFeedbackHistoryOn (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H) (ρ T : ℝ)
    (g : H) (F r : ℝ → E) (q : ℝ → H) : Prop :=
  Continuous q ∧ q 0=g ∧ LocallyIntegrable r volume ∧ LocallyIntegrable F volume ∧
  (∀ t,J.toContinuousLinearMap.adjoint (q t)=0) ∧
  (∀ t∈Icc 0 T, InGeneratorGraph U (MZRaw.prim (fun s=>q s+J (r s)) t)
    (q t-g+J ((ρ:ℂ) • MZRaw.prim r t-MZRaw.prim F t)))

set_option maxHeartbeats 1000000 in
theorem OriginalFeedbackHistoryOn.sub
    {U : ℝ → H →L[ℂ] H} {J : E →ₗᵢ[ℂ] H} {ρ T : ℝ}
    {g₀ g₁ : H} {F₀ F₁ r₀ r₁ : ℝ → E} {q₀ q₁ : ℝ → H}
    (h₀ : OriginalFeedbackHistoryOn U J ρ T g₀ F₀ r₀ q₀)
    (h₁ : OriginalFeedbackHistoryOn U J ρ T g₁ F₁ r₁ q₁) :
    OriginalFeedbackHistoryOn U J ρ T (g₀-g₁) (F₀-F₁) (r₀-r₁) (q₀-q₁) := by
  obtain ⟨hq₀,hq0,hr₀,hf₀,ho₀,hg₀⟩ := h₀
  obtain ⟨hq₁,hq1,hr₁,hf₁,ho₁,hg₁⟩ := h₁
  refine ⟨hq₀.sub hq₁,by simp [hq0,hq1],hr₀.sub hr₁,hf₀.sub hf₁,
    (fun t => by simp [map_sub,ho₀,ho₁]),?_⟩
  intro t ht
  have h := (hg₀ t ht).sub (hg₁ t ht)
  unfold InGeneratorGraph at h ⊢
  have hfun : (fun s => (q₀-q₁) s+J ((r₀-r₁) s)) =
      (fun s => (q₀ s+J (r₀ s))-(q₁ s+J (r₁ s))) := by
    funext s
    simp only [Pi.sub_apply]
    change q₀ s-q₁ s + J.toContinuousLinearMap (r₀ s-r₁ s) =
      (q₀ s+J.toContinuousLinearMap (r₀ s))-(q₁ s+J.toContinuousLinearMap (r₁ s))
    rw [map_sub]
    abel
  let j := J.toContinuousLinearMap
  have hi (r : ℝ → E) (q : ℝ → H) (hr : LocallyIntegrable r volume) (hq : Continuous q) :
      IntervalIntegrable (fun s=>q s+j (r s)) volume 0 t :=
    (hq.intervalIntegrable 0 t).add (intervalIntegrable_iff.mpr
      (j.integrable_comp (intervalIntegrable_iff.mp (locInt_interval _ hr 0 t))))
  have hX : MZRaw.prim (fun s=>q₀ s+J (r₀ s)-(q₁ s+J (r₁ s))) t =
      MZRaw.prim (fun s=>q₀ s+J (r₀ s)) t-MZRaw.prim (fun s=>q₁ s+J (r₁ s)) t :=
    intervalIntegral.integral_sub (hi r₀ q₀ hr₀ hq₀) (hi r₁ q₁ hr₁ hq₁)
  have hR : MZRaw.prim (r₀-r₁) t=MZRaw.prim r₀ t-MZRaw.prim r₁ t :=
    intervalIntegral.integral_sub (locInt_interval _ hr₀ 0 t) (locInt_interval _ hr₁ 0 t)
  have hF : MZRaw.prim (F₀-F₁) t=MZRaw.prim F₀ t-MZRaw.prim F₁ t :=
    intervalIntegral.integral_sub (locInt_interval _ hf₀ 0 t) (locInt_interval _ hf₁ 0 t)
  rw [hfun,hX,hR,hF]
  convert h using 1
  · ext s
    simp only [map_sub,Pi.sub_apply]
  · simp only [Pi.sub_apply,smul_sub]
    change q₀ t-q₁ t-(g₀-g₁)+j
        ((ρ:ℂ) • MZRaw.prim r₀ t-(ρ:ℂ) • MZRaw.prim r₁ t-(MZRaw.prim F₀ t-MZRaw.prim F₁ t)) =
      (q₀ t-g₀+j ((ρ:ℂ) • MZRaw.prim r₀ t-MZRaw.prim F₀ t))-
        (q₁ t-g₁+j ((ρ:ℂ) • MZRaw.prim r₁ t-MZRaw.prim F₁ t))
    simp only [map_sub]
    abel


theorem OriginalFeedbackHistoryOn.unique
    {L : H →ₗ.[ℂ] H} {U : ℝ → H →L[ℂ] H} {J : E →ₗᵢ[ℂ] H} {ρ T : ℝ}
    (hgen : MZRawDyson.GeneratedBy L U) (hL : MZYosida.Dissipative L)
    (hρ : 0<ρ) (hT : 0<T) {g : H} {F r₀ r₁ : ℝ → E} {q₀ q₁ : ℝ → H}
    (h₀ : OriginalFeedbackHistoryOn U J ρ T g F r₀ q₀)
    (h₁ : OriginalFeedbackHistoryOn U J ρ T g F r₁ q₁) :
    (∀ t∈Icc 0 T,q₀ t=q₁ t) ∧ (r₀=ᵐ[volume.restrict (Ioc 0 T)] r₁) := by
  have h : OriginalFeedbackHistoryOn U J ρ T 0 0 (r₀-r₁) (q₀-q₁) := by simpa using h₀.sub h₁
  obtain ⟨hq,_,hr,_,ho,hG⟩ := h
  have he := zero_history_on_finite_window L hL J ρ hρ (q₀-q₁) (r₀-r₁) hq hr ho T hT
    (fun t ht => (hgen _ _).mpr (by simpa [show MZRaw.prim (0 : ℝ → E) t=0 by simp [MZRaw.prim]] using hG t ht))
  have hr := he.2
  rw [restrict_Ioo_eq_restrict_Ioc] at hr
  refine ⟨fun t ht=>sub_eq_zero.mp (he.1 t ht),?_⟩
  filter_upwards [hr] with t ht
  exact sub_eq_zero.mp ht

theorem OriginalFeedbackHistory.on_horizon
    {U : ℝ → H →L[ℂ] H} {J : E →ₗᵢ[ℂ] H} {ρ : ℝ}
    {g : H} {F r : ℝ → E} {q : ℝ → H}
    (h : OriginalFeedbackHistory U J ρ g F r q) (T : ℝ) :
    OriginalFeedbackHistoryOn U J ρ T g F r q :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,fun t ht=>h.2.2.2.2.2 t ht.1⟩

set_option maxHeartbeats 1400000 in
theorem observed_H4_matches_ambient
    (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (ρ T : ℝ) (hT : 0<T) (a : H)
    (q₀ qF : ℝ → H) (r₀ rF F u : ℝ → E) (huC : Continuous u)
    (hInit : OriginalFeedbackHistory U J ρ (feedbackOrthogonalProjection J a) 0 r₀ q₀)
    (hForce : OriginalFeedbackHistoryOn U J ρ T 0 F rF qF)
    (hInput : ∀ t∈Icc 0 T, MZRaw.prim F t=t • J.toContinuousLinearMap.adjoint a+
      (ρ:ℂ) • MZRaw.prim u t-u t)
    (hH4 : u=ᵐ[volume.restrict (Ioc 0 T)] (MZRaw.prim r₀+rF)) :
    ∀ t∈Icc 0 T, u t=J.toContinuousLinearMap.adjoint (MZRaw.prim (feedbackOrbit U a) t) := by
  let j := J.toContinuousLinearMap
  let p := j.adjoint
  let Q := feedbackOrthogonalProjection J
  let q := MZRaw.prim q₀+qF
  let x := fun s=>q s+j (u s)
  have hQ : Continuous q :=
    (locallyIntegrable_continuous_primitive _ hInit.1.locallyIntegrable).add hForce.1
  have hx : Continuous x := hQ.add (j.continuous.comp huC)
  have hu₀ := locallyIntegrable_continuous_primitive r₀ hInit.2.2.1
  have hq₀ := locallyIntegrable_continuous_primitive q₀ hInit.1.locallyIntegrable
  have hp (t : ℝ) (ht : t∈Icc 0 T) :
      MZRaw.prim u t=MZRaw.prim (MZRaw.prim r₀) t+MZRaw.prim rF t := by
    rw [feedback_primitive_congr_window hH4 ht,
      feedback_primitive_add_loc _ _ hu₀.locallyIntegrable hForce.2.2.1]
  have hLift (t : ℝ) (ht : t∈Icc 0 T) : InGeneratorGraph U (MZRaw.prim x t) (x t-t • a) := by
    have h1 := feedback_integrated_initial_source_graph U J hU hc hu h0 ρ hInit t ht.1
    have h2 := hForce.2.2.2.2.2 t ht
    have hQi (b : ℝ → E) (hb : LocallyIntegrable b volume) : IntegrableOn b (Ioc 0 t) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp (locInt_interval b hb 0 t)
    rw [primitive_add_observed J t ht.1 (MZRaw.prim q₀) (MZRaw.prim r₀) hq₀
      (hQi _ hu₀.locallyIntegrable)] at h1
    rw [primitive_add_observed J t ht.1 qF rF hForce.1 (hQi _ hForce.2.2.1)] at h2
    have h3 := generatorGraph_add U h1 h2
    have hX : MZRaw.prim x t =
        (MZRaw.prim (MZRaw.prim q₀) t+j (MZRaw.prim (MZRaw.prim r₀) t))+
        (MZRaw.prim qF t+j (MZRaw.prim rF t)) := by
      change MZRaw.prim (fun s=>q s+J (u s)) t=_
      rw [primitive_add_observed J t ht.1 q u hQ (hQi _ huC.locallyIntegrable),hp t ht]
      have he : MZRaw.prim q t=MZRaw.prim (MZRaw.prim q₀) t+MZRaw.prim qF t :=
        feedback_primitive_add_loc _ _ hq₀.locallyIntegrable hForce.1.locallyIntegrable _
      rw [he,map_add]
      abel
    rw [hX]
    have hR : (ρ:ℂ) • MZRaw.prim (MZRaw.prim r₀) t+((ρ:ℂ) • MZRaw.prim rF t-MZRaw.prim F t) =
        u t-t • p a := by
      rw [← add_sub_assoc,← smul_add,← hp t ht,hInput t ht]
      change _ - (t • p a + _ - u t)=_
      abel
    have hY : x t-t • a = (MZRaw.prim q₀ t-t • Q a+j ((ρ:ℂ) • MZRaw.prim (MZRaw.prim r₀) t))+
       (qF t-0+j ((ρ:ℂ) • MZRaw.prim rF t-MZRaw.prim F t)) := by
      have hQa : Q a + j (p a)=a := by
        change a-j (p a)+j (p a)=a
        abel
      have hQa' : t • a=t • Q a+j (t • p a) := by
        rw [ContinuousLinearMap.map_smul_of_tower,←smul_add,hQa]
      change (MZRaw.prim q₀ t+qF t+j (u t))-t • a=_
      have hhJ : j (u t)-j (t • p a)=j ((ρ:ℂ) • MZRaw.prim (MZRaw.prim r₀) t+
        ((ρ:ℂ) • MZRaw.prim rF t-MZRaw.prim F t)) := by rw [hR,map_sub]
      rw [map_add] at hhJ
      rw [hQa',sub_zero]
      calc
        _ = MZRaw.prim q₀ t-t • Q a+qF t+(j (u t)-j (t • p a)) := by abel
        _ = _ := by rw [hhJ]; abel
    rw [hY]
    exact h3
  have hX := observed_primitive_Cauchy_unique U hU hc hu h0 a x hx T hT hLift
  intro t ht
  have hq (s : ℝ) : p (q s)=0 := by
    change p (MZRaw.prim q₀ s+qF s)=0
    have h0p : p (MZRaw.prim q₀ s)=0 := by
      rw [←feedback_primitive_CLM p _ hInit.1.locallyIntegrable]
      rw [show (fun t=>p (q₀ t))=(fun _ : ℝ => (0:E)) from funext hInit.2.2.2.2.1]
      simp [MZRaw.prim]
    rw [map_add,h0p,hForce.2.2.2.2.1,add_zero]
  have he := congrArg p (hX t ht)
  change p (q t+j (u t))=p (MZRaw.prim (feedbackOrbit U a) t) at he
  rw [map_add,hq t,zero_add] at he
  change p (J (u t))=_ at he
  rwa [feedback_adjoint_isometry_left] at he

set_option maxHeartbeats 1500000 in
theorem observed_H4_ambient_solves
    (L : H →ₗ.[ℂ] H) (U : ℝ → H →L[ℂ] H)
    (hgen : MZRawDyson.GeneratedBy L U) (hL : MZYosida.Dissipative L) (J : E →ₗᵢ[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (ρ T : ℝ) (hρ : 0<ρ) (hT : 0<T) (a : H)
    (q₀ qF : ℝ → H) (r₀ rF F : ℝ → E)
    (hInit : OriginalFeedbackHistory U J ρ (feedbackOrthogonalProjection J a) 0 r₀ q₀)
    (hForce : OriginalFeedbackHistoryOn U J ρ T 0 F rF qF) :
    let u := fun t=>J.toContinuousLinearMap.adjoint (MZRaw.prim (feedbackOrbit U a) t)
    (∀ t∈Icc 0 T, MZRaw.prim F t=t • J.toContinuousLinearMap.adjoint a+
      (ρ:ℂ) • MZRaw.prim u t-u t) →
    u=ᵐ[volume.restrict (Ioc 0 T)] (MZRaw.prim r₀+rF) := by
  let j := J.toContinuousLinearMap
  let p := j.adjoint
  let Q := feedbackOrthogonalProjection J
  let X := MZRaw.prim (feedbackOrbit U a)
  let u := fun t => p (X t)
  let v := fun t => Q (X t)
  let q := v-MZRaw.prim q₀
  let r := u-MZRaw.prim r₀
  change (∀ t∈Icc 0 T, MZRaw.prim F t=t • p a+(ρ:ℂ) • MZRaw.prim u t-u t) →
    u=ᵐ[volume.restrict (Ioc 0 T)] (MZRaw.prim r₀+rF)
  intro hInput
  have hX := locallyIntegrable_continuous_primitive _ (feedbackOrbit_continuous U hU a).locallyIntegrable
  have huC : Continuous u := p.continuous.comp hX
  have hvC : Continuous v := Q.continuous.comp hX
  have hq₀ := locallyIntegrable_continuous_primitive _ hInit.1.locallyIntegrable
  have hr₀ := locallyIntegrable_continuous_primitive _ hInit.2.2.1
  have hq : Continuous q := hvC.sub hq₀
  have hr : Continuous r := huC.sub hr₀
  have hsub (t : ℝ) : v t+j (u t)=X t := by
    change X t-j (p (X t))+j (p (X t))=X t
    abel
  have hCand : OriginalFeedbackHistoryOn U J ρ T 0 F r q := by
    refine ⟨hq,?_,hr.locallyIntegrable,hForce.2.2.2.1,?_,?_⟩
    · change Q (MZRaw.prim (feedbackOrbit U a) 0)-MZRaw.prim q₀ 0=0
      simp [MZRaw.prim]
    · intro t
      change p (Q (X t)-MZRaw.prim q₀ t)=0
      have he : p (MZRaw.prim q₀ t)=0 := by
        rw [← feedback_primitive_CLM p _ hInit.1.locallyIntegrable]
        rw [show (fun s=>p (q₀ s))=(fun _ : ℝ => (0:E)) from funext hInit.2.2.2.2.1]
        simp [MZRaw.prim]
      rw [map_sub,feedbackOrthogonalProjection_orthogonal J,he,sub_zero]
    · intro t ht
      have hA := feedback_ambient_second_primitive_graph U hU hc hu h0 a t ht.1
      have hS := feedback_integrated_initial_source_graph U J hU hc hu h0 ρ hInit t ht.1
      have hL := generatorGraph_sub_smul U hA hS (1:ℝ)
      rw [one_smul,one_smul] at hL
      have hx (s : ℝ) : q s+j (r s)=X s-(MZRaw.prim q₀ s+j (MZRaw.prim r₀ s)) := by
        change v s-MZRaw.prim q₀ s+j (u s-MZRaw.prim r₀ s)=_
        rw [map_sub,← hsub s]
        abel
      have hxI : MZRaw.prim (fun s=>q s+J (r s)) t=
          MZRaw.prim X t-MZRaw.prim (fun s=>MZRaw.prim q₀ s+J (MZRaw.prim r₀ s)) t := by
        rw [show (fun s=>q s+J (r s))=X-(fun s=>MZRaw.prim q₀ s+j (MZRaw.prim r₀ s)) from funext hx]
        exact feedback_primitive_sub_loc _ _ hX.locallyIntegrable
          ((hq₀.add (j.continuous.comp hr₀)).locallyIntegrable) _
      have hyI : q t-0+j ((ρ:ℂ) • MZRaw.prim r t-MZRaw.prim F t) =
          (X t-t • a)-(MZRaw.prim q₀ t-t • Q a+j ((ρ:ℂ) • MZRaw.prim (MZRaw.prim r₀) t)) := by
        have hp : MZRaw.prim r t = MZRaw.prim u t-MZRaw.prim (MZRaw.prim r₀) t :=
          feedback_primitive_sub_loc _ _ huC.locallyIntegrable hr₀.locallyIntegrable t
        have htA : t • a=t • Q a+j (t • p a) := by
          rw [ContinuousLinearMap.map_smul_of_tower,←smul_add]
          congr 1
          change a=a-j (p a)+j (p a)
          abel
        have he : (ρ:ℂ) • MZRaw.prim r t-MZRaw.prim F t =
          u t-t • p a-(ρ:ℂ) • MZRaw.prim (MZRaw.prim r₀) t := by
          rw [hp,smul_sub,hInput t ht]
          change _ - (t • p a+_ -u t)=_
          abel
        rw [sub_zero,he,map_sub,map_sub,htA,←hsub t]
        change v t-MZRaw.prim q₀ t+(j (u t)-j (t • p a)-j ((ρ:ℂ) • MZRaw.prim (MZRaw.prim r₀) t))=_
        abel
      rw [hxI]
      change InGeneratorGraph U _ (q t-0+j ((ρ:ℂ) • MZRaw.prim r t-MZRaw.prim F t))
      rw [hyI]
      exact hL
  have he := (hCand.unique hgen hL hρ hT hForce).2
  filter_upwards [he] with t ht
  change u t=MZRaw.prim r₀ t+rF t
  change u t-MZRaw.prim r₀ t=rF t at ht
  rw [← ht]
  abel

theorem feedback_continuous_window_Lp (f : ℝ → E) (hf : Continuous f) (T : ℝ) :
    ∃ p : L2, Causal p ∧ (p : ℝ → E)=ᵐ[volume.restrict (Ioc 0 T)] f := by
  let F := (Ioc (0:ℝ) T).indicator f
  have hM : MemLp F 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm
      (hf.stronglyMeasurable.indicator measurableSet_Ioc).aestronglyMeasurable).mpr
    have he : (fun s=>‖F s‖^2)=(Ioc (0:ℝ) T).indicator (fun s=>‖f s‖^2) := by
      funext s
      by_cases hs : s∈Ioc (0:ℝ) T <;> simp [F,hs]
    rw [he,integrable_indicator_iff measurableSet_Ioc]
    exact (((hf.norm.pow 2).locallyIntegrable (μ:=volume)).integrableOn_isCompact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  let p := hM.toLp F
  refine ⟨p,?_,?_⟩
  · filter_upwards [hM.coeFn_toLp] with s hs hneg
    rw [hs,show F s=0 from indicator_of_notMem
      (show s∉Ioc (0:ℝ) T from fun hm=> (not_lt_of_ge hneg.le) hm.1) f]
  · filter_upwards [hM.coeFn_toLp.filter_mono (ae_mono Measure.restrict_le_self),
       ae_restrict_mem measurableSet_Ioc] with s hs hmem
    exact hs.trans (indicator_of_mem hmem f)

theorem feedback_primitive_H4_input
    (p₀ : E) (ρ T : ℝ) (u : ℝ → E) (hu : Continuous u) (d F : L2)
    (hd : ∀ t∈Icc 0 T, u t=MZRaw.prim (d : ℝ → E) t)
    (hF : (F : ℝ → E)=ᵐ[volume.restrict (Ioc 0 T)]
      (fun s=>p₀+(ρ:ℂ) • u s-d s)) :
    ∀ t∈Icc 0 T, MZRaw.prim (F : ℝ → E) t=t • p₀+(ρ:ℂ) • MZRaw.prim u t-u t := by
  intro t ht
  rw [feedback_primitive_congr_window hF ht]
  change MZRaw.prim (((fun _=>p₀)+(ρ:ℂ) • u)-(d : ℝ → E)) t=_
  have hu' : Continuous ((fun _ : ℝ=>p₀)+(ρ:ℂ) • u) := by
    change Continuous (fun s=>p₀+(ρ:ℂ) • u s)
    exact continuous_const.add (hu.const_smul (ρ:ℂ))
  rw [feedback_primitive_sub_loc _ _ hu'.locallyIntegrable (lp_locally_integrable d),
    feedback_primitive_add_loc _ _ continuous_const.locallyIntegrable (hu.locallyIntegrable.smul _),
    feedback_primitive_const_smul,←hd t ht]
  simp [MZRaw.prim,intervalIntegral.integral_const]

theorem observed_ambient_window_data
    (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (ρ T : ℝ) (a : H) :
    let p := J.toContinuousLinearMap.adjoint
    let u := fun t=>p (MZRaw.prim (feedbackOrbit U a) t)
    ∃ (d : L2) (F : CausalSpace E), Continuous u ∧ (∀ t, HasDerivAt u (p (feedbackOrbit U a t)) t) ∧
      (∀ t∈Icc 0 T, u t=MZRaw.prim (d : ℝ → E) t) ∧
      (((F : L2) : ℝ → E)=ᵐ[volume.restrict (Ioc 0 T)] (fun s=>p a+(ρ:ℂ) • u s-d s)) := by
  let p := J.toContinuousLinearMap.adjoint
  let x := feedbackOrbit U a
  let u := fun t=>p (MZRaw.prim x t)
  let w := fun t=>p (x t)
  have hx := feedbackOrbit_continuous U hU a
  have huc : Continuous u := p.continuous.comp (locallyIntegrable_continuous_primitive _ hx.locallyIntegrable)
  have hwc : Continuous w := p.continuous.comp hx
  have hfc : Continuous (fun t=>p a+(ρ:ℂ) • u t-w t) :=
    (continuous_const.add (huc.const_smul _)).sub hwc
  obtain ⟨d,_,hd⟩ := feedback_continuous_window_Lp w hwc T
  obtain ⟨F,hFC,hF⟩ := feedback_continuous_window_Lp _ hfc T
  refine ⟨d,⟨F,hFC⟩,huc,?_,?_,?_⟩
  · intro t
    exact (p.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (continuous_primitive_deriv x hx t)
  · intro t ht
    change p (MZRaw.prim x t)=MZRaw.prim (d : ℝ → E) t
    rw [←feedback_primitive_CLM p x hx.locallyIntegrable]
    exact feedback_primitive_congr_window hd.symm ht
  · filter_upwards [hF,hd] with t h₁ h₂
    simpa only [h₂] using h₁


def ObservedH4Solution (ρ T : ℝ) (pa : E) (r₀ : L2)
    (R : CausalSpace E →L[ℂ] L2) (u : ℝ → E) (d : L2) (F : CausalSpace E) : Prop :=
  Continuous u ∧ (∀ t∈Icc 0 T,u t=MZRaw.prim (d : ℝ → E) t) ∧
  (((F : L2) : ℝ → E)=ᵐ[volume.restrict (Ioc 0 T)] (fun s=>pa+(ρ:ℂ) • u s-d s)) ∧
  (u=ᵐ[volume.restrict (Ioc 0 T)] (MZRaw.prim (r₀ : ℝ → E)+(R F : ℝ → E)))

variable (K : Submodule ℂ H) [CompleteSpace K] [K.HasOrthogonalProjection]
local notation "Obs" => (Kᗮ : Type _)
local notation "OF" => Lp Obs 2 (volume : Measure ℝ)
local notation "BC" => ℝ →ᵇ H

set_option maxHeartbeats 1600000 in
theorem original_unrestricted_H4 (L : H →ₗ.[ℂ] H) (U : ℝ → H →L[ℂ] H)
    (hgen : MZRawDyson.GeneratedBy L U) (hU : MZRawDyson.SemigroupOnPositive U)
    (hc : ∀ t≥0,∀ z,‖U t z‖≤‖z‖) (ρ : ℝ) (hρ : 0<ρ) :
    ∃ (S : ℝ → K →L[ℂ] K) (C : CausalSpace Obs →L[ℂ] BC) (R : CausalSpace Obs →L[ℂ] OF),
      MZRawDyson.SemigroupOnPositive S ∧ (∀ t≥0,∀ g,‖S t g‖≤‖g‖) ∧ ‖R‖≤ρ⁻¹ ∧
      (∀ F : CausalSpace Obs, FeedbackRel L (J K) ρ 0 F (C F) (R F)) ∧
      ∀ a : H, let g := Q K a
        ∃ q : BC, ∃ r : OF,
          (∀ t≥0,q t=(S t g:H)) ∧ FeedbackRel L (J K) ρ (g:H) 0 q r ∧
          (a ∈ Kᗮ → r=0) ∧
          ∀ T>0, let p := Kᗮ.orthogonalProjection
            let u := fun t=>p (MZRaw.prim (feedbackOrbit U a) t)
            (∃ (d : OF) (F : CausalSpace Obs), ObservedH4Solution ρ T (p a) r R u d F) ∧
            (∀ t≥0, HasDerivAt u (p (U t a)) t) ∧
            ∀ u' : ℝ → Obs, ∀ (d : OF) (F : CausalSpace Obs),
              ObservedH4Solution ρ T (p a) r R u' d F → ∀ t∈Icc 0 T,u' t=u t := by
  obtain ⟨S,C,R,hS,hcS,_,hR,hforced,hchosen⟩ := original_unrestricted_feedback K L U hgen hU hc ρ hρ
  have hL : MZYosida.Dissipative L := by
    intro v
    simpa using MZRawDyson.actual_generator_shift_dissipative L U hU hgen
      (T:=1) (ω:=0) (by norm_num) (fun t ht z=>by simpa using hc t ht.1 z) v
  have hp : (J K).toContinuousLinearMap.adjoint=Kᗮ.orthogonalProjection := by
    change Kᗮ.subtypeL.adjoint=_
    exact Kᗮ.adjoint_subtypeL
  refine ⟨S,C,R,hS,hcS,hR,hforced,?_⟩
  intro a g
  obtain ⟨q,r,hq,hr,hrel,_⟩ := hchosen g
  refine ⟨q,r,hq,hrel,?_,?_⟩
  · intro ha
    have hg : g=0 := by
      apply Subtype.ext
      exact K.starProjection_apply_eq_zero_iff.mpr ha
    rw [hg,norm_zero,zero_div] at hr
    exact norm_eq_zero.mp (le_antisymm hr (norm_nonneg r))

  have hz : ((0:OF):ℝ → Obs) =ᵐ[volume] 0 := Lp.coeFn_zero Obs 2 volume
  have hg : feedbackOrthogonalProjection (J K) a=(g:H) := by
    change a-J K ((J K).toContinuousLinearMap.adjoint a)=K.starProjection a
    rw [hp]
    change a-Kᗮ.starProjection a=K.starProjection a
    rw [K.starProjection_orthogonal_val]
    abel
  have hInit : OriginalFeedbackHistory U (J K) ρ (feedbackOrthogonalProjection (J K) a) 0 r q :=
    hg ▸ (hrel.history hgen).force_primitive_congr locallyIntegrable_zero
      (fun _ _ => intervalIntegral.integral_congr_ae (hz.mono (fun _ hs _=>hs)))
  intro T hT
  obtain ⟨d,F,huC,huD,hd,hF⟩ := observed_ambient_window_data U (J K) hU.1 ρ T a
  have fHist (f : CausalSpace Obs) := ((hforced f).history hgen).on_horizon T
  have hInput := feedback_primitive_H4_input ((J K).toContinuousLinearMap.adjoint a) ρ T _ huC
    d (F:OF) hd hF
  have hEq := observed_H4_ambient_solves L U hgen hL (J K) hU.1 hc hU.2.2 hU.2.1
    ρ T hρ hT a q (C F) r (R F) F hInit (fHist F) hInput
  rw [←hp]
  refine ⟨⟨d,F,huC,hd,hF,hEq⟩,?_,?_⟩
  · intro t ht
    simpa only [feedbackOrbit,max_eq_left ht] using huD t
  · intro u' d' F' hh
    obtain ⟨hu',hd',hF',he⟩ := hh
    exact observed_H4_matches_ambient U (J K) hU.1 hc hU.2.2 hU.2.1 ρ T hT a q
      (C F') r (R F') F' u' hu' hInit (fHist F')
      (feedback_primitive_H4_input _ ρ T u' hu' d' (F':OF) hd' hF') he

#print axioms original_unrestricted_H4
end MZFeedbackUnrestricted
