import MZUnrestrictedDatumActual

open Set Filter MeasureTheory MZResidue
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace MZFeedbackUnrestricted
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "F2" => HorizonL2 E
theorem closedFeedbackFamily.explicit_integrated_hidden_of_range
    {U : ℝ → H →L[ℂ] H} {J : E →ₗᵢ[ℂ] H} {T : ℝ}
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) {g : H}
    (A : ClosedFeedbackFamily U J T g) (a : Friction) (k : F2 T)
    (hk : horizonPrimitive T (A.r a)=A.R a k) :
    let W := fun t => MZRaw.prim (A.q a) t+A.C a (-k) t
    Continuous W ∧ (∀ t, J.toContinuousLinearMap.adjoint (W t)=0) ∧
      (∀ t ∈ Icc 0 T, InGeneratorGraph U (MZRaw.prim W t)
        (W t-t • g+J (MZRaw.prim (extendHorizon T k) t))) := by
  let W : ℝ→H := fun t => MZRaw.prim (A.q a) t + A.C a (-k) t
  let j := J.toContinuousLinearMap
  let P := j.adjoint
  let r := fun t => MZRaw.prim (extendHorizon T (A.r a)) t
  let s := extendHorizon T (A.R a (-k))
  let F := extendHorizon T (-k)
  let Q := MZRaw.prim (A.q a)
  let Qf := A.C a (-k)
  have hQ : Continuous Q := locallyIntegrable_continuous_primitive _ (A.zero_force a).1.locallyIntegrable
  have hQf : Continuous (Qf : ℝ→H) := (A.zero_init a (-k)).1
  have hr : Continuous r := locallyIntegrable_continuous_primitive _ (A.zero_force a).2.2.1
  have hSi := (A.zero_init a (-k)).2.2.1
  have hr0 : (r + (s : ℝ→E)) =ᵐ[HorizonMeasure T] 0 := by
    have he := (horizonPrimitive_ae T (A.r a)).symm
    rw [hk] at he
    have hs : (s : ℝ→E)=ᵐ[HorizonMeasure T] -(A.R a k : ℝ→E) := by
      change (extendHorizon T (A.R a (-k)) : ℝ→E)=ᵐ[_] _
      rw [map_neg]
      exact (extendHorizon_ae_local T _).trans (Lp.coeFn_neg _)
    simpa only [add_neg_cancel] using he.add hs
  have hrZ (t : ℝ) (ht : t∈ Icc 0 T) : MZRaw.prim r t+MZRaw.prim s t=0 := by
    rw [← feedback_primitive_add_loc _ _ hr.locallyIntegrable hSi]
    have hh := feedback_primitive_eq_on_horizon ht hr0
    change _ = _ at hh
    rw [hh]
    exact intervalIntegral.integral_zero
  refine ⟨hQ.add hQf,?_,?_⟩
  · intro t
    change P (Q t+Qf t)=0
    rw [map_add]
    have he : (fun u => P (A.q a u))=0 := funext (A.zero_force a).2.2.2.2.1
    rw [← feedback_primitive_CLM P _ (A.zero_force a).1.locallyIntegrable]
    change MZRaw.prim (fun s=>P (A.q a s)) t+P (Qf t)=0
    rw [he,(A.zero_init a (-k)).2.2.2.2.1 t,add_zero]
    exact intervalIntegral.integral_zero
  · intro t ht
    have hi (u : ℝ→E) (h : LocallyIntegrable u volume) : IntegrableOn u (Ioc 0 t) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp (locInt_interval _ h 0 t)
    have hG₁ := (A.zero_force a).integrate_graph hU hc hu h0 t ht
    change InGeneratorGraph U (MZRaw.prim (fun u=>Q u+J (r u)) t)
      (Q t-t • g+J ((a.1:ℂ) • MZRaw.prim r t-MZRaw.prim (MZRaw.prim (0:ℝ→E)) t)) at hG₁
    rw [primitive_add_observed J t ht.1 Q r hQ (hi _ hr.locallyIntegrable)] at hG₁
    have hz0 : MZRaw.prim (MZRaw.prim (0:ℝ→E)) t=0 := by
      have hz : MZRaw.prim (0:ℝ→E)=0 := funext fun _ => intervalIntegral.integral_zero
      rw [hz]
      exact intervalIntegral.integral_zero
    rw [hz0,sub_zero] at hG₁
    have hG₂ := (A.zero_init a (-k)).2.2.2.2.2 t ht
    change InGeneratorGraph U (MZRaw.prim (fun u=>Qf u+J (s u)) t)
      (Qf t-0+J ((a.1:ℂ) • MZRaw.prim s t-MZRaw.prim F t)) at hG₂
    rw [primitive_add_observed J t ht.1 Qf s hQf (hi _ hSi),sub_zero] at hG₂
    have hG := generatorGraph_add U hG₁ hG₂
    have hX : MZRaw.prim Q t+J (MZRaw.prim r t)+(MZRaw.prim Qf t+J (MZRaw.prim s t))=MZRaw.prim W t := by
      change _ = MZRaw.prim (Q+(Qf : ℝ→H)) t
      rw [feedback_primitive_add_loc _ _ hQ.locallyIntegrable hQf.locallyIntegrable]
      change MZRaw.prim Q t+j (MZRaw.prim r t)+(MZRaw.prim Qf t+j (MZRaw.prim s t))=_
      have hzero : j (MZRaw.prim r t)+j (MZRaw.prim s t)=0 := by
        rw [← map_add,hrZ t ht,map_zero]
      calc
        _ = MZRaw.prim Q t+MZRaw.prim Qf t+(j (MZRaw.prim r t)+j (MZRaw.prim s t)) := by abel
        _ = _ := by rw [hzero,add_zero]
    have hY : Q t-t • g+J ((a.1:ℂ) • MZRaw.prim r t)+
        (Qf t+J ((a.1:ℂ) • MZRaw.prim s t-MZRaw.prim F t)) =
          W t-t • g+J (MZRaw.prim (extendHorizon T k) t) := by
      change Q t-t • g+j ((a.1:ℂ) • MZRaw.prim r t)+
        (Qf t+j ((a.1:ℂ) • MZRaw.prim s t-MZRaw.prim F t)) = _
      rw [show W t=Q t+Qf t from rfl]
      have he : (a.1:ℂ) • MZRaw.prim r t+((a.1:ℂ) • MZRaw.prim s t-MZRaw.prim F t) =
          MZRaw.prim (extendHorizon T k) t := by
        rw [← add_sub_assoc,← smul_add,hrZ t ht,smul_zero,zero_sub]
        have hp : MZRaw.prim F t = -MZRaw.prim (extendHorizon T k) t := by
          apply (feedback_primitive_eq_on_horizon ht (g:= -(extendHorizon T k : ℝ→E)) ?_).trans
          · exact intervalIntegral.integral_neg
          · change (extendHorizon T (-k) : ℝ→E)=ᵐ[_] -(extendHorizon T k : ℝ→E)
            change ((extendHorizonCLM T) (-k) : ℝ→E)=ᵐ[_] -(extendHorizon T k : ℝ→E)
            rw [map_neg]
            exact (Lp.coeFn_neg _).filter_mono (ae_mono Measure.restrict_le_self)
        rw [hp,neg_neg]
      have hej := congrArg j he
      rw [map_add] at hej
      change _ = Q t+Qf t-t • g+j (MZRaw.prim (extendHorizon T k) t)

      rw [← hej]
      abel
    rw [hX,hY] at hG
    exact hG

theorem DatumDysonMotion.explicit_integrated_hidden
    {L : H →ₗ.[ℂ] H} {J : E →ₗᵢ[ℂ] H} {U : ℝ → H →L[ℂ] H}
    {T : ℝ} {g : H} {h : ℝ→E}
    (hL : L.IsClosed) (hPL : (datumObservedOperator L J).IsClosable)
    (hU : MZRawDyson.SemigroupOnPositive U) (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hgen : MZRawDyson.GeneratedBy L U)
    (hT : 0<T) (hg : J.toContinuousLinearMap.adjoint g=0)
    (M : DatumDysonMotion L J U T g h) (hhl : LocallyIntegrable h volume) :
    let W := MZRaw.prim (fun t => M.w (MZRawDyson.cutTime T t))
    Continuous W ∧ (∀ t,J.toContinuousLinearMap.adjoint (W t)=0) ∧
      (∀ t∈Icc 0 T, InGeneratorGraph U (MZRaw.prim W t) (W t-t • g+J (MZRaw.prim (MZRaw.prim h) t))) := by
  let j := J.toContinuousLinearMap
  let p := j.adjoint
  let cl := MZRawDyson.cutTime T
  let w := fun t=>M.w (cl t)
  have hwc : Continuous w := M.continuous_w.comp_continuous (observed_cutTime_continuous T)
    (observed_cutTime_mem T hT.le)
  have hsame (t) (ht : t∈Icc 0 T) : w t=M.w t := by simp [w,cl,observed_cutTime_eq T t ht]
  have hi : IntegrableOn (fun s=>j (h s)) (Ioc 0 T) := j.integrable_comp M.integrable_h
  have heq (t) (ht : t∈Icc 0 T) : w t=U t g-MZRawDyson.forcingU U (fun s=>j (h s)) t :=
    (hsame t ht).trans (M.equation t ht)
  have hG (t) (ht : t∈Icc 0 T) :
      (MZRaw.prim w t,w t-g+j (MZRaw.prim h t))∈L.graph := by
    have hraw := MZRawDyson.dyson_integrated_graph L hL U hU hgen hT (C:=1) (by norm_num)
      (fun s hs v=>by simpa using hc s hs.1 v) g w _ hi heq t ht
    change (MZRaw.prim w t,w t-g+MZRaw.prim (fun s=>j (h s)) t)∈L.graph at hraw
    have hInt : IntervalIntegrable h volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
        (M.integrable_h.mono_set (Ioc_subset_Ioc_right ht.2))
    have he : MZRaw.prim (fun s => j (h s)) t=j (MZRaw.prim h t) := by
      unfold MZRaw.prim
      rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
      exact j.integral_comp_comm ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp hInt)
    rwa [he] at hraw
  have hO (t) (ht : t∈Icc 0 T) : p (w t)=0 := by
    have hs : Ioc (0:ℝ) t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
    have hObs := datumObserved_graph_of_generator L J (hG t ht)
    have hObsC : (MZRaw.prim w t,p (w t-g+j (MZRaw.prim h t))) ∈
        (datumObservedOperator L J).closure.graph := by
      rw [← hPL.graph_closure_eq_closure_graph]
      exact (Submodule.le_topologicalClosure _) hObs
    have hE : (MZRaw.prim w t,MZRaw.prim h t)∈(datumObservedOperator L J).closure.graph := by
      apply datumObserved_integrate_closed L J hPL w h t ht.1
        (hwc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) (M.integrable_h.mono_set hs)
      filter_upwards [ae_mono (Measure.restrict_mono hs le_rfl) M.graph_output,
        ae_restrict_mem (μ:=volume) (s:=Ioc 0 t) measurableSet_Ioc] with s hG' hst
      rw [hsame s ⟨hst.1.le,hst.2.trans ht.2⟩]
      exact hG'
    have hY : p (w t-g+j (MZRaw.prim h t))=MZRaw.prim h t := by
      let F := (datumObservedOperator L J).closure
      obtain ⟨u,hu,hy⟩ := F.mem_graph_iff.mp hObsC
      obtain ⟨v,hv,hz⟩ := F.mem_graph_iff.mp hE
      have e : u=v := Subtype.ext (hu.trans hv.symm)
      exact hy.symm.trans (e ▸ hz)
    have hPJ : p (j (MZRaw.prim h t))=MZRaw.prim h t := by
      exact feedback_adjoint_isometry_left J _
    rw [map_add,map_sub,hg,sub_zero,hPJ] at hY
    exact add_right_cancel (by simpa only [zero_add] using hY : p (w t)+MZRaw.prim h t=0+MZRaw.prim h t)
  have hOall (t : ℝ) : p (w t)=0 := by
    have hc' := observed_cutTime_mem T hT.le t
    change p (M.w (cl t))=0
    rw [← hsame (cl t) hc']
    exact hO _ hc'
  let W := MZRaw.prim w
  have hW : Continuous W := locallyIntegrable_continuous_primitive _ hwc.locallyIntegrable
  have hk : ∀ t, p (W t)=0 := by
    intro t
    change p (MZRaw.prim w t)=0
    rw [← feedback_primitive_CLM p _ hwc.locallyIntegrable,show (fun t=>p (w t))=0 from funext hOall]
    exact intervalIntegral.integral_zero
  refine ⟨hW,hk,?_⟩
  intro t ht
  let V := fun s=>w s-g+j (MZRaw.prim h s)
  have hV : Continuous V := (hwc.sub continuous_const).add
    (j.continuous.comp (locallyIntegrable_continuous_primitive _ hhl))
  have hgc := generatorGraph_primitive_on_horizon U hU.1 hc hU.2.2 hU.2.1 W
    V hW hV t ht.1 (fun s hs=>(hgen _ _).mp (hG s ⟨hs.1,hs.2.trans ht.2⟩))
  have hY : MZRaw.prim V t=W t-t • g+j (MZRaw.prim (MZRaw.prim h) t) := by
    let Y := fun s=>w s-g
    let Z := fun s=>j (MZRaw.prim h s)
    have hY : Continuous Y := hwc.sub continuous_const
    have hZ : Continuous Z := j.continuous.comp (locallyIntegrable_continuous_primitive _ hhl)
    change MZRaw.prim (Y+Z) t=_
    rw [feedback_primitive_add_loc _ _ hY.locallyIntegrable hZ.locallyIntegrable]
    rw [feedback_primitive_CLM j _ (locallyIntegrable_continuous_primitive _ hhl).locallyIntegrable]
    change MZRaw.prim (w-(fun _=>g)) t+_ = _
    rw [feedback_primitive_sub_loc _ _ hwc.locallyIntegrable continuous_const.locallyIntegrable]
    simp [W,MZRaw.prim,intervalIntegral.integral_const]
  change InGeneratorGraph U (MZRaw.prim W t) (MZRaw.prim V t) at hgc
  rw [hY] at hgc
  exact hgc

theorem closedFeedbackOrbitFamily_exists
    (K : Submodule ℂ H) [CompleteSpace K] [K.HasOrthogonalProjection]
    (L : H →ₗ.[ℂ] H) (U : ℝ → H →L[ℂ] H)
    (hgen : MZRawDyson.GeneratedBy L U) (hU : MZRawDyson.SemigroupOnPositive U)
    (hc : ∀ t≥0,∀ z,‖U t z‖≤‖z‖) (T : ℝ) (g : K) :
    ∃ (A : ClosedFeedbackFamily U (J K) T (g:H)) (S : Friction → ℝ → K →L[ℂ] K),
      (∀ a, MZRawDyson.SemigroupOnPositive (S a)) ∧
      (∀ a,∀ t≥0,∀ x,‖S a t x‖≤‖x‖) ∧
      ∀ a,∀ t≥0,A.q a t=(S a t g:H) := by
  choose S C R hS hcS hC hR hForced hInit using fun a : Friction =>
    original_unrestricted_feedback K L U hgen hU hc a.1 a.2
  choose q r hq hr hrel hgenInit using fun a : Friction => hInit a g
  let Rt (a : Friction) : HorizonL2 (Kᗮ : Type _) T →L[ℂ] HorizonL2 (Kᗮ : Type _) T :=
    (restrictHorizonCLM T).comp ((R a).comp (extendHorizonCausal T))
  let Ct (a : Friction) : HorizonL2 (Kᗮ : Type _) T →L[ℂ] (ℝ →ᵇ H) :=
    (C a).comp (extendHorizonCausal T)
  refine ⟨⟨Rt,Ct,fun a=>restrictHorizon T (r a),q,?_,?_,?_,?_⟩,S,hS,hcS,hq⟩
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

end MZFeedbackUnrestricted
