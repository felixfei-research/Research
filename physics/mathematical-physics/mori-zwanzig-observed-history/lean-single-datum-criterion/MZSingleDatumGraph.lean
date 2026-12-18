import MZSingleDatumBounded
import MZObservedH4ForwardDraft


open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I
local notation "F2" => HorizonL2 I

theorem finiteFeedbackFamily.integrated_hidden_of_range
    {U : ℝ → H →L[ℂ] H} {J : E →ₗᵢ[ℂ] H} {T : ℝ}
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) {g : H}
    (A : FiniteFeedbackFamily U J T g) (a : Friction) (k : F2 T)
    (hk : horizonPrimitive T (A.r a)=A.R a k) :
    ∃ W : ℝ→H, Continuous W ∧ W 0=0 ∧ (∀ t, J.toContinuousLinearMap.adjoint (W t)=0) ∧
      (∀ t ∈ Icc 0 T, InGeneratorGraph U (primitive W t)
        (W t-t • g+J (primitive (extendHorizon T k) t))) := by
  let W : ℝ→H := fun t => primitive (A.q a) t + A.C a (-k) t
  let j := J.toContinuousLinearMap
  let P := j.adjoint
  let r := fun t => primitive (extendHorizon T (A.r a)) t
  let s := extendHorizon T (A.R a (-k))
  let F := extendHorizon T (-k)
  let Q := primitive (A.q a)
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
  have hrZ (t : ℝ) (ht : t∈ Icc 0 T) : primitive r t+primitive s t=0 := by
    rw [← feedback_primitive_add_loc _ _ hr.locallyIntegrable hSi]
    have hh := feedback_primitive_eq_on_horizon ht hr0
    change _ = _ at hh
    rw [hh]
    exact intervalIntegral.integral_zero
  refine ⟨W,hQ.add hQf,?_,?_,?_⟩
  · change primitive (A.q a) 0+Qf 0=0
    rw [(A.zero_init a (-k)).2.1]
    simp [primitive]
  · intro t
    change P (Q t+Qf t)=0
    rw [map_add]
    have he : (fun u => P (A.q a u))=0 := funext (A.zero_force a).2.2.2.2.1
    rw [← feedback_primitive_CLM P _ (A.zero_force a).1.locallyIntegrable]
    change primitive (fun s=>P (A.q a s)) t+P (Qf t)=0
    rw [he,(A.zero_init a (-k)).2.2.2.2.1 t,add_zero]
    exact intervalIntegral.integral_zero
  · intro t ht
    have hi (u : ℝ→E) (h : LocallyIntegrable u volume) : IntegrableOn u (Ioc 0 t) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp (locInt_interval _ h 0 t)
    have hG₁ := (A.zero_force a).integrate_graph hU hc hu h0 t ht
    change InGeneratorGraph U (primitive (fun u=>Q u+J (r u)) t)
      (Q t-t • g+J ((a.1:ℂ) • primitive r t-primitive (primitive (0:ℝ→E)) t)) at hG₁
    rw [primitive_add_observed J t ht.1 Q r hQ (hi _ hr.locallyIntegrable)] at hG₁
    have hz0 : primitive (primitive (0:ℝ→E)) t=0 := by
      have hz : primitive (0:ℝ→E)=0 := funext fun _ => intervalIntegral.integral_zero
      rw [hz]
      exact intervalIntegral.integral_zero
    rw [hz0,sub_zero] at hG₁
    have hG₂ := (A.zero_init a (-k)).2.2.2.2.2 t ht
    change InGeneratorGraph U (primitive (fun u=>Qf u+J (s u)) t)
      (Qf t-0+J ((a.1:ℂ) • primitive s t-primitive F t)) at hG₂
    rw [primitive_add_observed J t ht.1 Qf s hQf (hi _ hSi),sub_zero] at hG₂
    have hG := generatorGraph_add U hG₁ hG₂
    have hX : primitive Q t+J (primitive r t)+(primitive Qf t+J (primitive s t))=primitive W t := by
      change _ = primitive (Q+(Qf : ℝ→H)) t
      rw [feedback_primitive_add_loc _ _ hQ.locallyIntegrable hQf.locallyIntegrable]
      change primitive Q t+j (primitive r t)+(primitive Qf t+j (primitive s t))=_
      have hzero : j (primitive r t)+j (primitive s t)=0 := by
        rw [← map_add,hrZ t ht,map_zero]
      calc
        _ = primitive Q t+primitive Qf t+(j (primitive r t)+j (primitive s t)) := by abel
        _ = _ := by rw [hzero,add_zero]
    have hY : Q t-t • g+J ((a.1:ℂ) • primitive r t)+
        (Qf t+J ((a.1:ℂ) • primitive s t-primitive F t)) =
          W t-t • g+J (primitive (extendHorizon T k) t) := by
      change Q t-t • g+j ((a.1:ℂ) • primitive r t)+
        (Qf t+j ((a.1:ℂ) • primitive s t-primitive F t)) = _
      rw [show W t=Q t+Qf t from rfl]
      have he : (a.1:ℂ) • primitive r t+((a.1:ℂ) • primitive s t-primitive F t) =
          primitive (extendHorizon T k) t := by
        rw [← add_sub_assoc,← smul_add,hrZ t ht,smul_zero,zero_sub]
        have hp : primitive F t = -primitive (extendHorizon T k) t := by
          apply (feedback_primitive_eq_on_horizon ht (g:= -(extendHorizon T k : ℝ→E)) ?_).trans
          · exact intervalIntegral.integral_neg
          · change (extendHorizon T (-k) : ℝ→E)=ᵐ[_] -(extendHorizon T k : ℝ→E)
            change ((extendHorizonCLM T) (-k) : ℝ→E)=ᵐ[_] -(extendHorizon T k : ℝ→E)
            rw [map_neg]
            exact (Lp.coeFn_neg _).filter_mono (ae_mono Measure.restrict_le_self)
        rw [hp,neg_neg]
      have hej := congrArg j he
      rw [map_add] at hej
      change _ = Q t+Qf t-t • g+j (primitive (extendHorizon T k) t)

      rw [← hej]
      abel
    rw [hX,hY] at hG
    exact hG

#print axioms finiteFeedbackFamily.integrated_hidden_of_range
end MZResidue
