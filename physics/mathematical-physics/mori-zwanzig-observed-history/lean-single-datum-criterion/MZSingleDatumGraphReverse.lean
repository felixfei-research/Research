import MZSingleDatumGraph

open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I
local notation "F2" => HorizonL2 I

theorem finiteFeedbackFamily.range_of_integrated_hidden
    {U : ℝ → H →L[ℂ] H} {J : E →ₗᵢ[ℂ] H} {T : ℝ} (hT : 0<T)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) {g : H}
    (A : FiniteFeedbackFamily U J T g) (a : Friction) (k : F2 T)
    (W : ℝ → H) (hW : Continuous W) (hw0 : W 0=0)
    (hWO : ∀ t, J.toContinuousLinearMap.adjoint (W t)=0)
    (hWG : ∀ t ∈ Icc 0 T, InGeneratorGraph U (primitive W t)
        (W t-t • g+J (primitive (extendHorizon T k) t))) :
    horizonPrimitive T (A.r a) = A.R a k := by
  let Q := primitive (A.q a)
  let Z := Q-W
  let r := primitive (extendHorizon T (A.r a))
  have hQ : Continuous Q := locallyIntegrable_continuous_primitive _ (A.zero_force a).1.locallyIntegrable
  have hr : Continuous r := locallyIntegrable_continuous_primitive _ (A.zero_force a).2.2.1
  have hZ : Continuous Z := hQ.sub hW
  have hV : OriginalFeedbackHistoryOn U J a.1 T 0 (extendHorizon T k) r Z := by
    refine ⟨hZ, by simp [Z,Q,primitive,hw0],hr.locallyIntegrable,
      feedback_lp_locally_integrable _,?_,?_⟩
    · intro t
      change J.toContinuousLinearMap.adjoint (Q t-W t)=0
      rw [map_sub,hWO,sub_zero]
      rw [← feedback_primitive_CLM _ _ (A.zero_force a).1.locallyIntegrable]
      have he : (fun u => J.toContinuousLinearMap.adjoint (A.q a u))=0 :=
        funext (A.zero_force a).2.2.2.2.1
      change primitive (fun s=>J.toContinuousLinearMap.adjoint (A.q a s)) t=0
      rw [he]
      exact intervalIntegral.integral_zero
    · intro t ht
      have hG₁ := (A.zero_force a).integrate_graph hU hc hu h0 t ht
      change InGeneratorGraph U (primitive (fun u=>Q u+J (r u)) t)
        (Q t-t • g+J ((a.1:ℂ) • primitive r t-primitive (primitive (0:ℝ→E)) t)) at hG₁
      have hz0 : primitive (primitive (0:ℝ→E)) t=0 := by
        have hz : primitive (0:ℝ→E)=0 := funext fun _ => intervalIntegral.integral_zero
        rw [hz]
        exact intervalIntegral.integral_zero
      rw [hz0,sub_zero] at hG₁
      have hG := generatorGraph_sub_smul U hG₁ (hWG t ht) (1:ℝ)
      rw [one_smul,one_smul] at hG
      have eqX :
          primitive (fun u=>Q u+J (r u)) t - primitive W t =
            primitive (fun u=>Z u+J (r u)) t := by
        let X : ℝ → H := fun u=> Q u+J (r u)
        have hX : Continuous X := hQ.add (J.continuous.comp hr)
        rw [← primitive_sub_cont X W hX hW]
        congr 1
        ext u
        change Q u+J (r u)-W u = Q u-W u+J (r u)
        abel
      rw [eqX] at hG
      have eqY : Q t-t • g+J ((a.1:ℂ) • primitive r t) -
          (W t-t • g+J (primitive (extendHorizon T k) t)) =
          Z t-0+J ((a.1:ℂ) • primitive r t-primitive (extendHorizon T k) t) := by
        rw [sub_zero,map_sub]
        change _ = Q t-W t+_
        abel
      rw [eqY] at hG
      exact hG
  have hV' := hV.ae_congr (feedback_lp_locally_integrable _)
    (feedback_lp_locally_integrable _) Filter.EventuallyEq.rfl
    ((extendHorizon_ae_local T _).trans (horizonPrimitive_ae T (A.r a)))
  exact finiteFeedbackFamily.readout_eq hT hc h0 hV' (A.zero_init a k)

#print axioms finiteFeedbackFamily.range_of_integrated_hidden
end MZResidue
