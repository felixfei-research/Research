import MZUnrestrictedDatumGraph

open Set Filter MeasureTheory MZResidue
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace MZFeedbackUnrestricted
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "F2" => HorizonL2 E

theorem closedFeedbackFamily.range_of_integrated_hidden
    {U : ℝ → H →L[ℂ] H} {J : E →ₗᵢ[ℂ] H} {T : ℝ} (hT : 0<T)
    {L : H →ₗ.[ℂ] H} (hgen : MZRawDyson.GeneratedBy L U) (hLd : MZYosida.Dissipative L)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) {g : H}
    (A : ClosedFeedbackFamily U J T g) (a : Friction) (k : F2 T)
    (W : ℝ → H) (hW : Continuous W) (hw0 : W 0=0)
    (hWO : ∀ t, J.toContinuousLinearMap.adjoint (W t)=0)
    (hWG : ∀ t ∈ Icc 0 T, InGeneratorGraph U (MZRaw.prim W t)
        (W t-t • g+J (MZRaw.prim (extendHorizon T k) t))) :
    horizonPrimitive T (A.r a) = A.R a k := by
  let Q := MZRaw.prim (A.q a)
  let Z := Q-W
  let r := MZRaw.prim (extendHorizon T (A.r a))
  have hQ : Continuous Q := locallyIntegrable_continuous_primitive _ (A.zero_force a).1.locallyIntegrable
  have hr : Continuous r := locallyIntegrable_continuous_primitive _ (A.zero_force a).2.2.1
  have hZ : Continuous Z := hQ.sub hW
  have hV : OriginalFeedbackHistoryOn U J a.1 T 0 (extendHorizon T k) r Z := by
    refine ⟨hZ, by simp [Z,Q,MZRaw.prim,hw0],hr.locallyIntegrable,
      lp_locally_integrable _,?_,?_⟩
    · intro t
      change J.toContinuousLinearMap.adjoint (Q t-W t)=0
      rw [map_sub,hWO,sub_zero]
      rw [← feedback_primitive_CLM _ _ (A.zero_force a).1.locallyIntegrable]
      have he : (fun u => J.toContinuousLinearMap.adjoint (A.q a u))=0 :=
        funext (A.zero_force a).2.2.2.2.1
      change MZRaw.prim (fun s=>J.toContinuousLinearMap.adjoint (A.q a s)) t=0
      rw [he]
      exact intervalIntegral.integral_zero
    · intro t ht
      have hG₁ := (A.zero_force a).integrate_graph hU hc hu h0 t ht
      change InGeneratorGraph U (MZRaw.prim (fun u=>Q u+J (r u)) t)
        (Q t-t • g+J ((a.1:ℂ) • MZRaw.prim r t-MZRaw.prim (MZRaw.prim (0:ℝ→E)) t)) at hG₁
      have hz0 : MZRaw.prim (MZRaw.prim (0:ℝ→E)) t=0 := by
        have hz : MZRaw.prim (0:ℝ→E)=0 := funext fun _ => intervalIntegral.integral_zero
        rw [hz]
        exact intervalIntegral.integral_zero
      rw [hz0,sub_zero] at hG₁
      have hG := generatorGraph_sub_smul U hG₁ (hWG t ht) (1:ℝ)
      rw [one_smul,one_smul] at hG
      have eqX :
          MZRaw.prim (fun u=>Q u+J (r u)) t - MZRaw.prim W t =
            MZRaw.prim (fun u=>Z u+J (r u)) t := by
        let X : ℝ → H := fun u=> Q u+J (r u)
        have hX : Continuous X := hQ.add (J.continuous.comp hr)
        change MZRaw.prim X t-MZRaw.prim W t=_
        rw [← feedback_primitive_sub_loc X W hX.locallyIntegrable hW.locallyIntegrable]
        congr 1
        ext u
        change Q u+J (r u)-W u = Q u-W u+J (r u)
        abel
      rw [eqX] at hG
      have eqY : Q t-t • g+J ((a.1:ℂ) • MZRaw.prim r t) -
          (W t-t • g+J (MZRaw.prim (extendHorizon T k) t)) =
          Z t-0+J ((a.1:ℂ) • MZRaw.prim r t-MZRaw.prim (extendHorizon T k) t) := by
        rw [sub_zero,map_sub]
        change _ = Q t-W t+_
        abel
      rw [eqY] at hG
      exact hG
  have hV' := hV.ae_congr (lp_locally_integrable _)
    (lp_locally_integrable _) Filter.EventuallyEq.rfl
    ((extendHorizon_ae_local T _).trans (horizonPrimitive_ae T (A.r a)))
  exact closedFeedbackFamily.readout_eq hT hgen hLd hV' (A.zero_init a k)

#print axioms closedFeedbackFamily.range_of_integrated_hidden
end MZFeedbackUnrestricted
