import MZSingleDatumStrongLimit

open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I
local notation "F2" => HorizonL2 I

theorem finiteFeedbackFamily.primitive_initial_resolvent_identity
    {U : ℝ → H →L[ℂ] H} {J : E →ₗᵢ[ℂ] H} {T : ℝ} (hT : 0<T)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) {g : H}
    (A : FiniteFeedbackFamily U J T g) (a b : Friction) :
    horizonPrimitive T (A.r a)-horizonPrimitive T (A.r b) =
      ((b.1-a.1:ℝ):ℂ) • A.R a (horizonPrimitive T (A.r b)) := by
  have hh := congrArg (horizonPrimitiveCLM T)
    (finiteFeedbackFamily.initial_resolvent_identity hT hc h0 A a b)
  rw [map_sub,map_smul] at hh
  change horizonPrimitive T (A.r a)-horizonPrimitive T (A.r b) =
      ((b.1-a.1:ℝ):ℂ) • horizonPrimitive T (A.R a (A.r b)) at hh
  rw [finiteFeedbackFamily.primitive_commutes hT hU hc hu h0 A] at hh
  exact hh

theorem finiteFeedbackFamily.readout_range_propagates
    {U : ℝ → H →L[ℂ] H} {J : E →ₗᵢ[ℂ] H} {T : ℝ} (hT : 0<T)
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (h0 : ∀ v,U 0 v=v) {g : H}
    (A : FiniteFeedbackFamily U J T g) (v : Friction→F2 T)
    (hv : ∀ a b, v a-v b = ((b.1-a.1:ℝ):ℂ) • A.R a (v b))
    (a b : Friction) (h : F2 T) (ha : v a=A.R a h) :
    v b=A.R b h := by
  have H1 := hv b a
  have H2 := finiteFeedbackFamily.resolvent_identity hT hc h0 A b a h
  rw [ha] at H1
  exact sub_left_inj.mp (H1.trans H2.symm)


#print axioms finiteFeedbackFamily.readout_range_propagates
end MZResidue
