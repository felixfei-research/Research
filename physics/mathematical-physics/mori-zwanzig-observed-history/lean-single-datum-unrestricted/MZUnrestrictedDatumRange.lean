import MZUnrestrictedDatumStrong
import MZUnrestrictedDatumCommutation

open Set Filter MeasureTheory MZResidue
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace MZFeedbackUnrestricted
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "F2" => HorizonL2 E

theorem closedFeedbackFamily.primitive_initial_resolvent_identity
    {U : ℝ → H →L[ℂ] H} {J : E →ₗᵢ[ℂ] H} {T : ℝ} (hT : 0<T)
    {L : H →ₗ.[ℂ] H} (hgen : MZRawDyson.GeneratedBy L U) (hLd : MZYosida.Dissipative L)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) {g : H}
    (A : ClosedFeedbackFamily U J T g) (a b : Friction) :
    horizonPrimitive T (A.r a)-horizonPrimitive T (A.r b) =
      ((b.1-a.1:ℝ):ℂ) • A.R a (horizonPrimitive T (A.r b)) := by
  have hh := congrArg (horizonPrimitiveCLM T)
    (closedFeedbackFamily.initial_resolvent_identity hT hgen hLd A a b)
  rw [map_sub,map_smul] at hh
  change horizonPrimitive T (A.r a)-horizonPrimitive T (A.r b) =
      ((b.1-a.1:ℝ):ℂ) • horizonPrimitive T (A.R a (A.r b)) at hh
  rw [closedFeedbackFamily.primitive_commutes hT hgen hLd hU hc hu h0 A] at hh
  exact hh

theorem closedFeedbackFamily.readout_range_propagates
    {U : ℝ → H →L[ℂ] H} {J : E →ₗᵢ[ℂ] H} {T : ℝ} (hT : 0<T)
    {L : H →ₗ.[ℂ] H} (hgen : MZRawDyson.GeneratedBy L U) (hLd : MZYosida.Dissipative L)
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (h0 : ∀ v,U 0 v=v) {g : H}
    (A : ClosedFeedbackFamily U J T g) (v : Friction→F2 T)
    (hv : ∀ a b, v a-v b = ((b.1-a.1:ℝ):ℂ) • A.R a (v b))
    (a b : Friction) (h : F2 T) (ha : v a=A.R a h) :
    v b=A.R b h := by
  have H1 := hv b a
  have H2 := closedFeedbackFamily.resolvent_identity hT hgen hLd A b a h
  rw [ha] at H1
  exact sub_left_inj.mp (H1.trans H2.symm)


#print axioms closedFeedbackFamily.readout_range_propagates
end MZFeedbackUnrestricted
