import MZObservedFiniteHistoryDraft
open MeasureTheory Set Filter
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I
local notation "L2" => MeasureTheory.Lp E 2 (volume : Measure ℝ)

theorem feedback_primitive_CLM {A B : Type*} [NormedAddCommGroup A]
    [NormedSpace ℂ A] [CompleteSpace A] [NormedAddCommGroup B]
    [NormedSpace ℂ B] [CompleteSpace B] (L : A →L[ℂ] B)
    (f : ℝ → A) (hf : LocallyIntegrable f volume) (t : ℝ) :
    primitive (fun s=>L (f s)) t=L (primitive f t) :=
  L.intervalIntegral_comp_comm (locInt_interval _ hf 0 t)

theorem feedback_primitive_add_loc {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℂ A] [CompleteSpace A] (f g : ℝ → A)
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume) (t : ℝ) :
    primitive (f+g) t=primitive f t+primitive g t :=
  intervalIntegral.integral_add (locInt_interval _ hf 0 t) (locInt_interval _ hg 0 t)

theorem feedback_primitive_sub_loc {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℂ A] [CompleteSpace A] (f g : ℝ → A)
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume) (t : ℝ) :
    primitive (f-g) t=primitive f t-primitive g t :=
  intervalIntegral.integral_sub (locInt_interval _ hf 0 t) (locInt_interval _ hg 0 t)

theorem feedback_primitive_const_smul {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℂ A] [CompleteSpace A] (c : ℂ) (f : ℝ → A) (t : ℝ) :
    primitive (c • f) t=c • primitive f t :=
  intervalIntegral.integral_smul c f

set_option maxHeartbeats 1200000 in
theorem feedback_integrated_initial_source_graph
    (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (ρ : ℝ)
    {g : H} {q : ℝ → H} {r : ℝ → E} (h : OriginalFeedbackHistory U J ρ g 0 r q)
    (t : ℝ) (ht : 0≤t) :
    InGeneratorGraph U (primitive (fun s=>primitive q s+J (primitive r s)) t)
      (primitive q t-t • g+J ((ρ:ℂ) • primitive (primitive r) t)) := by
  let j := J.toContinuousLinearMap
  let X := fun s=>primitive q s+j (primitive r s)
  let Y := fun s=>q s-g+j ((ρ:ℂ) • primitive r s)
  have hR := locallyIntegrable_continuous_primitive r h.2.2.1
  have hX : Continuous X := (locallyIntegrable_continuous_primitive q h.1.locallyIntegrable).add
    (j.continuous.comp hR)
  have hY : Continuous Y := (h.1.sub continuous_const).add
    (j.continuous.comp (hR.const_smul (ρ:ℂ)))
  have hG (s : ℝ) (hs : s∈Icc 0 t) : InGeneratorGraph U (X s) (Y s) := by
    have he := h.2.2.2.2.2 s hs.1
    rw [primitive_add_observed J s hs.1 q r h.1
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mp
        (locInt_interval _ h.2.2.1 0 s))] at he
    change InGeneratorGraph U (primitive q s+J (primitive r s))
      (q s-g+J ((ρ:ℂ) • primitive r s))
    simpa only [show primitive (0:ℝ→E) s=0 by simp [primitive],sub_zero] using he
  have hOut := generatorGraph_primitive_on_horizon U hU hc hu h0 X Y hX hY t ht hG
  have hE : primitive Y t=primitive q t-t • g+j ((ρ:ℂ) • primitive (primitive r) t) := by
    have hJ : Continuous (fun s=>j ((ρ:ℂ) • primitive r s)) := j.continuous.comp (hR.const_smul _)
    have hQ : Continuous (q-(fun _=>g)) := h.1.sub continuous_const
    change primitive ((q-(fun _=>g))+(fun s=>j ((ρ:ℂ) • primitive r s))) t=_
    rw [feedback_primitive_add_loc _ _ hQ.locallyIntegrable hJ.locallyIntegrable,
      feedback_primitive_sub_loc _ _ h.1.locallyIntegrable continuous_const.locallyIntegrable,
      feedback_primitive_CLM j _ (hR.const_smul (ρ:ℂ)).locallyIntegrable]
    change primitive q t-primitive (fun _=>g) t+j (primitive ((ρ:ℂ) • primitive r) t)=_
    rw [feedback_primitive_const_smul]
    simp [primitive,intervalIntegral.integral_const]
  rw [hE] at hOut
  exact hOut

theorem feedback_ambient_second_primitive_graph
    (U : ℝ → H →L[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (a : H) (t : ℝ) (ht : 0≤t) :
    InGeneratorGraph U (primitive (primitive (feedbackOrbit U a)) t)
      (primitive (feedbackOrbit U a) t-t • a) := by
  let W := feedbackOrbit U a
  have hcW := feedbackOrbit_continuous U hU a
  have hcX := locallyIntegrable_continuous_primitive W hcW.locallyIntegrable
  have hg := generatorGraph_primitive_on_horizon U hU hc hu h0 (primitive W) (fun s=>W s-a)
    hcX (hcW.sub continuous_const) t ht (fun s hs=>by
      simpa [W,feedbackOrbit,max_eq_left hs.1] using feedback_semigroup_primitive_graph U hU hu h0 a s hs.1)
  have hy : primitive (fun s=>W s-a) t=primitive W t-t • a := by
    change primitive (W-(fun _=>a)) t=_
    rw [feedback_primitive_sub_loc _ _ hcW.locallyIntegrable continuous_const.locallyIntegrable]
    simp [W,primitive,intervalIntegral.integral_const]
  rwa [hy] at hg

#print axioms feedback_integrated_initial_source_graph
#print axioms feedback_ambient_second_primitive_graph
end MZResidue
