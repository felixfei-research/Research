import GinibreEdgeWeakActualProbe

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Real
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 2000000

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
abbrev SWS := StripWeakState X

def stripWeakAlgebra : Subalgebra ℝ C(SWS (X:=X), ℝ) := stripLaplaceAlgebra

lemma stripWeakAlgebra_separates [HasOuterApproxClosed X] [BorelSpace X] :
    (stripWeakAlgebra (X:=X)).SeparatesPoints := stripLaplaceObservable_separates

lemma stripWeakAlgebra_span : (stripWeakAlgebra (X:=X)).toSubmodule =
    Submodule.span ℝ (Set.range (stripWeakProbe (X:=X))) := stripLaplaceAlgebra_eq_span

lemma stripWeakProbe_norm_le (f : BoundedContinuousFunction X NNReal) (x : SWS (X:=X)) :
    ‖stripWeakProbe f x‖ ≤ 1 := by
  change ‖Real.exp (-(∫ y, (f y : ℝ) ∂((show FiniteMeasure X from x) : Measure X)))‖ ≤ 1
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
  exact neg_nonpos.mpr (integral_nonneg (fun y => (f y).2))

lemma stripWeakAlgebra_bounded_and_convergent {I : Type*} {l : Filter I}
    (μ : I → ProbabilityMeasure (SWS (X:=X))) (ν : ProbabilityMeasure (SWS (X:=X)))
    (h : ∀ f : BoundedContinuousFunction X NNReal,
      Tendsto (fun i => ∫ x, stripWeakProbe f x ∂(μ i : Measure (SWS (X:=X)))) l
        (𝓝 (∫ x, stripWeakProbe f x ∂(ν : Measure (SWS (X:=X))))))
    {g : C(SWS (X:=X),ℝ)} (hg : g ∈ stripWeakAlgebra (X:=X)) :
    (∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖g x‖ ≤ M) ∧
      Tendsto (fun i => ∫ x, g x ∂(μ i : Measure (SWS (X:=X)))) l
        (𝓝 (∫ x, g x ∂(ν : Measure (SWS (X:=X))))) := by
  have hs : g ∈ Submodule.span ℝ (Set.range (stripWeakProbe (X:=X))) :=
    (stripWeakAlgebra_span (X:=X)) ▸ (show g ∈ (stripWeakAlgebra (X:=X)).toSubmodule from hg)
  let good (g : C(SWS (X:=X),ℝ)) :=
    (∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖g x‖ ≤ M) ∧
      Tendsto (fun i => ∫ x, g x ∂(μ i : Measure (SWS (X:=X)))) l
        (𝓝 (∫ x, g x ∂(ν : Measure (SWS (X:=X)))))
  change good g
  refine Submodule.span_induction (p := fun g _ => good g) ?_ ?_ ?_ ?_ hs
  · rintro _ ⟨f,rfl⟩
    exact ⟨⟨1,by norm_num,stripWeakProbe_norm_le f⟩,h f⟩
  · exact ⟨⟨0,by norm_num,by simp⟩,by simp; exact tendsto_const_nhds⟩
  · intro u v hu hv hu' hv'
    rcases hu' with ⟨⟨U,hU,hUb⟩,hUT⟩
    rcases hv' with ⟨⟨V,hV,hVb⟩,hVT⟩
    refine ⟨⟨U+V,add_nonneg hU hV,fun x => (norm_add_le _ _).trans (add_le_add (hUb x) (hVb x))⟩,?_⟩
    have Iu (m : ProbabilityMeasure (SWS (X:=X))) : Integrable u (m : Measure (SWS (X:=X))) :=
      Integrable.of_bound u.continuous.measurable.aestronglyMeasurable U (Eventually.of_forall hUb)
    have Iv (m : ProbabilityMeasure (SWS (X:=X))) : Integrable v (m : Measure (SWS (X:=X))) :=
      Integrable.of_bound v.continuous.measurable.aestronglyMeasurable V (Eventually.of_forall hVb)
    have he (m : ProbabilityMeasure (SWS (X:=X))) : (∫ x, (u+v) x ∂(m : Measure (SWS (X:=X)))) = _ :=
      integral_add (Iu m) (Iv m)
    simp_rw [he]
    exact hUT.add hVT
  · intro r u hu hu'
    rcases hu' with ⟨⟨U,hU,hUb⟩,hUT⟩
    refine ⟨⟨‖r‖*U,mul_nonneg (norm_nonneg _) hU,fun x => ?_⟩,?_⟩
    · change ‖r * u x‖ ≤ _
      rw [norm_mul]
      gcongr
      exact hUb x
    · have he (m : ProbabilityMeasure (SWS (X:=X))) : (∫ x, (r • u) x ∂(m : Measure (SWS (X:=X)))) =
        r * ∫ x, u x ∂(m : Measure (SWS (X:=X))) := integral_const_mul _ _
      simp_rw [he]
      exact hUT.const_mul r

end
end GinibreWall
