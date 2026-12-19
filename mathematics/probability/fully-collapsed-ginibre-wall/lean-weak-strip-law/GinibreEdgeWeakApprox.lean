import GinibreEdgeWeakAlgebra
import Mathlib.Topology.ContinuousMap.Weierstrass

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Real Polynomial
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 3600000

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [HasOuterApproxClosed X] [BorelSpace X]

lemma stripClamp_error (M a b : ℝ) (hb : |b| ≤ M) :
    |max (-M) (min M a) - b| ≤ |a-b| := by
  have hb' := abs_le.mp hb
  by_cases ha : a ≤ M
  · rw [min_eq_right ha]
    by_cases hL : -M ≤ a
    · rw [max_eq_right hL]
    · rw [max_eq_left (le_of_not_ge hL),abs_of_nonpos (by linarith : -M-b ≤ 0),
        abs_of_nonpos (by linarith : a-b ≤ 0)]
      linarith
  · rw [min_eq_left (le_of_not_ge ha),max_eq_right (by linarith [abs_nonneg b]),
      abs_of_nonneg (by linarith : 0 ≤ M-b),abs_of_nonneg (by linarith : 0 ≤ a-b)]
    linarith

lemma stripWeakAlgebra_compact_approx {I : Type*} {l : Filter I}
    (μ : I → ProbabilityMeasure (SWS (X:=X))) (ν : ProbabilityMeasure (SWS (X:=X)))
    (h : ∀ f : BoundedContinuousFunction X NNReal,
      Tendsto (fun i => ∫ x, stripWeakProbe f x ∂(μ i : Measure (SWS (X:=X)))) l
        (𝓝 (∫ x, stripWeakProbe f x ∂(ν : Measure (SWS (X:=X))))))
    (K : Set (SWS (X:=X))) (hK : IsCompact K)
    (F : BoundedContinuousFunction (SWS (X:=X)) ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ g ∈ stripWeakAlgebra (X:=X),
      (∀ x ∈ K, ‖g x-F x‖ < ε) ∧ (∀ x, ‖g x‖ ≤ ‖F‖+ε) := by
  obtain ⟨g,hg,happrox⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
    (stripWeakAlgebra_separates (X:=X)) F.toContinuousMap hK (ε := ε/2) (by positivity)
  obtain ⟨⟨M,hM,hgb⟩,_⟩ := stripWeakAlgebra_bounded_and_convergent μ ν h hg
  let clamp := fun x : ℝ => max (-‖F‖) (min ‖F‖ x)
  have hcl : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclb (x) : |clamp x| ≤ ‖F‖ := by
    rw [abs_le]
    exact ⟨le_max_left _ _,max_le (by linarith [norm_nonneg F]) (min_le_left _ _)⟩
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-M) M clamp hcl.continuousOn
    (ε/2) (by positivity)
  refine ⟨Polynomial.aeval g p,?_ ,?_ ,?_⟩
  · let g' : stripWeakAlgebra (X:=X) := ⟨g,hg⟩
    have hh := (Polynomial.aeval g' p : stripWeakAlgebra (X:=X)).property
    simpa only [Polynomial.aeval_subalgebra_coe] using hh
  · intro x hx
    have hx' : g x ∈ Icc (-M) M := abs_le.mp (by simpa [Real.norm_eq_abs] using hgb x)
    have hb : |F x| ≤ ‖F‖ := by simpa [Real.norm_eq_abs] using F.norm_coe_le_norm x
    have h1 := hp (g x) hx'
    have h2 := (stripClamp_error ‖F‖ (g x) (F x) hb).trans_lt
      (show |g x-F x| < ε/2 from by simpa [Real.norm_eq_abs] using happrox x hx)
    rw [Polynomial.aeval_continuousMap_apply,Real.norm_eq_abs]
    calc
      |p.eval (g x)-F x| ≤ |p.eval (g x)-clamp (g x)| + |clamp (g x)-F x| :=
        abs_sub_le _ _ _
      _ < ε := by linarith
  · intro x
    have hx' : g x ∈ Icc (-M) M := abs_le.mp (by simpa [Real.norm_eq_abs] using hgb x)
    rw [Polynomial.aeval_continuousMap_apply,Real.norm_eq_abs]
    have h1 := abs_sub_le (p.eval (g x)) (clamp (g x)) 0
    rw [sub_zero,sub_zero] at h1
    linarith [hp (g x) hx',hclb (g x)]

end
end GinibreWall
