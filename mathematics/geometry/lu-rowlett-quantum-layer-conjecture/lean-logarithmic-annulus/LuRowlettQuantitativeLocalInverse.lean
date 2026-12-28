import LuRowlettActualNormalizationAsymptotic
open Set Filter Metric Real
open scoped Topology
namespace LuRowlettLogPotential

/-- Local inverses on a fixed target radius, with a controlled inverse distance
and uniqueness in a larger intrinsic ball. This is the quantitative chart input
to the finite path-lifting argument, not a path-lifting hypothesis. -/
structure QuantitativeCharts {X Y:Type*} [MetricSpace X] [MetricSpace Y]
    (F:X→Y) (K:Set X) (δ:ℝ) where
  inv : X→Y→X
  δpos : 0<δ
  right_inv : ∀ x∈K,∀ y,dist y (F x)<δ → F (inv x y)=y
  center : ∀ x∈K,inv x (F x)=x
  near : ∀ x∈K,∀ y,dist y (F x)<δ → dist (inv x y) x≤2*dist y (F x)
  lipschitz : ∀ x∈K,∀ y z,dist y (F x)<δ → dist z (F x)<δ →
    dist (inv x y) (inv x z)≤2*dist y z
  unique : ∀ x∈K,∀ y,dist y (F x)<δ → ∀ u,dist u x<4*δ → F u=y → u=inv x y

namespace QuantitativeCharts
variable {X Y:Type*} [MetricSpace X] [MetricSpace Y] {F:X→Y} {K:Set X} {δ:ℝ}
    (Q:QuantitativeCharts F K δ)

def domain (_Q:QuantitativeCharts F K δ) : Set (X×Y) := {p|p.1∈K ∧ dist p.2 (F p.1)<δ/4}

theorem inverseContinuousOn : ContinuousOn (fun p : X×Y=>Q.inv p.1 p.2) Q.domain := by
  intro p hp
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨min (δ/4) (ε/4),lt_min (by linarith [Q.δpos]) (by linarith),?_⟩
  intro q hq hdist
  have hx:dist q.1 p.1<min (δ/4) (ε/4):=(le_max_left _ _).trans_lt (by simpa only [Prod.dist_eq] using hdist)
  have hy:dist q.2 p.2<min (δ/4) (ε/4):=(le_max_right _ _).trans_lt (by simpa only [Prod.dist_eq] using hdist)
  have hpx:dist p.2 (F p.1)<δ/4:=hp.2
  have hqx:dist q.2 (F q.1)<δ/4:=hq.2
  have hyq:dist q.2 (F p.1)<δ:=by linarith [dist_triangle q.2 p.2 (F p.1),hy.trans_le (min_le_left _ _),Q.δpos]
  have hnear:dist (Q.inv q.1 q.2) p.1<4*δ:=by
    linarith [dist_triangle (Q.inv q.1 q.2) q.1 p.1,Q.near q.1 hq.1 q.2 (by linarith [Q.δpos]),
      hx.trans_le (min_le_left _ _),Q.δpos]
  have he:=Q.unique p.1 hp.1 q.2 hyq (Q.inv q.1 q.2) hnear (Q.right_inv q.1 hq.1 q.2 (by linarith [Q.δpos]))
  rw [he]
  exact (Q.lipschitz p.1 hp.1 q.2 p.2 hyq (by linarith [Q.δpos])).trans_lt (by linarith [hy.trans_le (min_le_right _ _)])

end QuantitativeCharts
#print axioms QuantitativeCharts.inverseContinuousOn
end LuRowlettLogPotential
