import FrohlichActualClusterWave
/-! The normalization identity for the finite antisymmetrized and
symmetrized orbit. This treats all permutations simultaneously, not a
pairwise approximation. It is used only with the exact label stabilizer
and support disjointness of the two physical clusters. -/
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock

theorem cluster_orbit_normSq {G:Type*}[Group G][Fintype G][DecidableEq G]
    (H:Finset G)(w:G→ℂ)
    (hSame:∀g h,h∈H→w (g*h)=w g)
    (hZero:∀g h,h∉H→w g=0∨w (g*h)=0):
    ‖∑g:G,w g‖^2=(H.card:ℝ)*∑g:G,‖w g‖^2:=by
  letI : InnerProductSpace ℝ ℂ := InnerProductSpace.rclikeToReal ℂ ℂ
  rw [←real_inner_self_eq_norm_sq]
  simp only [sum_inner,inner_sum]
  have hrow(g:G):∑k:G,inner ℝ (w g) (w k)=(H.card:ℝ)*‖w g‖^2:=by
    rw [←Equiv.sum_comp (Equiv.mulLeft g) (fun k=>inner ℝ (w g) (w k))]
    change ∑h:G,inner ℝ (w g) (w (g*h))=_
    have H1:(fun h:G=>inner ℝ (w g) (w (g*h)))=fun h=>if h∈H then ‖w g‖^2 else 0:=by
      funext h
      by_cases hh:h∈H
      · rw [if_pos hh,hSame g h hh,real_inner_self_eq_norm_sq]
      · rw [if_neg hh]
        rcases hZero g h hh with H|H
        · simp [H]
        · simp [H]
    rw [H1,←Finset.sum_filter]
    rw [show Finset.univ.filter (fun h:G=>h∈H)=H by ext h;simp]
    simp [nsmul_eq_mul]
  rw [Finset.sum_comm]
  simp_rw [hrow]
  rw [Finset.mul_sum]

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.cluster_orbit_normSq
