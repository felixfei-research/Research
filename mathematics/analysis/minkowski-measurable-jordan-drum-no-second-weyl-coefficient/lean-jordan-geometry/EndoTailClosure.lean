import EndoJordanSizes
import Mathlib.Topology.LocallyFinite
noncomputable section
set_option maxHeartbeats 800000
namespace EndoJordan
open Set Filter Metric
open scoped Topology

theorem closed_union_with_tail {X : Type*} [MetricSpace X] (K : ℕ→Set X) (p : X)
    (hc : ∀ n, IsClosed (K n))
    (ht : ∀ r>0, ∀ᶠ n in atTop, K n ⊆ ball p r) :
    IsClosed ({p} ∪ ⋃ n, K n) := by
  classical
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hxp : x≠p := fun e => hx (Or.inl e)
  have hp : 0<dist x p/2 := half_pos (dist_pos.mpr hxp)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht _ hp)
  have hh : ({p} ∪ ⋃ n : Fin N, K n.val)ᶜ ∈ 𝓝 x :=
    (isClosed_singleton.union (isClosed_iUnion_of_finite fun (n : Fin N) => hc n.val)).isOpen_compl.mem_nhds
      (by
        intro h
        rcases h with h | h
        · exact hx (Or.inl h)
        · obtain ⟨i,hi⟩ := mem_iUnion.mp h
          exact hx (Or.inr (mem_iUnion.mpr ⟨i.val,hi⟩)))
  filter_upwards [hh,ball_mem_nhds x hp] with y hy hy'
  intro H
  rcases H with h | h
  · exact hy (Or.inl h)
  obtain ⟨n,hn⟩ := mem_iUnion.mp h
  by_cases hs : n<N
  · exact hy (Or.inr (mem_iUnion.mpr ⟨⟨n,hs⟩,hn⟩))
  · have H' := mem_ball.mp (hN n (le_of_not_gt hs) hn)
    have U := mem_ball.mp hy'
    have V := dist_triangle x y p
    rw [dist_comm x y] at V
    linarith

theorem closed_incident_rooms_are_closure_of_open_core
    (K : ℕ→Set Plane) (p : Plane)
    (hc : ∀ n, IsClosed (K n)) (ht : ∀ r>0, ∀ᶠ n in atTop, K n ⊆ ball p r)
    (hreg : ∀ n, closure (interior (K n)) = K n)
    (hNE : ∀ n, (K n).Nonempty) :
    closure (interior ({p} ∪ ⋃ n, K n)) = ({p} ∪ ⋃ n, K n) := by
  let Q := {p} ∪ ⋃ n, K n
  have hQ : IsClosed Q := closed_union_with_tail K p hc ht
  have hsub (n : ℕ) : K n⊆Q := fun x hx => Or.inr (mem_iUnion.mpr ⟨n,hx⟩)
  have hK (n : ℕ) : K n ⊆ closure (interior Q) := by
    rw [← hreg n]
    exact closure_mono (interior_mono (hsub n))
  apply le_antisymm (closure_minimal interior_subset hQ)
  intro x hx
  rcases hx with hx | hx
  · subst x
    choose a ha using hNE
    have hA : Tendsto a atTop (𝓝 p) := Metric.tendsto_nhds.mpr fun r hr =>
      (ht r hr).mono fun n hn => hn (ha n)
    exact isClosed_closure.mem_of_tendsto hA (Eventually.of_forall fun n => hK n (ha n))
  · obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact hK n hn

#print axioms closed_incident_rooms_are_closure_of_open_core
end EndoJordan
