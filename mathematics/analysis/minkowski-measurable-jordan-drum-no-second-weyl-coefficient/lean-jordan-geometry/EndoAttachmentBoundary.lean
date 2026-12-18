import EndoOpenDoors
noncomputable section
namespace EndoJordan
open Set Filter Metric

theorem interior_union_outside_other {K L : Set Plane} (hL : IsClosed L) {z : Plane}
    (hz : z∉L) (h : z∈interior (K∪L)) : z∈interior K := by
  have H := inter_mem (mem_interior_iff_mem_nhds.mp h) (hL.isOpen_compl.mem_nhds hz)
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset H (fun _ ⟨hu,hn⟩ =>
    hu.resolve_right hn))

/-- Exact surgery on the frontier, once the new shared closed edge and
its two endpoint side exclusions are geometrically checked. -/
theorem frontier_union_door {K L W E : Set Plane} (hK : IsClosed K) (hL : IsClosed L)
    (hmeet : K∩L=W∪E) (hdoor : W⊆interior (K∪L))
    (hends : E⊆(interior (K∪L))ᶜ) :
    frontier (K∪L) = (frontier K ∪ frontier L) \ W := by
  rw [frontier, (hK.union hL).closure_eq, frontier, hK.closure_eq, frontier, hL.closure_eq]
  ext z
  constructor
  · rintro ⟨hu,hn⟩
    have hnK : z∉interior K := fun h => hn (interior_mono subset_union_left h)
    have hnL : z∉interior L := fun h => hn (interior_mono subset_union_right h)
    exact ⟨hu.elim (fun h => Or.inl ⟨h,hnK⟩) (fun h => Or.inr ⟨h,hnL⟩),
       fun h => hn (hdoor h)⟩
  · rintro ⟨hz,hnW⟩
    refine ⟨hz.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1),?_⟩
    intro H
    by_cases hzK : z∈K
    · by_cases hzL : z∈L
      · have h : z∈W∪E := hmeet ▸ ⟨hzK,hzL⟩
        exact hends (h.resolve_left hnW) H
      · exact hz.elim (fun h => h.2 (interior_union_outside_other hL hzL H))
          (fun h => hzL h.1)
    · have H' : z∈interior (L∪K) := by simpa only [union_comm] using H
      exact hz.elim (fun h => hzK h.1)
        (fun h => h.2 (interior_union_outside_other hK hzK H'))

theorem missing_points_exclude_interior {K : Set Plane} {z : Plane} {p : ℕ → Plane}
    (hp : Tendsto p atTop (nhds z)) (hmiss : ∀ n, p n ∉ K) : z ∉ interior K := by
  intro h
  have HH := hp.eventually (mem_interior_iff_mem_nhds.mp h)
  obtain ⟨n,hn⟩ := HH.exists
  exact hmiss n hn

#print axioms frontier_union_door
end EndoJordan
