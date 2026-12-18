import SylvesterSplit
import SylvesterProbability

open Set MeasureTheory
namespace SylvesterTriangle

theorem apex_outside_height_interior (p : P2) :
    p ∉ interior {q : P2 | q.2 ≤ p.2} := by
  intro hs
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hs)
  let q : P2 := (p.1,p.2+ε/2)
  have hq : q ∈ Metric.ball p ε := by
    change dist q p < ε
    rw [Prod.dist_eq,max_lt_iff]
    exact ⟨by simp [q,hε],by simp [q,Real.dist_eq,abs_of_nonneg hε.le]; linarith⟩
  have hh := hb hq
  change p.2+ε/2 ≤ p.2 at hh
  linarith

theorem apex_frontier (a z : ℝ) (hz : 0 < z) (S : Set P2)
    (hS : S ⊆ cylinder z) :
    (a*z,z) ∈ frontier (convexHull ℝ (S ∪ {(0,0),(1,0),(a*z,z)})) := by
  have hHull : convexHull ℝ (S ∪ {(0,0),(1,0),(a*z,z)}) ⊆ cylinder z := by
    apply convexHull_min _ (cylinder_convex z)
    rintro p (hp|hp)
    · exact hS hp
    · rcases (show p=(0,0) ∨ p=(1,0) ∨ p=(a*z,z) by
        simpa only [mem_insert_iff,mem_singleton_iff] using hp) with rfl|rfl|rfl
      · exact ⟨le_rfl,hz.le⟩
      · exact ⟨le_rfl,hz.le⟩
      · exact ⟨hz.le,le_rfl⟩
  exact ⟨subset_closure (subset_convexHull ℝ _ (Or.inr (by simp))),
    fun h => apex_outside_height_interior (a*z,z)
      (interior_mono (fun p hp => (hHull hp).2) h)⟩

theorem triangle_interior_blocks (a z : ℝ) (hz : 0 < z) (S : Set P2)
    (h : S ⊆ frontier (convexHull ℝ (S ∪ {(0,0),(1,0),(a*z,z)}))) :
    Disjoint S (openMiddle a z) := by
  rw [Set.disjoint_left]
  intro p hp hm
  have hi := openMiddle_subset_interior a z hm
  rw [middle_eq_hull a z hz] at hi
  exact (h hp).2 (interior_mono (convexHull_mono fun _ h => Or.inr h) hi)

theorem sample_success_iff_cap_success (a z : ℝ) (hz : 0 < z) (S : Set P2)
    (hg : S ⊆ cylinder z ∩ (openLeft a ∪ openMiddle a z ∪ openRight a z)) :
    let U := S ∩ openLeft a
    let V := S ∩ openRight a z
    let H := convexHull ℝ (S ∪ {(0,0),(1,0),(a*z,z)})
    insert (a*z,z) S ⊆ frontier H ↔
      Disjoint S (openMiddle a z) ∧
        U ⊆ frontier (leftHull a z U) ∧ V ⊆ frontier (rightHull a z V) := by
  intro U V H
  have hU : U ⊆ cylinder z ∩ openLeft a := fun _ hp => ⟨(hg hp.1).1,hp.2⟩
  have hV : V ⊆ cylinder z ∩ openRight a z := fun _ hp => ⟨(hg hp.1).1,hp.2⟩
  have hgeom := highest_split_pointwise a z hz U V hU hV
  have hcover (hD : Disjoint S (openMiddle a z)) : S = U ∪ V := by
    apply Subset.antisymm _ (union_subset inter_subset_left inter_subset_left)
    intro p hp
    rcases (hg hp).2 with (hl|hm)|hr
    · exact Or.inl ⟨hp,hl⟩
    · exact False.elim (Set.disjoint_left.mp hD hp hm)
    · exact Or.inr ⟨hp,hr⟩
  constructor
  · intro h
    have hS : S ⊆ frontier H := fun _ hp => h (Or.inr hp)
    have hD := triangle_interior_blocks a z hz S hS
    have ht : ((U ∪ V) ⊆ frontier (convexHull ℝ ((U ∪ V) ∪ {(0,0),(1,0),(a*z,z)}))) := by
      rw [← hcover hD]; exact hS
    exact ⟨hD,hgeom.mp ht⟩
  · rintro ⟨hD,h⟩
    have ht := hgeom.mpr h
    have hS : S ⊆ frontier H := by
      rw [← hcover hD] at ht
      exact ht
    rintro p (hp|hp)
    · subst p
      exact apex_frontier a z hz S (fun p hp => (hg hp).1)
    · exact hS hp

end SylvesterTriangle
