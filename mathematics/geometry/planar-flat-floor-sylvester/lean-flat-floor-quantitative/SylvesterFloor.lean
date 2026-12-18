import SylvesterMeasure

open Set MeasureTheory
open scoped ENNReal BigOperators
namespace Sylvester

def floorSet : Set Pt := Icc (0:ℝ) 1 ×ˢ ({0}:Set ℝ)

theorem floor_is_segment : floorSet = segment ℝ (0,0) (1,0) := by
  ext z
  constructor
  · rintro ⟨⟨h0,h1⟩,hy⟩
    have hz : z.2 = 0 := mem_singleton_iff.mp hy
    refine ⟨1-z.1,z.1,sub_nonneg.mpr h1,h0,by ring,?_⟩
    exact Prod.ext (by simp) (by simp [hz])
  · rintro ⟨s,t,hs,ht,hst,rfl⟩
    have h1 : t ≤ 1 := by linarith
    exact ⟨⟨by simpa using ht,by simpa using h1⟩,by simp⟩

theorem hull_floor_eq (S : Set Pt) :
    convexHull ℝ (floorSet ∪ S) = convexHull ℝ ({(0,0),(1,0)} ∪ S) := by
  rw [floor_is_segment, ← convexHull_pair]
  apply le_antisymm
  · apply convexHull_min _ (convex_convexHull _ _)
    intro z hz
    rcases hz with hz | hz
    · exact convexHull_mono (show ({(0,0),(1,0)} : Set Pt) ⊆ {(0,0),(1,0)} ∪ S from fun _ h => Or.inl h) hz
    · exact subset_convexHull _ _ (Or.inr hz)
  · apply convexHull_mono
    exact union_subset_union (subset_convexHull _ _) (Subset.rfl)

def floorEvent (z : Fin 3 → Pt) : Prop :=
  ∀ i, z i ∈ frontier (convexHull ℝ (floorSet ∪ Set.range z))

theorem floorEvent_eq (z : Fin 3 → Pt) : floorEvent z ↔ event z := by
  simp only [floorEvent,event,hull_floor_eq]

end Sylvester
