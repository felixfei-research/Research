import EndoPhysicalRoomExcess
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

def endoSideWindow (a b : ℝ) (X Y : Set ℝ) : Set (ℝ×ℝ) :=
  {z | ((z.1=0 ∨ z.1=a) ∧ z.2∈Y) ∨ ((z.2=0 ∨ z.2=b) ∧ z.1∈X)}

theorem endo_sideWindow_measurable {a b : ℝ} {X Y : Set ℝ} (hX : MeasurableSet X) (hY : MeasurableSet Y) :
    MeasurableSet (endoSideWindow a b X Y) := by
  exact (((measurable_fst (measurableSet_singleton 0)).union (measurable_fst (measurableSet_singleton a))).inter
    (measurable_snd hY)).union (((measurable_snd (measurableSet_singleton 0)).union
    (measurable_snd (measurableSet_singleton b))).inter (measurable_fst hX))

theorem endo_side_vertical_bound {a b e : ℝ} {X Y : Set ℝ} (hX : MeasurableSet X) (hY : MeasurableSet Y) :
    endoBoundaryVertical b e (endoSideWindow a b X Y)≤ volume Y := by
  unfold endoBoundaryVertical
  rw [Measure.map_apply (by fun_prop) (endo_sideWindow_measurable hX hY)]
  refine le_trans (Measure.restrict_le_self _) ?_
  have HS : (fun y : ℝ => (e,y)) ⁻¹' endoSideWindow a b X Y ⊆ Y ∪ ({0,b}:Set ℝ) := by
    intro y hy
    rcases hy with H|H
    · exact Or.inl H.2
    · exact Or.inr H.1
  apply (measure_mono HS).trans
  apply (measure_union_le _ _).trans
  have hzero : volume ({0,b}:Set ℝ)=0 := by
    apply le_antisymm _ bot_le
    calc
      volume ({0,b}:Set ℝ) ≤ volume ({0}:Set ℝ)+volume ({b}:Set ℝ) := measure_union_le _ _
      _ = 0 := by simp
  rw [hzero,add_zero]

theorem endo_side_horizontal_bound {a b e : ℝ} {X Y : Set ℝ} (hX : MeasurableSet X) (hY : MeasurableSet Y) :
    endoBoundaryHorizontal a e (endoSideWindow a b X Y)≤volume X := by
  unfold endoBoundaryHorizontal
  rw [Measure.map_apply (by fun_prop) (endo_sideWindow_measurable hX hY)]
  refine le_trans (Measure.restrict_le_self _) ?_
  have HS : (fun x : ℝ => (x,e)) ⁻¹' endoSideWindow a b X Y ⊆ X ∪ ({0,a}:Set ℝ) := by
    intro x hx
    rcases hx with H|H
    · exact Or.inr H.1
    · exact Or.inl H.2
  apply (measure_mono HS).trans
  apply (measure_union_le _ _).trans
  have hzero : volume ({0,a}:Set ℝ)=0 := by
    apply le_antisymm _ bot_le
    calc
      volume ({0,a}:Set ℝ) ≤ volume ({0}:Set ℝ)+volume ({a}:Set ℝ) := measure_union_le _ _
      _ = 0 := by simp
  rw [hzero,add_zero]

theorem endo_sideWindow_volume {a b : ℝ} {X Y : Set ℝ} (hX : MeasurableSet X) (hY : MeasurableSet Y) :
    endoBoundaryVolume a b (endoSideWindow a b X Y)≤volume Y+volume Y+volume X+volume X := by
  simp only [endoBoundaryVolume,Measure.add_apply]
  exact add_le_add (add_le_add (add_le_add (endo_side_vertical_bound hX hY)
    (endo_side_vertical_bound hX hY)) (endo_side_horizontal_bound hX hY)) (endo_side_horizontal_bound hX hY)

#print axioms endo_sideWindow_volume
end EndoConnected
