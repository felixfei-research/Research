import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import IsotropicSteeringWeakCompactDraft

open Set MeasureTheory
namespace IsotropicBorel

theorem finite_measurable_quantizer {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (q : Y → Fin N) (c : Fin N → Y), Measurable q ∧
      ∀ y, dist y (c (q y)) < ε := by
  classical
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover
    (fun y : Y => Metric.ball y ε) (fun _ => Metric.isOpen_ball) (by
      intro y _
      exact mem_iUnion.mpr ⟨y,Metric.mem_ball_self hε⟩)
  let e := Fintype.equivFin {y : Y // y ∈ s}
  let N := Fintype.card {y : Y // y ∈ s}
  let c (i : Fin N) : Y := (e.symm i).1
  let p (y : Y) (i : ℕ) : Prop := ∃ hi : i < N, dist y (c ⟨i,hi⟩) < ε
  have hp (y : Y) : ∃ i,p y i := by
    obtain ⟨z,hzy⟩ := mem_iUnion.mp (hs (mem_univ y))
    obtain ⟨hz,hdy⟩ := mem_iUnion.mp hzy
    let i := e ⟨z,hz⟩
    refine ⟨i.val,i.isLt,?_⟩
    simpa [i,c] using hdy
  have hm (i : ℕ) : MeasurableSet {y | p y i} := by
    by_cases hi : i < N
    · have he : {y | p y i} = Metric.ball (c ⟨i,hi⟩) ε := by
        ext y
        simp [p,hi,Metric.mem_ball]
      rw [he]
      exact Metric.isOpen_ball.measurableSet
    · simp [p,hi]
  let g (y : Y) := Nat.find (hp y)
  let q (y : Y) : Fin N := ⟨g y,(Nat.find_spec (hp y)).choose⟩
  refine ⟨N,q,c,?_,fun y=>(Nat.find_spec (hp y)).choose_spec⟩
  apply measurable_to_countable' (f := q)
  intro i
  have he : q ⁻¹' {i} = g ⁻¹' {i.val} := by
    ext y
    exact ⟨fun h => congrArg Fin.val h,fun h => Fin.ext h⟩
  rw [he]
  exact measurable_find hp hm (measurableSet_singleton _)

#print axioms finite_measurable_quantizer
end IsotropicBorel
