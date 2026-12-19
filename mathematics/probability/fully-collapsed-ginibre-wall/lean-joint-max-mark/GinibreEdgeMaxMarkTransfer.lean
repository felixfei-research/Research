import GinibreEdgeMaxMarkFeatures

open MeasureTheory Filter Set
open scoped ENNReal Topology Real
namespace GinibreWall
noncomputable section
open Classical
set_option maxHeartbeats 3000000

theorem edge_compact_boolean_transfer {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (P : BulkEnd) (K : ℝ → ℝ → ℂ) (H : EdgeHermiteInput P K) (hcut : EdgeCriticalDenseness P)
    (a L : ℝ) (ha : Real.sqrt 2 ≤ a) (V : Set ℝ) (hV : IsCompact V)
    (B : Set (ℝ × ℝ)) (hfin : bulkHalfPlane B < ∞)
    (hcoord : ∀ x ∈ B, |x.1| ≤ L ∧ x.2 ∈ V)
    (Q : J → Set (ℝ × ℝ)) (hQ : ∀ i, MeasurableSet (Q i)) (hQB : ∀ i, Q i ⊆ B)
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (points : Ω → Set (ℝ × ℝ))
    (hRef : ∀ (S : Set (ℝ × ℝ)), MeasurableSet S → S ⊆ B →
      MeasurableSet {x | Disjoint (points x) S} ∧
      ((ν.real {x | Disjoint (points x) S}:ℝ):ℂ) =
        bulkFredholmSeries (bulkHalfPlane.restrict S) (fun _ => (-1:ℂ))
          (fun x y => edgeMarkedKernel K a x.1 x.2 y.1 y.2))
    (A : Set (J → Bool)) :
    Tendsto (fun n => (edgeChartProbability n a).real
      {x | edgeVoidFeature (fun i => edgeChartNoHit n (Q i)) x ∈ A})
      atTop (𝓝 (ν.real {x | edgeVoidFeature (fun i => {ω | Disjoint (points ω) (Q i)}) x ∈ A})) := by
  let E (n : ℕ) (i : J) := edgeChartNoHit n (Q i)
  let F (i : J) := {x | Disjoint (points x) (Q i)}
  apply edgeVoidFeature_tendsto (fun n => edgeChartProbability n a) ν E F
    (fun n i => edgeChartNoHit_measurable n _ (hQ i))
    (fun i => (hRef _ (hQ i) (hQB i)).1) _ A
  intro Z
  let S := ⋃ i ∈ Z, Q i
  have hS : MeasurableSet S := MeasurableSet.biUnion Z.countable_toSet (fun i _ => hQ i)
  have hSB : S ⊆ B := by
    intro x hx
    simp only [S,mem_iUnion] at hx
    obtain ⟨i,_,hi⟩ := hx
    exact hQB i hi
  have hSE (n : ℕ) : edgeVoidSignPattern (E n) Z ∅ = edgeChartNoHit n S := by
    ext x
    simp only [edgeVoidSignPattern,E,edgeChartNoHit,Set.mem_setOf_eq,Finset.notMem_empty,
      false_implies,implies_true,and_true,S,mem_iUnion,not_exists]
    tauto
  have hSF : edgeVoidSignPattern F Z ∅ = {x | Disjoint (points x) S} := by
    ext x
    simp only [edgeVoidSignPattern,F,Set.mem_setOf_eq,Finset.notMem_empty,
      false_implies,implies_true,and_true,S,Set.disjoint_left,mem_iUnion]
    constructor
    · intro h y hy hyS
      obtain ⟨i,hi,hy'⟩ := hyS
      exact h i hi hy hy'
    · intro h i hi y hy hy'
      exact h hy ⟨i,hi,hy'⟩
  simp_rw [hSE,hSF]
  have hL := edgeActual_compact_void_limit P K H hcut a L ha V hV S hS
    ((measure_mono hSB).trans_lt hfin) (fun x hx => hcoord x (hSB hx))
  rw [←(hRef S hS hSB).2] at hL
  simp_rw [edgeNoPoint_probability_exact _ a S hS] at hL
  simpa only [Function.comp_def,Complex.ofReal_re] using (Complex.continuous_re.tendsto _).comp hL

#print axioms edge_compact_boolean_transfer
end
end GinibreWall
