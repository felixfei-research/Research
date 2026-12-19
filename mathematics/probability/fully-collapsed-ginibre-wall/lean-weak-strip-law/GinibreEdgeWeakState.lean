import GinibreEdgeWeakCountTightness

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Real
namespace GinibreWall
noncomputable section
open Classical

/-- Finite counting configurations are compared in the ordinary weak topology
on finite measures. The measurable structure used for their laws is its Borel structure. -/
def StripWeakState (X : Type*) [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] := FiniteMeasure X

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

instance : TopologicalSpace (StripWeakState X) :=
  inferInstanceAs (TopologicalSpace (FiniteMeasure X))
instance : MeasurableSpace (StripWeakState X) := borel _
instance : BorelSpace (StripWeakState X) := ⟨rfl⟩
instance [HasOuterApproxClosed X] [BorelSpace X] : T2Space (StripWeakState X) :=
  inferInstanceAs (T2Space (FiniteMeasure X))

def stripWeakTuple [MeasurableSingletonClass X] (k : ℕ) (x : Fin k → X) : StripWeakState X :=
  stripCountingTuple k x

theorem continuous_stripWeakTuple [MeasurableSingletonClass X] (k : ℕ) :
    Continuous (stripWeakTuple (X := X) k) := continuous_stripCountingTuple k

def stripWeakSector [MeasurableSingletonClass X] (B : Set X) (K : ℕ) : Set (StripWeakState X) :=
  stripCountSector B K

theorem isCompact_stripWeakSector [MeasurableSingletonClass X] {B : Set X} (hB : IsCompact B) (K : ℕ) :
    IsCompact (stripWeakSector B K) := isCompact_stripCountSector hB K

def stripWeakFilteredTuple [MeasurableSingletonClass X] {ι : Type*} [Fintype ι]
    (B : Set X) (x : ι → X) : StripWeakState X :=
  let J := Finset.univ.filter (fun i => x i ∈ B)
  stripWeakTuple J.card (fun i => x ((J.equivFin).symm i))

lemma stripWeakFilteredTuple_mem_sector [MeasurableSingletonClass X] {ι : Type*} [Fintype ι]
    (B C : Set X) (x : ι → X) (K : ℕ)
    (hK : (Finset.univ.filter (fun i => x i ∈ B)).card ≤ K)
    (hC : ∀ i, x i ∈ B → x i ∈ C) :
    stripWeakFilteredTuple B x ∈ stripWeakSector C K := by
  let J := Finset.univ.filter (fun i => x i ∈ B)
  show stripWeakTuple J.card (fun i => x ((J.equivFin).symm i)) ∈ stripCountSector C K
  refine Set.mem_iUnion.2 ⟨J.card,Set.mem_iUnion.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hK),?_⟩⟩
  refine ⟨(fun i => x ((J.equivFin).symm i)),?_ ,rfl⟩
  intro i _
  apply hC
  exact (Finset.mem_filter.mp ((J.equivFin).symm i).property).2

lemma measurable_stripWeakFilteredTuple [MeasurableSingletonClass X] [SecondCountableTopology X]
    {Y ι : Type*} [MeasurableSpace Y] [Fintype ι]
    (B : Set X) (hB : MeasurableSet B) (x : Y → ι → X)
    (hx : ∀ i, Measurable (fun y => x y i)) :
    Measurable (fun y => stripWeakFilteredTuple B (x y)) := by
  let J (y : Y) := Finset.univ.filter (fun i => x y i ∈ B)
  have hJ (S : Finset ι) : MeasurableSet {y | J y = S} := by
    have he : {y | J y = S} = ⋂ i : ι, {y | x y i ∈ B ↔ i ∈ S} := by
      ext y
      simp only [mem_setOf_eq,mem_iInter]
      constructor
      · intro h i
        rw [← h]
        simp [J]
      · intro h
        ext i
        simpa [J] using h i
    rw [he]
    apply MeasurableSet.iInter
    intro i
    by_cases h : i ∈ S
    · have he : {y | x y i ∈ B ↔ i ∈ S} = (fun y => x y i) ⁻¹' B := by ext y; simp [h]
      rw [he]
      exact hx i hB
    · have he : {y | x y i ∈ B ↔ i ∈ S} = ((fun y => x y i) ⁻¹' B)ᶜ := by ext y; simp [h]
      rw [he]
      exact (hx i hB).compl
  intro A hA
  have he : (fun y => stripWeakFilteredTuple B (x y)) ⁻¹' A =
      ⋃ S : Finset ι, {y | J y = S} ∩
        (fun y => stripWeakTuple S.card (fun i => x y ((S.equivFin).symm i))) ⁻¹' A := by
    ext y
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_setOf_eq]
    refine ⟨fun h => ⟨J y,rfl,h⟩,?_⟩
    rintro ⟨S,hS,h⟩
    subst S
    exact h
  rw [he]
  exact MeasurableSet.iUnion fun S => (hJ S).inter
    (((continuous_stripWeakTuple S.card).measurable.comp
      (measurable_pi_lambda _ (fun i => hx ((S.equivFin).symm i)))) hA)

end
end GinibreWall
