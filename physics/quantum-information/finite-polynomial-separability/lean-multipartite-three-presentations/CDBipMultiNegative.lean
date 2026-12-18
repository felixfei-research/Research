import CDBipMultiNormalization

open Matrix Set Complex
open scoped BigOperators ComplexOrder
noncomputable section
namespace CDBipartite
open ChenDokovic
attribute [local instance] Classical.propDecidable
variable {P : Type*} [Fintype P] (Y : P→Type*) [∀ i,Fintype (Y i)] [∀ i,Nonempty (Y i)]

abbrev MultiIndex := (i : P)→Y i
abbrev MultiMat := Matrix (MultiIndex Y) (MultiIndex Y) ℂ
abbrev MultiPoly := MvPolynomial (MultipartiteEntryIndex24 (MultiIndex Y)) ℝ

def HasMultiTraceOneTests : Prop :=
  ∃ S : Finset (MultiPoly Y), ∀ A : MultiMat Y,
    A.IsHermitian → A.trace=1 →
    (A∈multiSep Y ↔ ∀ p∈S, 0≤MvPolynomial.eval (multiEntryCoord24 A) p)

def HasMultiDensityTests : Prop :=
  ∃ S : Finset (MultiPoly Y), ∀ A : MultiMat Y,
    density A →
    (A∈multiSep Y ↔ ∀ p∈S, 0≤MvPolynomial.eval (multiEntryCoord24 A) p)

def HasMultiConeTests : Prop :=
  ∃ S : Finset (MultiPoly Y), ∀ A : MultiMat Y,
    A.IsHermitian →
    (A∈coneOfMultiSep Y ↔ ∀ p∈S, 0≤MvPolynomial.eval (multiEntryCoord24 A) p)

theorem multiTraceOne_tests_to_density (h : HasMultiTraceOneTests Y) : HasMultiDensityTests Y := by
  obtain ⟨S,hS⟩ := h
  exact ⟨S,fun A hA=>hS A hA.1.1 hA.2⟩

theorem multiCone_tests_to_density (h : HasMultiConeTests Y) : HasMultiDensityTests Y := by
  obtain ⟨S,hS⟩ := h
  refine ⟨S,fun A hA=>?_⟩
  rw [normalized_multiSep_iff Y hA.2,multi_cone_exact Y]
  exact hS A hA.1.1

theorem multiDensityTests_to_official (h : HasMultiDensityTests Y) :
    HasFiniteMultipartiteDensityTests24 Y := by
  classical
  obtain ⟨S,hS⟩ := h
  let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  let q := fun i : Fin (Fintype.card S) =>(e.symm i : MultiPoly Y)
  refine ⟨Fintype.card S,q,?_⟩
  intro A hA ht
  rw [←normalized_multiSep_iff Y ht,hS A ⟨hA,ht⟩]
  constructor
  · intro h i
    exact h _ (e.symm i).2
  · intro h p hp
    have h' := h (e ⟨p,hp⟩)
    simpa [q] using h'

/-- All three presentations fail on any finite product with at least three independently
nontrivial local factors. The cone statement in fact excludes *all* finite polynomial
conjunctions, without requiring homogeneity or local-unitary invariance. -/
theorem multipartite_negative_three_presentations
    (j : Fin 3↪P) (e : (i : Fin 3)→Bool↪Y (j i)) :
    ¬HasMultiTraceOneTests Y ∧ ¬HasMultiDensityTests Y ∧ ¬HasMultiConeTests Y := by
  have hd : ¬HasMultiDensityTests Y := fun h =>
    noFiniteDensityConjunction_ofThreeNontrivial24 Y j e (multiDensityTests_to_official Y h)
  exact ⟨fun h=>hd (multiTraceOne_tests_to_density Y h),hd,fun h=>hd (multiCone_tests_to_density Y h)⟩

/-- Count-indexed version; the witnesses of two dimensions at each of three different sites
are constructed from actual cardinality, not assumed as embeddings. -/
theorem multipartite_negative_of_count
    (h : 3 ≤ Fintype.card {i : P // 2 ≤ Fintype.card (Y i)}) :
    ¬HasMultiTraceOneTests Y ∧ ¬HasMultiDensityTests Y ∧ ¬HasMultiConeTests Y := by
  classical
  let Q := {i : P // 2≤Fintype.card (Y i)}
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 3)≤Fintype.card Q from by simpa [Q] using h)
  let j : Fin 3↪P := emb.trans ⟨Subtype.val,Subtype.val_injective⟩
  have hk (i : Fin 3) : Nonempty (Bool ↪ Y (j i)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using (emb i).2)
  exact multipartite_negative_three_presentations Y j (fun i=>Classical.choice (hk i))

#print axioms normalized_multiSep_iff
#print axioms multipartite_negative_three_presentations
#print axioms multipartite_negative_of_count
end CDBipartite
