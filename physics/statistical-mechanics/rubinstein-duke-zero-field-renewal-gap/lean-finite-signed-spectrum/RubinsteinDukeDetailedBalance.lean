import RubinsteinDukeCoerciveResolvent
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

open Finset
open scoped BigOperators
namespace RubinsteinDuke

section WeightedJump
variable {X : Type*} [Fintype X]

noncomputable def jumpTerm (e : X ≃ X) (r : X → ℝ) (f : X → ℝ) (p : X) : ℝ :=
  r p * (f (e p) - f p)

theorem weighted_involution_jump_symmetric (e : X ≃ X) (w r f g : X → ℝ)
    (he : Function.Involutive e)
    (hbal : ∀ p, w (e p) * r (e p) = w p * r p) :
    (∑ p, w p * f p * jumpTerm e r g p) =
      ∑ p, w p * jumpTerm e r f p * g p := by
  have hCross : (∑ p, w p * r p * f p * g (e p)) =
      ∑ p, w p * r p * f (e p) * g p := by
    have hx := e.sum_comp (fun p => w p * r p * f p * g (e p))
    have hxx (p : X) : e (e p) = p := he p
    simp_rw [hbal, hxx] at hx
    exact hx.symm
  calc
    _ = (∑ p, w p * r p * f p * g (e p)) -
        ∑ p, w p * r p * f p * g p := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro p _
      unfold jumpTerm
      ring
    _ = _ := by
      rw [hCross, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro p _
      unfold jumpTerm
      ring

end WeightedJump

section ActualBalance
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def markPerm {k : ℕ} (e : Equiv.Perm ι) : ValidMarks ι k ≃ ValidMarks ι k where
  toFun p := ⟨(p.val.1.map e.toEmbedding,p.val.2.map e.toEmbedding),
    Finset.map_subset_map.mpr p.property.1, (Finset.card_map e.toEmbedding).trans p.property.2⟩
  invFun p := ⟨(p.val.1.map e.symm.toEmbedding,p.val.2.map e.symm.toEmbedding),
    Finset.map_subset_map.mpr p.property.1, (Finset.card_map e.symm.toEmbedding).trans p.property.2⟩
  left_inv p := by
    apply Subtype.ext
    have he : e.toEmbedding.trans e.symm.toEmbedding = Function.Embedding.refl ι := by
      ext x
      simp
    apply Prod.ext <;> simp only [Finset.map_map, he, Finset.map_refl]
  right_inv p := by
    apply Subtype.ext
    have he : e.symm.toEmbedding.trans e.toEmbedding = Function.Embedding.refl ι := by
      ext x
      simp
    apply Prod.ext <;> simp only [Finset.map_map, he, Finset.map_refl]

def edgeMarkEquiv {k : ℕ} (i j : ι) : ValidMarks ι k ≃ ValidMarks ι k := markPerm (Equiv.swap i j)

omit [Fintype ι] in
theorem edgeMarkEquiv_involutive {k : ℕ} (i j : ι) : Function.Involutive (edgeMarkEquiv (k:=k) i j) := by
  intro p
  have he : (Equiv.swap i j).toEmbedding.trans (Equiv.swap i j).toEmbedding =
      Function.Embedding.refl ι := by
    ext x
    simp
  apply Subtype.ext
  apply Prod.ext
  · change (p.val.1.map (Equiv.swap i j).toEmbedding).map (Equiv.swap i j).toEmbedding = p.val.1
    rw [Finset.map_map, he, Finset.map_refl]
  · change (p.val.2.map (Equiv.swap i j).toEmbedding).map (Equiv.swap i j).toEmbedding = p.val.2
    rw [Finset.map_map, he, Finset.map_refl]

noncomputable def edgeRate {k : ℕ} (i j : ι) (p : ValidMarks ι k) : ℝ :=
  if activeEdge i j p.val.1 then 1 else 0

noncomputable def markWeight {k : ℕ} (d : ℝ) (p : ValidMarks ι k) : ℝ := (2 * d)^p.val.1.card

omit [Fintype ι] in
theorem markWeight_edge {k : ℕ} (i j : ι) (d : ℝ) (p : ValidMarks ι k) :
    markWeight d (edgeMarkEquiv i j p) = markWeight d p := by
  change (2*d)^((p.val.1.map (Equiv.swap i j).toEmbedding).card) = _
  simp [markWeight]

omit [Fintype ι] in
theorem edgeRate_edge {k : ℕ} (i j : ι) (p : ValidMarks ι k) :
    edgeRate i j (edgeMarkEquiv i j p) = edgeRate i j p := by
  change (if activeEdge i j (p.val.1.map (Equiv.swap i j).toEmbedding) then (1 : ℝ) else 0) = _
  have hi : i ∈ p.val.1.map (Equiv.swap i j).toEmbedding ↔ j ∈ p.val.1 := by
    simp [Finset.mem_map_equiv]
  have hj : j ∈ p.val.1.map (Equiv.swap i j).toEmbedding ↔ i ∈ p.val.1 := by
    simp [Finset.mem_map_equiv]
  simp only [activeEdge, hi, hj, edgeRate, or_comm, and_comm]

omit [Fintype ι] in
theorem actual_edge_on_valid {k : ℕ} (i j : ι) (f : ValidMarks ι k → ℝ) (p : ValidMarks ι k) :
    markedEdge i j (extendValid f) p.val.1 p.val.2 =
      jumpTerm (edgeMarkEquiv i j) (edgeRate i j) f p := by
  have hn : extendValid f ((edgeMarkEquiv i j p).val.1) ((edgeMarkEquiv i j p).val.2) =
      f (edgeMarkEquiv i j p) := extendValid_on_valid f _ _ (edgeMarkEquiv i j p).property
  have hn' : extendValid f (p.val.1.map (Equiv.swap i j).toEmbedding)
      (p.val.2.map (Equiv.swap i j).toEmbedding) = f (edgeMarkEquiv i j p) := hn
  by_cases h : activeEdge i j p.val.1
  · simp [markedEdge, h, transportWeights, jumpTerm, edgeRate, hn',
      extendValid_on_valid f _ _ p.property]
  · simp [markedEdge,jumpTerm,edgeRate,h]

noncomputable def endToggle {k : ℕ} (i : ι) (p : ValidMarks ι k) : ValidMarks ι k :=
  if hj : i ∈ p.val.2 then p else
  if hs : i ∈ p.val.1 then
    ⟨(p.val.1.erase i,p.val.2), (fun r hr => mem_erase.mpr
      ⟨fun he => hj (by simpa [he] using hr), p.property.1 hr⟩), p.property.2⟩
  else
    ⟨(insert i p.val.1,p.val.2), (fun r hr => mem_insert_of_mem (p.property.1 hr)), p.property.2⟩

omit [Fintype ι] in
theorem endToggle_involutive {k : ℕ} (i : ι) : Function.Involutive (endToggle (k:=k) i) := by
  intro p
  by_cases hj : i ∈ p.val.2
  · simp [endToggle,hj]
  · by_cases hs : i ∈ p.val.1
    · apply Subtype.ext
      simp [endToggle,hj,hs,Finset.insert_erase hs]
    · apply Subtype.ext
      simp [endToggle,hj,hs,Finset.erase_insert hs]

noncomputable def endMarkEquiv {k : ℕ} (i : ι) : ValidMarks ι k ≃ ValidMarks ι k where
  toFun := endToggle i
  invFun := endToggle i
  left_inv := endToggle_involutive i
  right_inv := endToggle_involutive i

noncomputable def endRate {k : ℕ} (d : ℝ) (i : ι) (p : ValidMarks ι k) : ℝ :=
  if i ∈ p.val.2 then 0 else if i ∈ p.val.1 then 1 else 2*d

noncomputable def endKill {k : ℕ} (i : ι) (p : ValidMarks ι k) : ℝ :=
  if i ∈ p.val.2 then 1 else 0

omit [Fintype ι] in
theorem endRate_weight_balance {k : ℕ} (d : ℝ) (i : ι) (p : ValidMarks ι k) :
    markWeight d (endMarkEquiv i p) * endRate d i (endMarkEquiv i p) =
      markWeight d p * endRate d i p := by
  change markWeight d (endToggle i p) * endRate d i (endToggle i p) = _
  by_cases hj : i ∈ p.val.2
  · simp [endToggle,endRate,hj]
  · by_cases hs : i ∈ p.val.1
    · simp [markWeight,endToggle,hj,hs,endRate]
      rw [← Finset.card_erase_add_one hs, pow_succ]
      simp
    · simp [markWeight,endToggle,hj,hs,endRate,Finset.card_insert_of_notMem hs,pow_succ]

omit [Fintype ι] in
theorem actual_end_on_valid {k : ℕ} (d : ℝ) (i : ι) (f : ValidMarks ι k → ℝ)
    (p : ValidMarks ι k) :
    markedEnd d i (extendValid f) p.val.1 p.val.2 =
      jumpTerm (endMarkEquiv i) (endRate d i) f p - endKill i p * f p := by
  have hp : extendValid f p.val.1 p.val.2 = f p := extendValid_on_valid f _ _ p.property
  have hn : extendValid f (endToggle i p).val.1 (endToggle i p).val.2 = f (endToggle i p) :=
    extendValid_on_valid f _ _ (endToggle i p).property
  by_cases hj : i ∈ p.val.2
  · have hs := p.property.1 hj
    simp [markedEnd,hs,killedDeathWeights,hj,hp,jumpTerm,endRate,endKill]
  · by_cases hs : i ∈ p.val.1
    · have hn' : extendValid f (p.val.1.erase i) p.val.2 = f (endToggle i p) := by
        simpa [endToggle,hj,hs] using hn
      simp [markedEnd,hs,killedDeathWeights,hj,hp,jumpTerm,endRate,endKill,hn',endMarkEquiv]
    · have hn' : extendValid f (insert i p.val.1) p.val.2 = f (endToggle i p) := by
        simpa [endToggle,hj,hs] using hn
      simp [markedEnd,hs,birthWeights,hj,hp,jumpTerm,endRate,endKill,hn',endMarkEquiv]

theorem actual_edge_weighted_symmetry {k : ℕ} (d : ℝ) (i j : ι)
    (f g : ValidMarks ι k → ℝ) :
    (∑ p, markWeight d p * f p * markedEdge i j (extendValid g) p.val.1 p.val.2) =
      ∑ p, markWeight d p * markedEdge i j (extendValid f) p.val.1 p.val.2 * g p := by
  simp_rw [actual_edge_on_valid]
  exact weighted_involution_jump_symmetric _ _ _ _ _
    (edgeMarkEquiv_involutive i j) (fun p => by rw [markWeight_edge,edgeRate_edge])

theorem actual_end_weighted_symmetry {k : ℕ} (d : ℝ) (i : ι)
    (f g : ValidMarks ι k → ℝ) :
    (∑ p, markWeight d p * f p * markedEnd d i (extendValid g) p.val.1 p.val.2) =
      ∑ p, markWeight d p * markedEnd d i (extendValid f) p.val.1 p.val.2 * g p := by
  simp_rw [actual_end_on_valid]
  have hj := weighted_involution_jump_symmetric (endMarkEquiv i)
    (markWeight d) (endRate d i) f g (endToggle_involutive i) (endRate_weight_balance d i)
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [hj]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  ring

end ActualBalance

theorem actual_valid_marked_generator_weighted_selfadjoint (n k : ℕ) (d : ℝ)
    (f g : ValidMarks (Fin (n+1)) k → ℝ) :
    (∑ p, markWeight d p * f p * validMarkedGenerator n k d g p) =
      ∑ p, markWeight d p * validMarkedGenerator n k d f p * g p := by
  change (∑ p, markWeight d p * f p *
      markedKilledGenerator n d (extendValid g) p.val.1 p.val.2) =
      ∑ p, markWeight d p * markedKilledGenerator n d (extendValid f) p.val.1 p.val.2 * g p
  simp only [markedKilledGenerator,mul_add,add_mul,Finset.mul_sum,Finset.sum_mul,
    Finset.sum_add_distrib]
  rw [actual_end_weighted_symmetry d 0,actual_end_weighted_symmetry d (Fin.last n)]
  congr 1
  congr 1
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (ValidMarks (Fin (n+1)) k)))]
  apply Finset.sum_congr rfl
  intro i _
  exact actual_edge_weighted_symmetry d i.castSucc i.succ f g

end RubinsteinDuke

#print axioms RubinsteinDuke.endRate_weight_balance
#print axioms RubinsteinDuke.actual_edge_weighted_symmetry
#print axioms RubinsteinDuke.actual_end_weighted_symmetry
#print axioms RubinsteinDuke.actual_valid_marked_generator_weighted_selfadjoint
