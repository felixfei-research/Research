import CDBipTwoSites

open Matrix Set Complex
open scoped BigOperators ComplexOrder Kronecker
noncomputable section
namespace CDBipartite
open ChenDokovic
attribute [local instance] Classical.propDecidable
variable {P : Type*} [Fintype P] (Y : P→Type*) [∀ i,Fintype (Y i)] [∀ i,Nonempty (Y i)]

def coordsToMulti {I J : Type*} (f : J→I) (x : MatrixCoord J) : MultipartiteEntryIndex24 I :=
  (!x.2,(f x.1.1,f x.1.2))

def multiToCoords {I J : Type*} (f : I→J) (x : MultipartiteEntryIndex24 I) : MatrixCoord J :=
  ((f x.2.1,f x.2.2),!x.1)

theorem eval_coordsToMulti {I J : Type*} (f : J→I) (A : Matrix I I ℂ)
    (p : MvPolynomial (MatrixCoord J) ℝ) :
    MvPolynomial.eval (multiEntryCoord24 A) (MvPolynomial.rename (coordsToMulti f) p) =
      MvPolynomial.eval (coords (reindexMap f A)) p := by
  rw [MvPolynomial.eval_rename]
  congr 1
  congr 1
  funext x
  obtain ⟨⟨i,j⟩,b⟩ := x
  cases b <;> rfl

theorem eval_multiToCoords {I J : Type*} (f : I→J) (A : Matrix J J ℂ)
    (p : MvPolynomial (MultipartiteEntryIndex24 I) ℝ) :
    MvPolynomial.eval (coords A) (MvPolynomial.rename (multiToCoords f) p) =
      MvPolynomial.eval (multiEntryCoord24 (reindexMap f A)) p := by
  rw [MvPolynomial.eval_rename]
  congr 1
  congr 1
  funext x
  obtain ⟨b,i,j⟩ := x
  cases b <;> rfl

private theorem all_renamed {I J : Type*} (f : I→J) (S : Finset (MvPolynomial I ℝ))
    (F : MvPolynomial J ℝ→ℝ) (G : MvPolynomial I ℝ→ℝ)
    (h : ∀ p, F (MvPolynomial.rename f p)=G p) :
    (∀ p∈S.image (MvPolynomial.rename f),0≤F p) ↔ (∀ p∈S,0≤G p) := by
  constructor
  · intro H p hp
    simpa only [h] using H _ (Finset.mem_image_of_mem _ hp)
  · intro H p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    simpa only [h] using H q hq

private theorem density_matrix_reindex {I J : Type*} (fi : Fintype I) (fj : Fintype J)
    (f : J≃I) (A : Matrix I I ℂ) (hA : @density I fi A) :
    @density J fj (reindexMap f A) := by
  letI : Fintype I := fi
  letI : Fintype J := fj
  exact ⟨hA.1.submatrix f,(Equiv.sum_comp f (fun j=>A j j)).trans hA.2⟩

private theorem density_tests_reindex {I J : Type*} [Fintype I] [Fintype J]
    (k : I ≃ J) (M : Set (Matrix I I ℂ)) (N : Set (Matrix J J ℂ))
    (hM : ∀ A, A∈M ↔ reindexMap k.symm A∈N) :
    (∃ S : Finset (MvPolynomial (MultipartiteEntryIndex24 I) ℝ),
      ∀ A, density A → (A∈M ↔ ∀ p∈S,0≤MvPolynomial.eval (multiEntryCoord24 A) p)) ↔
    (∃ S : Finset (MvPolynomial (MatrixCoord J) ℝ),
      ∀ B, density B → (B∈N ↔ ∀ p∈S,0≤MvPolynomial.eval (coords B) p)) := by
  classical
  constructor
  · rintro ⟨S,hS⟩
    refine ⟨S.image (MvPolynomial.rename (multiToCoords k)),?_⟩
    intro B hB
    have eq : reindexMap k.symm (reindexMap k B) = B := by
      ext x y
      change B (k (k.symm x)) (k (k.symm y)) = _
      simp
    have hh := hM (reindexMap k B)
    rw [eq] at hh
    rw [←hh,hS _ (density_matrix_reindex _ _ k B hB)]
    constructor
    · intro h p hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      rw [eval_multiToCoords]
      exact h q hq
    · intro h p hp
      rw [←eval_multiToCoords]
      exact h _ (Finset.mem_image_of_mem _ hp)
  · rintro ⟨S,hS⟩
    refine ⟨S.image (MvPolynomial.rename (coordsToMulti k.symm)),?_⟩
    intro A hA
    rw [hM A,hS _ (density_matrix_reindex _ _ k.symm A hA)]
    constructor
    · intro h p hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      rw [eval_coordsToMulti]
      exact h q hq
    · intro h p hp
      rw [←eval_coordsToMulti]
      exact h _ (Finset.mem_image_of_mem _ hp)

theorem two_density_tests_iff {r s : ℕ} (e : Fin 2 ≃ P)
    (e0 : Y (e 0) ≃ Fin (r+1)) (e1 : Y (e 1) ≃ Fin (s+1)) :
    HasMultiDensityTests Y ↔ HasDensityTests r s := by
  unfold HasMultiDensityTests HasDensityTests
  exact density_tests_reindex (twoIndex Y e e0 e1) _ _ (two_sep_iff Y e e0 e1)

#print axioms two_density_tests_iff
end CDBipartite
