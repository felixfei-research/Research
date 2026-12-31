import CDActualLowDimBridge
import CDBipLarger

open Matrix Set Complex
open scoped BigOperators
noncomputable section
namespace CDBipartite

theorem necessary_tests_false_positive (r s : ℕ) (h : 2<r*s)
    {I : Type*} [Fintype I] (p : I→MvPolynomial (MatrixCoord (PairIdx r s)) ℝ)
    (hNec : ∀ A∈sep r s,∀ j,0≤MvPolynomial.eval (coords A) (p j)) :
    ∃ A : Matrix (PairIdx r s) (PairIdx r s) ℂ, density A ∧ A∉sep r s ∧
      ∀ j,0≤MvPolynomial.eval (coords A) (p j) := by
  classical
  by_contra! hNo
  apply bipartite_no_finite_weak_tests r s h (Finset.univ.image p)
  intro A hA
  constructor
  · intro hs q hq
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
    exact hNec A hs j
  · intro hp
    by_contra hn
    obtain ⟨j,hj⟩ := hNo A hA hn
    exact not_lt_of_ge (hp (p j) (Finset.mem_image_of_mem p (Finset.mem_univ j))) hj

theorem bipartite_sep_nonempty (r s : ℕ) : (sep r s).Nonempty := by
  classical
  let a : Fin (r+1)→ℂ := Pi.single 0 1
  let b : Fin (s+1)→ℂ := Pi.single 0 1
  refine ⟨outer (fun i : PairIdx r s=>a i.1*b i.2),subset_convexHull ℝ _ ?_⟩
  exact ⟨a,b,by simp [normSum,a,Pi.single_apply],by simp [normSum,b,Pi.single_apply],rfl⟩

def witnessPass {r s : ℕ} {I : Type*}
    (p : I→MvPolynomial (MatrixCoord (PairIdx r s)) ℝ)
    (A : Matrix (PairIdx r s) (PairIdx r s) ℂ) : I→Bool :=
  fun j => @decide (0≤MvPolynomial.eval (coords A) (p j)) (Classical.propDecidable _)

theorem witnessPass_all {r s : ℕ} {I : Type*}
    (p : I→MvPolynomial (MatrixCoord (PairIdx r s)) ℝ)
    (A : Matrix (PairIdx r s) (PairIdx r s) ℂ)
    (h : ∀ j,0≤MvPolynomial.eval (coords A) (p j)) :
    witnessPass p A = fun _=>true := by
  funext j
  exact decide_eq_true (h j)

theorem finite_necessary_no_boolean (r s : ℕ) (h : 2<r*s)
    {I : Type*} [Fintype I] (p : I→MvPolynomial (MatrixCoord (PairIdx r s)) ℝ)
    (hNec : ∀ A∈sep r s,∀ j,0≤MvPolynomial.eval (coords A) (p j))
    (D : (I→Bool)→Bool) :
    ¬∀ A : Matrix (PairIdx r s) (PairIdx r s) ℂ, density A →
      (D (witnessPass p A)=true ↔ A∈sep r s) := by
  intro hComplete
  obtain ⟨A,hA,hNot,hPass⟩ := necessary_tests_false_positive r s h p hNec
  obtain ⟨B,hB⟩ := bipartite_sep_nonempty r s
  have hh := (hComplete B (sep_is_density hB)).mpr hB
  rw [witnessPass_all p B (hNec B hB)] at hh
  exact hNot ((hComplete A hA).mp (by rwa [witnessPass_all p A hPass]))

#print axioms necessary_tests_false_positive
#print axioms finite_necessary_no_boolean
end CDBipartite
