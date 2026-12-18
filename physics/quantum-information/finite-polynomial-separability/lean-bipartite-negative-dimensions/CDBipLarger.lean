import CDBipLocalEmbedding

open Set Complex Matrix
open scoped BigOperators ComplexOrder
noncomputable section
namespace CDBipartite

def NoFiniteWeakTests (r s : ℕ) : Prop :=
  ∀ P : Finset (MvPolynomial (MatrixCoord (PairIdx r s)) ℝ),
    ¬∀ A : Matrix (PairIdx r s) (PairIdx r s) ℂ, density A →
      (A∈sep r s ↔ ∀ p∈P,0≤MvPolynomial.eval (coords A) p)

def matrixCoordLm {I : Type*} (i : MatrixCoord I) : Matrix I I ℂ →ₗ[ℝ] ℝ where
  toFun A := coords A i
  map_add' := by
    intro A B
    cases h : i.2 <;> simp [coords,h,Matrix.add_apply,Complex.add_re,Complex.add_im]
  map_smul' := by
    intro a B
    cases h : i.2 <;> simp [coords,h,Matrix.smul_apply,Complex.real_smul,Complex.mul_re,Complex.mul_im]

@[simp] theorem matrixCoordLm_apply {I : Type*} (i : MatrixCoord I) (A : Matrix I I ℂ) :
    matrixCoordLm i A=coords A i := rfl

def basisOne {I : Type*} [DecidableEq I] (i : MatrixCoord I) : Matrix I I ℂ :=
  fun a b => if a=i.1.1 ∧ b=i.1.2 then if i.2 then Complex.I else 1 else 0

theorem coords_expansion {I : Type*} [DecidableEq I] [Fintype I] (A : Matrix I I ℂ) :
    A = ∑ i : MatrixCoord I, coords A i • basisOne i := by
  classical
  ext a b
  rw [Matrix.sum_apply,Fintype.sum_prod_type]
  have hAB (ij : I×I) :
      (∑ t : Bool, (coords A (ij,t) • basisOne (ij,t)) a b) =
      if ij=(a,b) then A a b else 0 := by
    by_cases hh : ij=(a,b)
    · subst ij
      simp [coords,basisOne,Matrix.smul_apply,Complex.real_smul]
      simpa only [add_comm] using Complex.re_add_im (A a b)
    · have hNE : ¬ (a=ij.1 ∧ b=ij.2) := by
        rintro ⟨h1,h2⟩; exact hh (Prod.ext h1.symm h2.symm)
      simp [hh,hNE,basisOne,Matrix.smul_apply]
  simp_rw [hAB]
  simp


def translateCoord {I J : Type*} [DecidableEq I] [Fintype I]
    (E : Matrix I I ℂ→ₗ[ℝ] Matrix J J ℂ) (j : MatrixCoord J) :
    MvPolynomial (MatrixCoord I) ℝ :=
  ∑ i, MvPolynomial.C (coords (E (basisOne i)) j)*MvPolynomial.X i

theorem translateCoord_eval {I J : Type*} [DecidableEq I] [Fintype I]
    (E : Matrix I I ℂ→ₗ[ℝ] Matrix J J ℂ) (j : MatrixCoord J) (A : Matrix I I ℂ) :
    MvPolynomial.eval (coords A) (translateCoord E j)=coords (E A) j := by
  let f := (matrixCoordLm j).comp E
  have h := congrArg f (coords_expansion A)
  simp only [map_sum,map_smul,smul_eq_mul,f,LinearMap.comp_apply,matrixCoordLm_apply] at h
  rw [h]
  simp [translateCoord,mul_comm]

def translateTests {I J : Type*} [DecidableEq I] [Fintype I]
    (E : Matrix I I ℂ→ₗ[ℝ] Matrix J J ℂ) (p : MvPolynomial (MatrixCoord J) ℝ) :
    MvPolynomial (MatrixCoord I) ℝ :=
  MvPolynomial.eval₂ MvPolynomial.C (translateCoord E) p

theorem translateTests_eval {I J : Type*} [DecidableEq I] [Fintype I]
    (E : Matrix I I ℂ→ₗ[ℝ] Matrix J J ℂ) (p : MvPolynomial (MatrixCoord J) ℝ) (A : Matrix I I ℂ) :
    MvPolynomial.eval (coords A) (translateTests E p)=MvPolynomial.eval (coords (E A)) p := by
  unfold translateTests
  rw [MvPolynomial.eval₂_comp_left]
  congr 1
  · ext c; simp
  · funext i; exact translateCoord_eval E i A

theorem no_tests_transfer {r s R S : ℕ}
    (E : Matrix (PairIdx r s) (PairIdx r s) ℂ→ₗ[ℝ] Matrix (PairIdx R S) (PairIdx R S) ℂ)
    (hDensity : ∀ A, density A → density (E A))
    (hSep : ∀ A, E A∈sep R S ↔ A∈sep r s)
    (h : NoFiniteWeakTests r s) :
    NoFiniteWeakTests R S := by
  classical
  intro P hP
  apply h (P.image (translateTests E))
  intro A hA
  rw [←hSep,hP _ (hDensity _ hA)]
  constructor
  · intro H q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    rw [translateTests_eval]
    exact H p hp
  · intro H p hp
    rw [←translateTests_eval E p]
    exact H _ (Finset.mem_image_of_mem _ hp)

theorem no_tests_of_local_embedding {r s R S : ℕ}
    (e : Fin (r+1)↪Fin (R+1)) (f : Fin (s+1)↪Fin (S+1)) (H : NoFiniteWeakTests r s) :
    NoFiniteWeakTests R S :=
  no_tests_transfer (padLinear (embedPair e f)) (pad_density (embedPair e f))
    (pad_sep_iff e f) H

def swapFactors {r s : ℕ} :
    Matrix (PairIdx r s) (PairIdx r s) ℂ →ₗ[ℝ] Matrix (PairIdx s r) (PairIdx s r) ℂ where
  toFun A := A.submatrix Prod.swap Prod.swap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem swap_density {r s : ℕ} (A : Matrix (PairIdx r s) (PairIdx r s) ℂ) (h : density A) :
    density (swapFactors A) := by
  refine ⟨h.1.submatrix Prod.swap,?_⟩
  change (∑ i : PairIdx s r, A i.swap i.swap)=1
  rw [←h.2]
  exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun i=>rfl)

theorem swap_pure {r s : ℕ} {A : Matrix (PairIdx r s) (PairIdx r s) ℂ} (h : A∈pureProducts r s) :
    swapFactors A∈pureProducts s r := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  refine ⟨b,a,hb,ha,?_⟩
  ext i j
  change a i.2*b i.1*star (a j.2*b j.1) = b i.1*a i.2*star (b j.1*a j.2)
  rw [mul_comm (a i.2),mul_comm (a j.2)]

theorem swap_sep {r s : ℕ} {A : Matrix (PairIdx r s) (PairIdx r s) ℂ} (h : A∈sep r s) :
    swapFactors A∈sep s r := by
  have hc : Convex ℝ {a : Matrix (PairIdx r s) (PairIdx r s) ℂ | swapFactors a∈sep s r} :=
    (convex_convexHull ℝ _).linear_preimage swapFactors
  apply (convexHull_min _ hc) h
  intro M hm
  change swapFactors M ∈ sep s r
  exact subset_convexHull ℝ _ (swap_pure hm)

theorem swap_sep_iff {r s : ℕ} (A : Matrix (PairIdx r s) (PairIdx r s) ℂ) :
    swapFactors A∈sep s r ↔ A∈sep r s := by
  exact ⟨fun h=>swap_sep h,swap_sep⟩

theorem no_tests_swap {r s : ℕ} (h : NoFiniteWeakTests r s) : NoFiniteWeakTests s r :=
  no_tests_transfer swapFactors swap_density swap_sep_iff h

/-- The negative half of the bipartite classification, for actual dimensions
(r+1,s+1). No converse PPT theorem is assumed. -/
theorem bipartite_no_finite_weak_tests (r s : ℕ) (h : 2<r*s) :
    NoFiniteWeakTests r s := by
  have hr : 1≤r := by
    by_contra! H
    have hz : r=0 := by omega
    simp [hz] at h
  have hs : 1≤s := by
    by_contra! H
    have hz : s=0 := by omega
    simp [hz] at h
  by_cases hr1 : r=1
  · subst r
    have H : 3≤s := by simpa using h
    exact no_tests_of_local_embedding (Fin.castLEEmb (by omega : 1+1≤1+1))
      (Fin.castLEEmb (by omega : 3+1≤s+1)) two_by_four_not_basic_closed
  · by_cases hs1 : s=1
    · subst s
      have H : 3≤r := by simpa using h
      exact no_tests_swap (no_tests_of_local_embedding (Fin.castLEEmb (by omega : 1+1≤1+1))
        (Fin.castLEEmb (by omega : 3+1≤r+1)) two_by_four_not_basic_closed)
    · exact no_tests_of_local_embedding (Fin.castLEEmb (by omega : 2+1≤r+1))
        (Fin.castLEEmb (by omega : 2+1≤s+1)) three_by_three_not_basic_closed

#print axioms no_tests_of_local_embedding
#print axioms bipartite_no_finite_weak_tests
end CDBipartite
