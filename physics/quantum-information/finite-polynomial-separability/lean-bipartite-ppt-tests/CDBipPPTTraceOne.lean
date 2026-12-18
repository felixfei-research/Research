import CDBipPPTTests

open Matrix Set Complex
open scoped BigOperators ComplexOrder
noncomputable section
namespace CDBipartite

theorem outer_psd {I : Type*} [Fintype I] (w : I→ℂ) :
    Matrix.PosSemidef (outer w : Matrix I I ℂ) :=
  Matrix.posSemidef_vecMulVec_self_star w

theorem outer_trace {I : Type*} [Fintype I] (w : I→ℂ) :
    Matrix.trace (outer w : Matrix I I ℂ)=(normSum w:ℂ) := by
  change (∑ i, w i*star (w i))=_
  have hw (i : I) : w i*star (w i)=(normSq (w i):ℂ) := Complex.mul_conj _
  simp_rw [hw]
  exact (Complex.ofReal_sum _ _).symm

theorem convex_density {I : Type*} [Fintype I] : Convex ℝ {A : Matrix I I ℂ | density A} := by
  intro A hA B hB a b ha hb hsum
  change density (a • A+b • B)
  refine ⟨(hA.1.smul ha).add (hB.1.smul hb),?_⟩
  rw [Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,hA.2,hB.2]
  simp only [Complex.real_smul,mul_one]
  exact_mod_cast hsum

theorem sep_is_density {r s : ℕ} {A : Matrix (PairIdx r s) (PairIdx r s) ℂ} (hA : A∈sep r s) :
    density A := (convexHull_min (by
      rintro - ⟨a,b,ha,hb,rfl⟩
      refine ⟨outer_psd _,?_⟩
      rw [outer_trace,grouped_norm a b ha hb,Complex.ofReal_one]) convex_density) hA

theorem ptr_outer_prod {r s : ℕ} (a : Fin (r+1)→ℂ) (b : Fin (s+1)→ℂ) :
    ptr (outer (fun p : PairIdx r s=>a p.1*b p.2)) =
      outer (fun p : PairIdx r s=>a p.1*star (b p.2)) := by
  ext i j
  simp [ptr,outer,StarMul.star_mul]
  ring

private def ptrLin {r s : ℕ} :
    Matrix (PairIdx r s) (PairIdx r s) ℂ →ₗ[ℝ] Matrix (PairIdx r s) (PairIdx r s) ℂ where
  toFun := ptr
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem sep_ptr_psd {r s : ℕ} {A : Matrix (PairIdx r s) (PairIdx r s) ℂ} (hA : A∈sep r s) :
    (ptr A).PosSemidef := by
  let C := {A : Matrix (PairIdx r s) (PairIdx r s) ℂ | Matrix.PosSemidef A}
  have hC : Convex ℝ C := by
    intro A hA B hB a b ha hb _
    exact (hA.smul ha).add (hB.smul hb)
  have hPre : Convex ℝ {A : Matrix (PairIdx r s) (PairIdx r s) ℂ | ptrLin A ∈ C} :=
    hC.linear_preimage ptrLin
  exact (convexHull_min (by
    rintro - ⟨a,b,_,_,rfl⟩
    change (ptr (outer (fun p : PairIdx r s=>a p.1*b p.2))).PosSemidef
    rw [ptr_outer_prod]
    exact outer_psd _) hPre) hA

/-- The external implication is precisely sufficiency in the Peres–Horodecki
theorem (only for 2×2 and 2×3 below). Necessity is proved independently. -/
def LowDimTransposeSufficiency (s : ℕ) : Prop :=
  ∀ A : Matrix (PairIdx 1 s) (PairIdx 1 s) ℂ, density A →
    (ptr A).PosSemidef → A∈sep 1 s

theorem small_dimension_trace_one_tests (s : ℕ) (_hs : s=1 ∨ s=2)
    (hPH : LowDimTransposeSufficiency s) :
    ∀ A : Matrix (PairIdx 1 s) (PairIdx 1 s) ℂ, A.IsHermitian → A.trace=1 →
      (A∈sep 1 s ↔ ∀ p∈pptTests 1 s, 0≤MvPolynomial.eval (coords A) p) := by
  intro A hA ht
  rw [pptTests_exact hA]
  exact ⟨fun h=>⟨(sep_is_density h).1,sep_ptr_psd h⟩,fun ⟨h,h'⟩=>hPH A ⟨h,ht⟩ h'⟩

#print axioms sep_ptr_psd
#print axioms small_dimension_trace_one_tests
end CDBipartite
