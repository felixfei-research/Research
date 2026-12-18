import CDBipLarger
import CDBipPPTTraceOne

open Matrix Set Complex
open scoped BigOperators ComplexOrder
noncomputable section
namespace CDBipartite

theorem spectral_convex_rank_one {I : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}
    (hA : density A) :
    A ∈ convexHull ℝ {M : Matrix I I ℂ | ∃ u : I→ℂ, normSum u=1 ∧ M=outer u} := by
  let H := hA.1.1
  let u := fun i => (H.eigenvectorUnitary : Matrix I I ℂ).col i
  let w := H.eigenvalues
  have huv (i : I) : normSum (u i)=1 := by
    have hnorm := H.eigenvectorBasis.norm_eq_one i
    have hsq := congrArg (fun a : ℝ=>a^2) hnorm
    change ‖H.eigenvectorBasis i‖^2=(1:ℝ)^2 at hsq
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : I=>ℂ)] at hsq
    simpa [normSum,u,Complex.normSq_eq_norm_sq] using hsq
  have hW (i : I) : 0≤w i := hA.1.eigenvalues_nonneg i
  have hsum : ∑ i, w i=1 := by
    have hT := H.trace_eq_sum_eigenvalues
    rw [hA.2] at hT
    have H := congrArg Complex.re hT
    simpa [w,Complex.re_sum,RCLike.ofReal_re] using H.symm
  have he : A=∑ i, w i • (outer (u i) : Matrix I I ℂ) := by
    conv_lhs => rw [H.spectral_theorem]
    ext i j
    change _ = (∑ k, w k • (outer (u k) : Matrix I I ℂ)) i j
    rw [Matrix.mul_apply,Matrix.sum_apply]
    simp only [Matrix.mul_diagonal,Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul]
    apply Finset.sum_congr rfl
    intro k _
    simp only [w,u,Matrix.col,outer,Function.comp_apply]
    change _ = (H.eigenvalues k:ℂ) * ((H.eigenvectorUnitary : Matrix I I ℂ) i k * star ((H.eigenvectorUnitary : Matrix I I ℂ) j k))
    ac_rfl
  rw [he]
  exact (convex_convexHull ℝ _).sum_mem
    (fun i _=>hW i) hsum (fun i _=>subset_convexHull ℝ _ ⟨u i,huv i,rfl⟩)

theorem sep_degenerate_left (s : ℕ) {A : Matrix (PairIdx 0 s) (PairIdx 0 s) ℂ}
    (hA : density A) : A∈sep 0 s := by
  have h := spectral_convex_rank_one hA
  exact convexHull_mono (by
    rintro M ⟨u,hu,rfl⟩
    let a := fun _ : Fin 1 => (1:ℂ)
    let b := fun j : Fin (s+1)=>u (0,j)
    have hb : normSum b=1 := by
      unfold normSum at hu ⊢
      rw [Fintype.sum_prod_type] at hu
      simpa [Fintype.sum_unique,b] using hu
    refine ⟨a,b,by simp [normSum,a],hb,?_⟩
    ext i j
    have hi : i.1=0 := Fin.ext (by have := i.1.isLt; omega)
    have hj : j.1=0 := Fin.ext (by have := j.1.isLt; omega)
    have hI : (0,i.2)=i := Prod.ext hi.symm rfl
    have hJ : (0,j.2)=j := Prod.ext hj.symm rfl
    simp [outer,a,b,hI,hJ]) h

theorem sep_degenerate_right (r : ℕ) {A : Matrix (PairIdx r 0) (PairIdx r 0) ℂ}
    (hA : density A) : A∈sep r 0 :=
  (swap_sep_iff A).mp (sep_degenerate_left r (swap_density A hA))

def HasTraceOneTests (r s : ℕ) : Prop :=
  ∃ P : Finset (MvPolynomial (MatrixCoord (PairIdx r s)) ℝ),
    ∀ A : Matrix (PairIdx r s) (PairIdx r s) ℂ, A.IsHermitian → A.trace=1 →
      (A∈sep r s ↔ ∀ p∈P,0≤MvPolynomial.eval (coords A) p)

def HasDensityTests (r s : ℕ) : Prop :=
  ∃ P : Finset (MvPolynomial (MatrixCoord (PairIdx r s)) ℝ),
    ∀ A : Matrix (PairIdx r s) (PairIdx r s) ℂ, density A →
      (A∈sep r s ↔ ∀ p∈P,0≤MvPolynomial.eval (coords A) p)

theorem traceOneTests_to_densityTests {r s : ℕ} (h : HasTraceOneTests r s) :
    HasDensityTests r s := by
  obtain ⟨P,hP⟩ := h
  exact ⟨P,fun A hA=>hP A hA.1.1 hA.2⟩

theorem traceOneTests_swap {r s : ℕ} (h : HasTraceOneTests r s) : HasTraceOneTests s r := by
  classical
  obtain ⟨P,hP⟩ := h
  let E : Matrix (PairIdx s r) (PairIdx s r) ℂ →ₗ[ℝ] Matrix (PairIdx r s) (PairIdx r s) ℂ := swapFactors
  refine ⟨P.image (translateTests E),?_⟩
  intro A hA ht
  have hH : (E A).IsHermitian := hA.submatrix Prod.swap
  have hT : (E A).trace=1 := by
    change (∑ i : PairIdx r s, A i.swap i.swap)=1
    rw [←ht]
    exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun _=>rfl)
  rw [←swap_sep_iff A,hP _ hH hT]
  constructor
  · intro h q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    rw [translateTests_eval]
    exact h p hp
  · intro h p hp
    rw [←translateTests_eval E p]
    exact h _ (Finset.mem_image_of_mem _ hp)

theorem degenerate_left_explicit_tests (s : ℕ) : HasTraceOneTests 0 s := by
  classical
  let P : Finset (MvPolynomial (MatrixCoord (PairIdx 0 s)) ℝ) :=
    (Finset.range (Fintype.card (PairIdx 0 s))).image psdTest
  refine ⟨P,?_⟩
  intro A hA ht
  have hP : (∀ p∈P,0≤MvPolynomial.eval (coords A) p) ↔ A.PosSemidef := by
    rw [hermitian_psd_charpoly_criterion A hA]
    constructor
    · intro h j hj
      rw [←eval_psdTest]
      exact h _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj))
    · intro h p hp
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hp
      rw [eval_psdTest]
      exact h j (Finset.mem_range.mp hj)
  rw [hP]
  exact ⟨fun h=>(sep_is_density h).1,fun h=>sep_degenerate_left s ⟨h,ht⟩⟩

theorem bipartite_trace_one_classification (r s : ℕ)
    (hPH22 : LowDimTransposeSufficiency 1) (hPH23 : LowDimTransposeSufficiency 2) :
    (HasTraceOneTests r s ↔ r*s≤2) ∧ (HasDensityTests r s ↔ r*s≤2) := by
  have hNeed (h : HasDensityTests r s) : r*s≤2 := by
    by_contra! hgt
    obtain ⟨P,hP⟩ := h
    exact bipartite_no_finite_weak_tests r s hgt P hP
  have hSuff (h : r*s≤2) : HasTraceOneTests r s := by
    by_cases hr : r=0
    · subst r
      exact degenerate_left_explicit_tests s
    by_cases hs : s=0
    · subst s
      exact traceOneTests_swap (degenerate_left_explicit_tests r)
    by_cases hr1 : r=1
    · subst r
      have hb : s≤2 := by simpa using h
      have hCase : s=1 ∨ s=2 := by omega
      rcases hCase with h1|h2 <;> subst s
      · exact ⟨pptTests 1 1,small_dimension_trace_one_tests 1 (Or.inl rfl) hPH22⟩
      · exact ⟨pptTests 1 2,small_dimension_trace_one_tests 2 (Or.inr rfl) hPH23⟩
    · have hs1 : s=1 := by
        by_contra! hns
        have ra : 2≤r := by omega
        have sa : 2≤s := by omega
        have H := Nat.mul_le_mul ra sa
        omega
      subst s
      have r2 : r=2 := by simp at h; omega
      subst r
      exact traceOneTests_swap ⟨pptTests 1 2,small_dimension_trace_one_tests 2 (Or.inr rfl) hPH23⟩
  exact ⟨⟨fun h=>hNeed (traceOneTests_to_densityTests h),hSuff⟩,
    ⟨hNeed,fun h=>traceOneTests_to_densityTests (hSuff h)⟩⟩

#print axioms sep_degenerate_left
#print axioms traceOneTests_swap
#print axioms bipartite_trace_one_classification
end CDBipartite
