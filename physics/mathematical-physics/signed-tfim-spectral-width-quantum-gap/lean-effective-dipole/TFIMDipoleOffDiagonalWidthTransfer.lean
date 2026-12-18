import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.Analysis.SpecificLimits.Normed
namespace SignedTFIM
open Filter Matrix
open scoped Topology Matrix BigOperators
theorem gaussOffDiagonal_bounds_from_regularization {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : ℕ → Matrix ι ι ℝ) (J : Matrix ι ι ℝ) (hJ : J.IsHermitian)
    (L : ℝ) (hL : 0≤L)
    (hQ : ∀ n (z : ι → ℝ), |z ⬝ᵥ (A n *ᵥ z)| ≤ L * ∑ i,z i^2)
    (hd : ∀ i, J i i = 0)
    (hlim : ∀ i j, i≠j → Tendsto (fun n => A n i j) atTop (𝓝 (J i j))) :
    let s := Finset.univ.image hJ.eigenvalues
    let hs := Finset.univ_nonempty.image hJ.eigenvalues
    (s.max' hs-s.min' hs ≤ 4*L) ∧ (∀ i, |hJ.eigenvalues i| ≤ 2*L) := by
  classical
  let Z := fun n => A n - Matrix.diagonal (fun i => A n i i)
  have hdiag (n : ℕ) (i : ι) : |A n i i| ≤ L := by
    let e : ι → ℝ := Pi.single i 1
    have he : e ⬝ᵥ (A n *ᵥ e) = A n i i := by
      simp [e, dotProduct,Matrix.mulVec,Pi.single_apply]
    have h1 : ∑ j,e j^2 = 1 := by simp [e,Pi.single_apply,apply_ite]
    simpa only [he,h1,mul_one] using hQ n e
  have htr (n : ℕ) (z : ι → ℝ) :
      |z ⬝ᵥ (Z n *ᵥ z)| ≤ (2*L)*(∑ i,z i^2) := by
    have hdiagSum : |∑ i,A n i i*(z i)^2| ≤ L*(∑ i,z i^2) := by
      rw [Finset.mul_sum]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      exact Finset.sum_le_sum (fun i _ => by
        rw [abs_mul,abs_of_nonneg (sq_nonneg (z i))]
        exact mul_le_mul_of_nonneg_right (hdiag n i) (sq_nonneg _))
    have hdd : z ⬝ᵥ (Matrix.diagonal (fun i => A n i i) *ᵥ z)=∑ i,A n i i*(z i)^2 := by
      unfold dotProduct
      exact Finset.sum_congr rfl (fun i _ => by rw [Matrix.mulVec_diagonal]; ring)
    rw [show Z n = A n - Matrix.diagonal (fun i => A n i i) from rfl,Matrix.sub_mulVec,dotProduct_sub,hdd]
    exact (abs_sub _ _).trans ((add_le_add (hQ n z) hdiagSum).trans_eq (by ring))
  have hE (i j : ι) : Tendsto (fun n => Z n i j) atTop (𝓝 (J i j)) := by
    by_cases he : i=j
    · subst j
      simpa [Z,hd] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
    · simpa [Z,Matrix.diagonal_apply_ne _ he] using hlim i j he
  have hJQ (z : ι → ℝ) : |z ⬝ᵥ (J *ᵥ z)| ≤ (2*L)*(∑ i,z i^2) := by
    have h : Tendsto (fun n => z ⬝ᵥ (Z n *ᵥ z)) atTop (𝓝 (z ⬝ᵥ (J *ᵥ z))) := by
      unfold dotProduct Matrix.mulVec
      apply tendsto_finset_sum
      intro i _
      apply Tendsto.const_mul
      apply tendsto_finset_sum
      intro j _
      exact (hE i j).mul_const _
    exact le_of_tendsto h.abs (.of_forall (fun n => htr n z))
  have hEig (i : ι) : |hJ.eigenvalues i| ≤ 2*L := by
    let z := hJ.eigenvectorBasis i
    let e := hJ.eigenvalues i
    have hn : (∑ j,(z j)^2)=1 := by
      rw [←show ‖z‖^2=(∑ j,(z j)^2) by rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs,sq_abs],
        hJ.eigenvectorBasis.orthonormal.1 i,one_pow]
    have he (j : ι) : (J *ᵥ (fun x => z x)) j = e*z j := congrFun (hJ.mulVec_eigenvectorBasis i) j
    have hk := hJQ (fun j => z j)
    unfold dotProduct at hk
    simp_rw [he] at hk
    have hsum : (∑ j,z j*(e*z j))=e*(∑ j,(z j)^2) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
    simpa only [hsum,hn,mul_one] using hk
  refine ⟨?_,hEig⟩
  dsimp only
  let s := Finset.univ.image hJ.eigenvalues
  have hs : s.Nonempty := Finset.univ_nonempty.image _
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (Finset.min'_mem s hs)
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (Finset.max'_mem s hs)
  change s.max' hs-s.min' hs≤4*L
  rw [←hi,←hj]
  linarith [(abs_le.mp (hEig i)).1,(abs_le.mp (hEig j)).2]
#print axioms gaussOffDiagonal_bounds_from_regularization
end SignedTFIM
