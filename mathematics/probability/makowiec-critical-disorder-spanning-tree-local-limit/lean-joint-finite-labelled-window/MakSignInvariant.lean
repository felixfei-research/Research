import MakActualCutRoot
import MakPattern
open scoped InnerProductSpace
namespace MakWindow
open WiredTransfer

theorem determinant_sign_conjugation {V : Type*} [Fintype V] [DecidableEq V]
    (K : Matrix V V ℝ) (s : V→ℝ) (hs : ∀ i, s i * s i = 1) :
    Matrix.det (fun i j => s i * K i j * s j : Matrix V V ℝ) = K.det := by
  have h : (fun i j => s i * K i j * s j : Matrix V V ℝ) =
      Matrix.diagonal s * K * Matrix.diagonal s := by
    ext i j
    simp [Matrix.diagonal_mul,Matrix.mul_diagonal]
  rw [h,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal]
  calc
    _ = K.det * ∏ i, (s i*s i) := by rw [Finset.prod_mul_distrib]; ring
    _ = _ := by simp [hs]

theorem incidence_is_chosen_orientation {V E : Type*} [DecidableEq V] [DecidableEq E]
    (N : Network V E) (i j : V) (e : E) (h : joins N i j e) :
    ∃ s : ℝ,s*s=1 ∧ incidence N e = s • orientedBond i j (N.conductance e) := by
  rcases h with h|h
  · exact ⟨1,by norm_num,by unfold incidence orientedBond; rw [h.1,h.2,one_smul]⟩
  · refine ⟨-1,by norm_num,?_⟩
    unfold incidence orientedBond
    rw [h.1,h.2,neg_one_smul,←smul_neg,neg_sub]

theorem sign_conjugated_resolvent_minor {V E I : Type*}
    [DecidableEq V] [DecidableEq E] [Fintype I] [DecidableEq I]
    (N : Network V E) (Q : Network V E) (j : I→E) (u v : I→V) (ε : ℝ)
    (h : ∀ i,joins N (u i) (v i) (j i)) :
    Matrix.det (fun i k => ⟪incidence N (j i),vertexResolvent Q ε (incidence N (j k))⟫_ℝ :
      Matrix I I ℝ) =
    Matrix.det (fun i k => ⟪orientedBond (u i) (v i) (N.conductance (j i)),
      vertexResolvent Q ε (orientedBond (u k) (v k) (N.conductance (j k)))⟫_ℝ :
      Matrix I I ℝ) := by
  classical
  choose s hs he using fun i => incidence_is_chosen_orientation N (u i) (v i) (j i) (h i)
  simp_rw [he,resolvent_smul,real_inner_smul_left,real_inner_smul_right]
  simpa [mul_assoc,mul_left_comm,mul_comm] using determinant_sign_conjugation
    (fun i k => ⟪orientedBond (u i) (v i) (N.conductance (j i)),
      vertexResolvent Q ε (orientedBond (u k) (v k) (N.conductance (j k)))⟫_ℝ : Matrix I I ℝ) s hs

end MakWindow
