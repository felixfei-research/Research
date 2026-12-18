import LLLTwirlDetectorLower
import Mathlib.Analysis.InnerProductSpace.PiL2
open scoped BigOperators InnerProductSpace
namespace LLLCharge
noncomputable section

theorem complete_orthonormal_columns {M J : ℕ} (hJM : J≤M)
    (V : Matrix (Fin M) (Fin J) ℂ) (hV : V.conjTranspose*V=1) :
    ∃ W : Matrix (Fin M) (Fin M) ℂ, W.conjTranspose*W=1 ∧ W*W.conjTranspose=1 ∧
      ∀ i j, W i (Fin.castLE hJM j) = V i j := by
  classical
  let E := EuclideanSpace ℂ (Fin M)
  let s : Set (Fin M) := {j | j.val<J}
  let f := fun j : Fin M => if hj : j.val<J then WithLp.toLp 2 (fun i => V i ⟨j.val,hj⟩) else (0:E)
  have HF : Orthonormal ℂ (s.restrict f) := by
    rw [orthonormal_iff_ite]
    intro j k
    have hj : j.val.val<J := j.property
    have hk : k.val.val<J := k.property
    have H := congrFun (congrFun hV (⟨j.val.val,hj⟩ : Fin J)) (⟨k.val.val,hk⟩ : Fin J)
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply] at H
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Set.restrict_apply,f,hj,hk,dif_pos,WithLp.ofLp_toLp, dotProduct]
    have he : (⟨j.val.val,hj⟩ : Fin J) = ⟨k.val.val,hk⟩ ↔ j=k := by
      constructor
      · intro ht
        exact Subtype.ext (Fin.ext (congrArg (fun z : Fin J => z.val) ht))
      · intro ht
        exact Fin.ext (congrArg (fun z : s => z.val.val) ht)
    simpa only [he,Pi.star_apply,mul_comm] using H
  obtain ⟨b,hb⟩ := HF.exists_orthonormalBasis_extension_of_card_eq (by simp [E])
  let W : Matrix (Fin M) (Fin M) ℂ := fun i j => (b j).ofLp i
  have HW : W.conjTranspose*W=1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    have H := orthonormal_iff_ite.mp b.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at H
    simpa only [W, Matrix.conjTranspose_apply, dotProduct,Pi.star_apply,mul_comm] using H
  refine ⟨W,HW,Matrix.mul_eq_one_comm.mp HW,?_⟩
  intro i j
  change (b (Fin.castLE hJM j)).ofLp i = _
  rw [hb _ (show j.val<J from j.isLt)]
  simp [f,j.isLt]

#print axioms complete_orthonormal_columns
end
end LLLCharge
