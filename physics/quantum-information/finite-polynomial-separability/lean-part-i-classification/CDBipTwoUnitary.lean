import CDBipTwoTests

open Matrix Set Complex
open scoped BigOperators ComplexOrder Kronecker
noncomputable section
namespace CDBipartite
open ChenDokovic
attribute [local instance] Classical.propDecidable
variable {P : Type*} [Fintype P] (Y : P→Type*) [∀ i,Fintype (Y i)] [∀ i,Nonempty (Y i)]

theorem reindexMap_mul {I J : Type*} [Fintype I] [Fintype J] (f : J≃I) (A B : Matrix I I ℂ) :
    reindexMap f (A*B) = reindexMap f A * reindexMap f B :=
  Matrix.submatrix_mul A B f f f f.bijective

private theorem reindex_unitary {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (f : J≃I) {A : Matrix I I ℂ} (hA : A.conjTranspose*A=1) :
    (reindexMap f A).conjTranspose*(reindexMap f A)=1 := by
  have h := congrArg (reindexMap f) hA
  change reindexMap f (A.conjTranspose*A) = _ at h
  rw [reindexMap_mul] at h
  calc
    _ = reindexMap f (1 : Matrix I I ℂ) := h
    _ = _ := by
      ext i j
      change (1 : Matrix I I ℂ) (f i) (f j) = (1 : Matrix J J ℂ) i j
      rw [Matrix.one_apply,Matrix.one_apply]
      simp only [Equiv.apply_eq_iff_eq]

theorem two_tensorMatrix {r s : ℕ} (e : Fin 2 ≃ P)
    (e0 : Y (e 0) ≃ Fin (r+1)) (e1 : Y (e 1) ≃ Fin (s+1))
    (U : LocalOps Y) :
    reindexMap (twoIndex Y e e0 e1).symm (multiTensorMatrix Y U) =
      reindexMap e0.symm (U (e 0)) ⊗ₖ reindexMap e1.symm (U (e 1)) := by
  ext x y
  let k := twoIndex Y e e0 e1
  let a := k.symm x
  let b := k.symm y
  have he : (e0 (a (e 0)),e1 (a (e 1)))=x :=
    (twoIndex_apply Y e e0 e1 a).symm.trans (k.apply_symm_apply x)
  have hf : (e0 (b (e 0)),e1 (b (e 1)))=y :=
    (twoIndex_apply Y e e0 e1 b).symm.trans (k.apply_symm_apply y)
  have h0 := e0.symm_apply_eq.mpr (congrArg Prod.fst he).symm
  have h1 := e1.symm_apply_eq.mpr (congrArg Prod.snd he).symm
  have h2 := e0.symm_apply_eq.mpr (congrArg Prod.fst hf).symm
  have h3 := e1.symm_apply_eq.mpr (congrArg Prod.snd hf).symm
  change (∏ i,U i (a i) (b i)) =
    U (e 0) (e0.symm x.1) (e0.symm y.1) * U (e 1) (e1.symm x.2) (e1.symm y.2)
  rw [two_prod e,←h0,←h1,←h2,←h3]

theorem two_action_invariant_pullback {r s : ℕ} (e : Fin 2 ≃ P)
    (e0 : Y (e 0) ≃ Fin (r+1)) (e1 : Y (e 1) ≃ Fin (s+1))
    {p : MvPolynomial (MatrixCoord (PairIdx r s)) ℝ} (hp : localInvariant p) :
    multiLocalInvariant Y (MvPolynomial.rename (coordsToMulti (twoIndex Y e e0 e1).symm) p) := by
  intro U hU A
  rw [eval_coordsToMulti,eval_coordsToMulti]
  let k := (twoIndex Y e e0 e1).symm
  let X := reindexMap e0.symm (U (e 0))
  let Z := reindexMap e1.symm (U (e 1))
  have hX : X.conjTranspose*X=1 := reindex_unitary e0.symm (hU (e 0))
  have hZ : Z.conjTranspose*Z=1 := reindex_unitary e1.symm (hU (e 1))
  have hc : reindexMap k (multiAction Y U A) =
      (X ⊗ₖ Z) * reindexMap k A * (X ⊗ₖ Z).conjTranspose := by
    unfold multiAction
    change reindexMap k ((multiTensorMatrix Y U) * A * (multiTensorMatrix Y U).conjTranspose) = _
    have hC : reindexMap k (multiTensorMatrix Y U).conjTranspose =
        (reindexMap k (multiTensorMatrix Y U)).conjTranspose := rfl
    rw [reindexMap_mul,reindexMap_mul,hC]
    have hT : reindexMap k (multiTensorMatrix Y U)=X⊗ₖZ := two_tensorMatrix Y e e0 e1 U
    rw [hT]
  change MvPolynomial.eval (coords (reindexMap k (multiAction Y U A))) p = _
  rw [hc]
  exact hp X Z hX hZ (reindexMap k A)

#print axioms two_action_invariant_pullback
end CDBipartite
