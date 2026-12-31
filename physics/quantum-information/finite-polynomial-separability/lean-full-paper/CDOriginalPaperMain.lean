import CDPhysicalAffineMain
import CDPlaneAmbientTests
import CDCopyBoolean
import CDActualLowDimBridge
import OpenBallMultipartite24

namespace ChenDokovic
open scoped Matrix Matrix.Norms.Elementwise BigOperators ComplexOrder
noncomputable section

theorem paper_partII_allCut_count (P : Type*) [Fintype P]
    (Y : P→Type*) [∀ i,Fintype (Y i)] [∀ i,Nonempty (Y i)]
    (h : 3≤Fintype.card (CDBipartite.Active Y)) :
    ¬HasFiniteMultipartiteAllCutStrictPPTTests24 Y := by
  classical
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 3)≤Fintype.card (CDBipartite.Active Y) from by simpa using h)
  let j : Fin 3↪P := emb.trans ⟨Subtype.val,Subtype.val_injective⟩
  have hj (i : Fin 3) : Nontrivial (Y (j i)) :=
    Fintype.one_lt_card_iff_nontrivial.mp (emb i).2
  exact noFiniteAllCutStrictPPT_ofNontrivialFactors24 Y j hj

/-- One root for all affirmative mathematical conclusions of the four-part paper.
The imported historical kernels and each newly proved bridge are genuine definitions
and theorems, with no unproved low-dimensional PPT or affine-open witness premise. -/
theorem exact_original_paper_main :
    -- Part I: all three formulations equivalent to the classification criterion.
    (∀ (P : Type*) [Fintype P] (Y : P→Type*) [∀ i,Fintype (Y i)] [∀ i,Nonempty (Y i)],
      (CDBipartite.HasMultiTraceOneTests Y ↔ CDBipartite.PartIDimensionCriterion Y) ∧
      (CDBipartite.HasMultiDensityTests Y ↔ CDBipartite.PartIDimensionCriterion Y) ∧
      (CDBipartite.HasMultiHomogeneousInvariantTests Y ↔ CDBipartite.PartIDimensionCriterion Y)) ∧
    -- Part II: all finite multipartite dimensions with at least three active sites.
    (∀ (P : Type*) [Fintype P] (Y : P→Type*) [∀ i,Fintype (Y i)] [∀ i,Nonempty (Y i)],
      3≤Fintype.card (CDBipartite.Active Y) → ¬HasFiniteMultipartiteAllCutStrictPPTTests24 Y) ∧
    -- Part II: the exact plane is the union of two basic-closed pieces, with no single piece.
    ((∀ a b, qPlaneState24 a b∈multiSeparableCone24 (fun _ : Fin 3=>Bool) ↔
      (2*a^2≤1 ∧ b^2≤1) ∨ b^2≤4*a^2*(1-a^2)) ∧
      ¬∃ (N : ℕ) (p : Fin N→MvPolynomial (Fin 2) ℝ),∀ a b,
        qPlaneState24 a b∈multiSeparableCone24 (fun _ : Fin 3=>Bool) ↔
        ∀ j,0≤MvPolynomial.eval ![a,b] (p j)) :=
  ⟨@CDBipartite.partI_actual_full,@paper_partII_allCut_count,qPlane_minimum_two_basic_pieces⟩

-- These exact theorem aliases complete the same package without forcing all
-- unrelated ambient type universes and witness families into one quantifier.
theorem exact_paper_partII_quantified_arc : type_of% @qPlane_actual_ambient_quantified := @qPlane_actual_ambient_quantified
theorem exact_paper_partIII_affine_open : type_of% @CD_actual_full_affine_ball := @CD_actual_full_affine_ball
theorem exact_paper_partIII_positive_error : type_of% @CD_no_ae_finite_conjunction := @CD_no_ae_finite_conjunction
theorem exact_paper_partIII_three_signs : type_of% @CD_sign_pattern_on_open_ball := @CD_sign_pattern_on_open_ball
theorem exact_paper_partIV_finite_copy : type_of% @CDBipartite.no_finite_complete_copy_witnesses := @CDBipartite.no_finite_complete_copy_witnesses
theorem exact_paper_partIV_boolean : type_of% @CDBipartite.no_finite_copy_boolean := @CDBipartite.no_finite_copy_boolean

/-- Global package: literal conjunction of the model-level statements of all four parts. -/
theorem exact_original_paper_all_parts :
    (type_of% @exact_original_paper_main) ∧
    (type_of% @exact_paper_partII_quantified_arc) ∧
    (type_of% @exact_paper_partIII_affine_open) ∧
    (type_of% @exact_paper_partIII_positive_error) ∧
    (type_of% @exact_paper_partIII_three_signs) ∧
    (type_of% @exact_paper_partIV_finite_copy) ∧
    (type_of% @exact_paper_partIV_boolean) :=
  ⟨@exact_original_paper_main,@exact_paper_partII_quantified_arc,@exact_paper_partIII_affine_open,
    @exact_paper_partIII_positive_error,@exact_paper_partIII_three_signs,@exact_paper_partIV_finite_copy,
    @exact_paper_partIV_boolean⟩

#print axioms exact_original_paper_all_parts
#print axioms exact_original_paper_main
#print axioms exact_paper_partII_quantified_arc
#print axioms exact_paper_partIII_affine_open
#print axioms exact_paper_partIII_positive_error
#print axioms exact_paper_partIII_three_signs
#print axioms exact_paper_partIV_finite_copy
#print axioms exact_paper_partIV_boolean
#print axioms CDBipartite.sep_one_three_iff
#print axioms CDBipartite.sep_two_two_iff
#print axioms qXState24_mem_iff_cosineHull
#print axioms actualFullAffineChart
#print axioms CDBipartite.copyWitness_real
end
end ChenDokovic
