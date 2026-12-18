import GibbsPairB1Bridge
open scoped BigOperators ENNReal
open Set Filter MeasureTheory Function
namespace GibbsFit.Binary
variable {k : ℕ}

theorem pairDensity_neg (a : ℕ→ℝ) (ha : Summable (fun r=>|a r|))
    (hneg : Summable (fun r=>|-(a r)|)) (x : Configuration) :
    (pairInteraction (fun r=>-a r) hneg).density x= -(pairInteraction a ha).density x := by
  simp only [pairInteraction_density_explicit,neg_mul,neg_neg]
  rw [← tsum_neg]
  simp

noncomputable def infinitePairFitResidual (f : Block k→ℝ) (a : ℕ→ℝ)
    (ha : Summable (fun r=>|a r|)) : AbsInteraction :=
  (blockInteraction f).merge (pairInteraction (fun r=>-a r) (by simpa using ha))

theorem exact_pair_residual_tail_transfer (a : Fin (k+1)→ℝ) (A : ℕ→ℝ)
    (hA : Summable (fun r=>|A r|)) (x : Block k→ℝ) (M : ℝ)
    (hM : (1:ℝ)≤M)
    (htail : (∑' j, |A j-coeffExtend a j|)<1/4)
    (hfit : 2*M < quotientNorm (blockInteraction (x-finitePairPotential a))) :
    M < quotientNorm (infinitePairFitResidual x A hA) := by
  let a₁ := coeffExtend a
  have ha₁ := coeffExtend_summable_abs a
  let b (j : ℕ) := A j-a₁ j
  have hbq : Summable (fun j=>|b j|) := by
    exact Summable.of_nonneg_of_le (fun _=>abs_nonneg _) (fun _=>abs_sub _ _) (hA.add ha₁)
  let Z := blockInteraction (x-finitePairPotential a)
  let D := infinitePairFitResidual x A hA
  let E := pairInteraction b hbq
  have hZD : PhysicallyEquivalent Z (D.merge E) := by
    refine ⟨0,?_⟩
    intro ν _ hν
    have h (y : Configuration) : (D.merge E).density y=Z.density y := by
      simp only [D, E, infinitePairFitResidual, AbsInteraction.merge_density, blockInteraction_density]
      rw [pairDensity_neg]
      have hsum : (pairInteraction b hbq).density y+(pairInteraction a₁ ha₁).density y =
        (pairInteraction A hA).density y := by
        have hh := pairInteraction_density_add b a₁ hbq ha₁
          (show Summable (fun r=>|b r+a₁ r|) by simpa [b] using hA) y
        simpa only [b,sub_add_cancel] using hh.symm
      have he : (pairInteraction a₁ ha₁).density y = finitePairPotential a (cut (k+1) y) := by
        rw [pairInteraction_density_explicit,tsum_eq_sum (s:=Finset.range (k+1)) (fun r hr=>by
          have h : ¬r<k+1 := by simpa using hr
          simp [a₁,coeffExtend,h]),← Fin.sum_univ_eq_sum_range]
        unfold finitePairPotential
        apply Finset.sum_congr rfl
        intro r _
        dsimp only [a₁]
        rw [coeffExtend_fin]
        unfold bond cut
        simp only [Fin.val_zero,Nat.cast_zero]
        ring
      simp only [Z,blockInteraction_density,Pi.sub_apply]
      change x (cut (k+1) y) + -(pairInteraction A hA).density y + E.density y =
        x (cut (k+1) y) - finitePairPotential a (cut (k+1) y)
      dsimp [E] at *
      linarith
    have hi := integral_congr_ae (μ:=ν) (Eventually.of_forall h)
    rw [hi,sub_self]
  have ht := exact_quotient_norm_triangle_with_merge Z D E hZD
  have hE : quotientNorm E < 1/2 := by
    have hh := quotientNorm_le_normB_of_equivalent E E (PhysicallyEquivalent.refl E)
    exact (hh.trans (pairInteraction_norm_bound b hbq)).trans_lt (by dsimp [b,a₁]; linarith)
  change 2*M<quotientNorm Z at hfit
  change M<quotientNorm D
  linarith
#print axioms exact_pair_residual_tail_transfer
end GibbsFit.Binary

