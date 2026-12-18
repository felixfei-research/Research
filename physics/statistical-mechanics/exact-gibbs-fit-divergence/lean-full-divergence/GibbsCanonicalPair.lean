import GibbsCanonicalEval
import GibbsCoeffSeries
open scoped BigOperators ENNReal
open Set Filter MeasureTheory Function
namespace GibbsFit.Binary

theorem canonicalDensity_term_summable (D : CanonicalB1) (x : Configuration) :
    Summable (fun S : Finset ℕ=>D S (fun j=>x (j.val:ℤ))/(canonicalSupport S).card) := by
  let e := (Denumerable.eqv (Finset ℕ)).symm
  exact (e.summable_iff (f:=fun S : Finset ℕ=>D S (fun j=>x (j.val:ℤ))/(canonicalSupport S).card)).mp
    ((canonicalB1_to_interaction D).summable_density x)

noncomputable def canonicalDensityEvalLM (x : Configuration) : CanonicalB1 →ₗ[ℝ] ℝ where
  toFun D := (canonicalB1_to_interaction D).density x
  map_add' D E := by
    simp only [canonicalInteraction_density_tsum]
    exact (by
      have he (S : Finset ℕ) : (D+E) S (fun j=>x (j.val:ℤ))/(canonicalSupport S).card =
        D S (fun j=>x (j.val:ℤ))/(canonicalSupport S).card +
          E S (fun j=>x (j.val:ℤ))/(canonicalSupport S).card := by
        change (D S (fun j=>x (j.val:ℤ)) + E S (fun j=>x (j.val:ℤ)))/((canonicalSupport S).card:ℝ) = _
        exact add_div _ _ _
      simp_rw [he]
      exact (canonicalDensity_term_summable D x).tsum_add (canonicalDensity_term_summable E x))
  map_smul' c D := by
    simp only [canonicalInteraction_density_tsum]
    have he (S : Finset ℕ) : (c • D) S (fun j=>x (j.val:ℤ))/(canonicalSupport S).card =
      c*(D S (fun j=>x (j.val:ℤ))/(canonicalSupport S).card) := by
      change (c*_)/_ = _
      rw [mul_div_assoc]
    simp_rw [he,tsum_mul_left,smul_eq_mul]
    rfl

noncomputable def canonicalDensityEval (x : Configuration) : CanonicalB1 →L[ℝ] ℝ :=
  (canonicalDensityEvalLM x).mkContinuous 1 (fun D=>by
    change ‖(canonicalB1_to_interaction D).density x‖≤1*‖D‖
    rw [one_mul,← canonicalB1_norm_exact D]
    exact (canonicalB1_to_interaction D).density_bound x)

theorem canonicalDensityEval_apply (D : CanonicalB1) (x : Configuration) :
    canonicalDensityEval x D=(canonicalB1_to_interaction D).density x := rfl

noncomputable def canonicalSinglePair (j : ℕ) (u : ℝ) : CanonicalB1 :=
  lp.single 1 ({j}:Finset ℕ)
    (fun b=> -2*u * GibbsFlip.spin (b ⟨0,by simp [canonicalSupport]⟩) *
      GibbsFlip.spin (b ⟨j+1,by simp [canonicalSupport]⟩))
theorem canonicalSupport_pair_card (j : ℕ) : (canonicalSupport ({j}:Finset ℕ)).card=2 := by
  simp [canonicalSupport,Finset.card_insert_of_notMem]
theorem canonicalSinglePair_norm (j : ℕ) (u : ℝ) : ‖canonicalSinglePair j u‖≤2*|u| := by
  unfold canonicalSinglePair
  rw [lp.norm_single (by simp)]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro b
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  have H (b : Bool) : |GibbsFlip.spin b|=1 := by cases b <;> norm_num [GibbsFlip.spin]
  simp only [H,mul_one,le_refl]

theorem canonicalSinglePair_density (j : ℕ) (u : ℝ) (x : Configuration) :
    canonicalDensityEval x (canonicalSinglePair j u)=
      -(u*GibbsFlip.spin (x 0)*GibbsFlip.spin (x (j+1))) := by
  rw [canonicalDensityEval_apply,canonicalInteraction_density_tsum,tsum_eq_single ({j}:Finset ℕ)]
  · unfold canonicalSinglePair
    rw [lp.single_apply_self]
    change (-2*u*GibbsFlip.spin (x 0)*GibbsFlip.spin (x ((j+1:ℕ):ℤ)))/
      ((canonicalSupport ({j}:Finset ℕ)).card:ℝ)=_
    rw [canonicalSupport_pair_card]
    push_cast
    ring
  · intro i hi
    unfold canonicalSinglePair
    rw [lp.single_apply_ne _ _ _ hi]
    simp

noncomputable def canonicalPairInteraction (a : PairCoeffs) : CanonicalB1 :=
  ∑' j,canonicalSinglePair j (a (j+1))
theorem canonicalPairInteraction_summable (a : PairCoeffs) :
    Summable (fun j=>‖canonicalSinglePair j (a (j+1))‖) :=
  Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun j=>canonicalSinglePair_norm j _)
    (((summable_nat_add_iff 1).mpr (pairCoeffs_summable_abs a)).mul_left 2)
theorem canonicalPairInteraction_density (a : PairCoeffs) (h0 : a 0=0) (x : Configuration) :
    (canonicalB1_to_interaction (canonicalPairInteraction a)).density x =
      (pairInteraction a (pairCoeffs_summable_abs a)).density x := by
  rw [← canonicalDensityEval_apply,canonicalPairInteraction,ContinuousLinearMap.map_tsum _
    (canonicalPairInteraction_summable a).of_norm]
  simp_rw [canonicalSinglePair_density]
  rw [pairInteraction_density_explicit]
  have hs : Summable (fun r=> -(a r * GibbsFlip.spin (x 0)*GibbsFlip.spin (x (r:ℤ)))) :=
    (pairInteraction a (pairCoeffs_summable_abs a)).summable_density x
  conv_rhs => rw [← hs.sum_add_tsum_nat_add 1]
  simp [h0]
theorem canonicalPairInteraction_norm (a : PairCoeffs) : ‖canonicalPairInteraction a‖≤2*‖a‖ := by
  have hsum := canonicalPairInteraction_summable a
  have hs := (summable_nat_add_iff 1).mpr (pairCoeffs_summable_abs a)
  calc
    _ ≤ ∑' j,‖canonicalSinglePair j (a (j+1))‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' j, 2*|a (j+1)| := hsum.tsum_le_tsum (fun j=>canonicalSinglePair_norm j _) (hs.mul_left 2)
    _ ≤ _ := by
      rw [pairCoeffs_norm_eq,tsum_mul_left,← (pairCoeffs_summable_abs a).sum_add_tsum_nat_add 1]
      simp
#print axioms canonicalPairInteraction_density
end GibbsFit.Binary

