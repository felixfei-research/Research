import GibbsInfiniteInfluence
open scoped BigOperators
open Function Set Filter MeasureTheory
namespace GibbsFit.Binary

def interactionAnchors (S : Finset ℤ) (r : ℕ) : Finset ℤ :=
  S ∪ S.image (fun j=>j-(r:ℤ))

noncomputable def boundaryTerm (a : ℕ→ℝ) (S : Finset ℤ) (x : Configuration) (r : ℕ) : ℝ :=
  ∑ j ∈ interactionAnchors S r, -(a r * GibbsFlip.spin (x j)*GibbsFlip.spin (x (j+r)))

noncomputable def boundaryEnergy (a : ℕ→ℝ) (S : Finset ℤ) (x : Configuration) : ℝ :=
  ∑' r, boundaryTerm a S x r

theorem interactionAnchors_card (S : Finset ℤ) (r : ℕ) :
    (interactionAnchors S r).card ≤ 2*S.card := by
  unfold interactionAnchors
  exact (Finset.card_union_le _ _).trans (by linarith [Finset.card_image_le (f:=fun j : ℤ=>j-(r:ℤ)) (s:=S)])

theorem boundaryTerm_norm (a : ℕ→ℝ) (S : Finset ℤ) (x : Configuration) (r : ℕ) :
    ‖boundaryTerm a S x r‖ ≤ (2*S.card:ℕ)*|a r| := by
  unfold boundaryTerm
  calc
    _ ≤ ∑ j ∈ interactionAnchors S r, ‖-(a r * GibbsFlip.spin (x j)*GibbsFlip.spin (x (j+r)))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ j ∈ interactionAnchors S r, |a r| := by
      apply Finset.sum_le_sum
      intro j hj
      rw [Real.norm_eq_abs,abs_neg,abs_mul,abs_mul]
      simpa [mul_assoc] using (mul_le_mul_of_nonneg_left
        (mul_le_mul (spin_abs_le_one (x j)) (spin_abs_le_one (x (j+r))) (abs_nonneg _) zero_le_one)
        (abs_nonneg (a r)))
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      have hc : ((interactionAnchors S r).card:ℝ) ≤ ((2*S.card:ℕ):ℝ) := by exact_mod_cast interactionAnchors_card S r
      exact mul_le_mul_of_nonneg_right hc (abs_nonneg (a r))
theorem boundaryTerm_summable (a : ℕ→ℝ) (ha : Summable (fun r=>|a r|))
    (S : Finset ℤ) (x : Configuration) : Summable (boundaryTerm a S x) :=
  Summable.of_norm_bounded (ha.mul_left ((2*S.card:ℕ):ℝ)) (boundaryTerm_norm a S x)

theorem boundaryTerm_exact_difference (a : ℕ→ℝ) (ha0 : a 0=0) (S : Finset ℤ)
    (z : ℤ) (hz : z ∈ S) (x : Configuration) (r : ℕ) :
    boundaryTerm a S (update x z true) r-boundaryTerm a S (update x z false) r =
      -generalPairFieldTerm a z r x := by
  by_cases hr : r=0
  · simp [hr,ha0,boundaryTerm,generalPairFieldTerm]
  · have hrZ : (r:ℤ)≠0 := by exact_mod_cast hr
    let T : Finset ℤ := {z,z-(r:ℤ)}
    have hT : T ⊆ interactionAnchors S r := by
      intro j hj
      simp [T] at hj
      obtain rfl | rfl := hj
      · exact Finset.mem_union_left _ hz
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)
    have h1 : z+(r:ℤ)≠z := by omega
    have h2 : z-(r:ℤ)≠z := by omega
    let Q (j : ℤ) : ℝ :=
      -(a r * GibbsFlip.spin (update x z true j) * GibbsFlip.spin (update x z true (j+r))) -
      -(a r * GibbsFlip.spin (update x z false j) * GibbsFlip.spin (update x z false (j+r)))
    have hQ (j : ℤ) (hj : j ∈ interactionAnchors S r) (hn : j∉T) : Q j=0 := by
      have hne : j≠z := by intro h; exact hn (by simp [T,h])
      have hne₂ : j+(r:ℤ)≠z := by
        intro h'
        have he : j=z-(r:ℤ) := by omega
        exact hn (by simp [T,he])
      simp [Q,update_of_ne hne,update_of_ne hne₂]
    unfold boundaryTerm
    rw [← Finset.sum_sub_distrib]
    change (∑ j ∈ interactionAnchors S r,Q j) = _
    have he : (∑ j ∈ T,Q j)=Q z+Q (z-(r:ℤ)) := by simp [T,h2.symm]
    rw [← Finset.sum_subset hT hQ,he]
    have hu (b : Bool) : update x z b (z-(r:ℤ)+r) = b := by
      rw [show z-(r:ℤ)+r=z by omega,update_self]
    have hT : GibbsFlip.spin true=1 := by norm_num [GibbsFlip.spin]
    have hF : GibbsFlip.spin false = -1 := by norm_num [GibbsFlip.spin]
    simp only [Q,hu,update_self,update_of_ne h1,update_of_ne h2,hT,hF,generalPairFieldTerm]
    ring

theorem boundaryEnergy_exact_difference (a : ℕ→ℝ) (ha : Summable (fun r=>|a r|)) (ha0 : a 0=0)
    (S : Finset ℤ) (z : ℤ) (hz : z∈S) (x : Configuration) :
    boundaryEnergy a S (update x z true) - boundaryEnergy a S (update x z false) =
      -(∑' r,generalPairFieldTerm a z r x) := by
  unfold boundaryEnergy
  rw [← (boundaryTerm_summable a ha S _).tsum_sub (boundaryTerm_summable a ha S _),← tsum_neg]
  exact tsum_congr (boundaryTerm_exact_difference a ha0 S z hz x)
#print axioms boundaryEnergy_exact_difference
end GibbsFit.Binary

