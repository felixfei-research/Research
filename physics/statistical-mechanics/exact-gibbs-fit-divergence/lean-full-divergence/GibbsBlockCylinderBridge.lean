import GibbsStageCenterDLR
open scoped BigOperators ENNReal
open Set Function Filter MeasureTheory ProbabilityTheory
namespace GibbsFit.Binary
variable {k : ℕ}
def zeroBasedBlockSupport (k : ℕ) : Finset ℤ :=
  Finset.univ.image (fun x : Fin (k+1) => (x.val:ℤ))
theorem zeroBasedBlockSupport_card (k : ℕ) : (zeroBasedBlockSupport k).card=k+1 := by
  unfold zeroBasedBlockSupport
  rw [Finset.card_image_of_injective _ (fun a b h=>Fin.ext (Int.ofNat_inj.mp h)),Finset.card_univ,Fintype.card_fin]

def blockSupportWordSet (b : Block k) : Set (zeroBasedBlockSupport k → Bool) :=
  {x | ∀ i : Fin (k+1), x ⟨(i.val:ℤ),Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ = b i}

theorem block_cylinder_eq (b : Block k) :
    cut (k+1) ⁻¹' {b} = cylinder (zeroBasedBlockSupport k) (blockSupportWordSet b) := by
  ext x
  change cut (k+1) x = b ↔ ∀ i : Fin (k+1),x (i.val:ℤ)=b i
  exact funext_iff

theorem exact_DLR_block_profile_continuity (a b : ℕ→ℝ)
    (ha0 : a 0=0) (hb0 : b 0=0) (ha : Summable (fun r=>|a r|)) (hb : Summable (fun r=>|b r|))
    (hθ : 2*(∑' r,|a r|)<1) (μ ν : Measure Configuration)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : HasPairDLR a μ) (hν : HasPairDLR b ν) :
    ‖(cylinderMass (k:=k) μ)-cylinderMass ν‖ ≤
      (k+1:ℕ) *((∑' r,|a r-b r|)/(1-2*(∑' r,|a r|))) := by
  have hδ : 0≤(∑' r,|a r-b r|)/(1-2*(∑' r,|a r|)) :=
    div_nonneg (tsum_nonneg (fun r=>abs_nonneg _)) (sub_pos.mpr hθ).le
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hδ)).mpr
  intro w
  simp only [Pi.sub_apply,Real.norm_eq_abs,cylinderMass,block_cylinder_eq]
  rw [← zeroBasedBlockSupport_card]
  exact actual_Dobrushin_comparison_for_full_DLR a b ha0 hb0 ha hb hθ μ ν hμ hν
    (zeroBasedBlockSupport k) (blockSupportWordSet w) (MeasurableSet.of_discrete)
#print axioms exact_DLR_block_profile_continuity
end GibbsFit.Binary

