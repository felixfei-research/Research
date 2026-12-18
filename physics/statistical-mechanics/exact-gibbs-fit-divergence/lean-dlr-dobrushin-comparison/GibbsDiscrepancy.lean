import GibbsSharedUpdate
open scoped BigOperators
open Function Set
namespace GibbsFit.Binary
variable {I : Type*} [Fintype I] [DecidableEq I]
theorem sharedHeatBath_discrepancy_at (w v : Word I→ℝ) (i : I) (m : Coupling I) :
    discrepancy i (sharedHeatBath w v i m) =
      ∑ z, m z * |plusKernel w i z.1 - plusKernel v i z.2| := by
  classical
  have hh := sum_massPush (sharedUpdateMass w v i m) (sharedUpdate i)
    (fun z => if z.1 i ≠ z.2 i then (1:ℝ) else 0)
  simp only [mul_ite,mul_one,mul_zero] at hh
  change discrepancy i (sharedHeatBath w v i m) = _ at hh
  rw [hh,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  rw [Fintype.sum_prod_type,← jointCoin_discrepancy]
  simp only [sharedUpdate,update_self,sharedUpdateMass,mul_ite,mul_zero,Finset.mul_sum]
theorem sharedHeatBath_discrepancy_off (w v : Word I→ℝ) (i j : I) (h : j≠i)
    (m : Coupling I) :
    discrepancy j (sharedHeatBath w v i m) = discrepancy j m := by
  classical
  have hh := sum_massPush (sharedUpdateMass w v i m) (sharedUpdate i)
    (fun z => if z.1 j ≠ z.2 j then (1:ℝ) else 0)
  simp only [mul_ite,mul_one,mul_zero] at hh
  change discrepancy j (sharedHeatBath w v i m) = _ at hh
  rw [hh,Fintype.sum_prod_type]
  unfold discrepancy
  apply Finset.sum_congr rfl
  intro z _
  rw [Fintype.sum_prod_type]
  simp only [sharedUpdate,update_of_ne h,sharedUpdateMass]
  change (∑ a : Bool, ∑ b : Bool,
    if z.1 j ≠ z.2 j then m z * jointCoin (plusKernel w i z.1) (plusKernel v i z.2) a b
    else 0) = (if z.1 j ≠ z.2 j then m z else 0)
  by_cases hz : z.1 j ≠ z.2 j
  · simp only [if_pos hz]
    simp_rw [← Finset.mul_sum,jointCoin_row]
    rw [Fintype.sum_bool]
    simp only [wordCoin]
    ring
  · simp [hz]
theorem optimal_hamming_site_bound (w v : Word I→ℝ) (hw : ∀ x,0<w x) (hv : ∀ x,0<v x)
    (m : Coupling I) (hm : m ∈ couplingSet w v)
    (hmin : IsMinOn totalDisagreement (couplingSet w v) m) (i : I) :
    discrepancy i m ≤ ∑ z, m z*|plusKernel w i z.1 - plusKernel v i z.2| := by
  let next := sharedHeatBath w v i m
  have hn : next ∈ couplingSet w v := ⟨sharedHeatBath_nonneg w v hw hv i m hm.1,
    hasMarginals_sharedHeatBath w v hw hv i m hm.2⟩
  have h := hmin hn
  change totalDisagreement m ≤ totalDisagreement next at h
  have he : ∑ j ∈ Finset.univ.erase i, discrepancy j next =
      ∑ j ∈ Finset.univ.erase i, discrepancy j m := by
    apply Finset.sum_congr rfl
    intro j hj
    exact sharedHeatBath_discrepancy_off w v i j (Finset.mem_erase.mp hj).1 m
  unfold totalDisagreement at h
  rw [← Finset.sum_erase_add _ (fun j => discrepancy j m) (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (fun j => discrepancy j next) (Finset.mem_univ i),he] at h
  exact (le_of_add_le_add_left h).trans_eq (sharedHeatBath_discrepancy_at w v i m)
#print axioms optimal_hamming_site_bound
end GibbsFit.Binary

