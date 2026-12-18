import GinibreBulkMarginal
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Cast

open MeasureTheory Filter Set Matrix Finset
open scoped ENNReal Topology Real BigOperators Matrix
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 2000000

def bulkPlainWeightedMoment (n k : ℕ) (y₀ a : ℝ) (h : ℝ × ℝ → ℂ) : ℂ :=
  ∫ x : Fin k → ℝ × ℝ, (∏ i,h (x i))*bulkCorrDet (bulkPhysicalK n y₀ a) k x
    ∂bulkPhysicalMu k

lemma bulkPartialWeightedMoment_zero (n k : ℕ) (y₀ a : ℝ) (h : ℝ × ℝ → ℂ) :
    bulkPartialWeightedMoment n 0 k y₀ a h = bulkPlainWeightedMoment n k y₀ a h := by
  let En := finCongr (Nat.zero_add k)
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin k => ℝ × ℝ) En
  have hmp : MeasurePreserving E (bulkPhysicalMu (0+k)) (bulkPhysicalMu k) :=
    measurePreserving_piCongrLeft (fun _ : Fin k => bulkHalfPlane) En
  unfold bulkPartialWeightedMoment bulkPlainWeightedMoment
  rw [← hmp.integral_comp']
  apply integral_congr_ae
  filter_upwards [] with x
  have hE (i : Fin (0+k)) : E x (En i) = x i :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ × ℝ) En x i
  have hK : bulkCorrDet (bulkPhysicalK n y₀ a) k (E x) = bulkCorrDet (bulkPhysicalK n y₀ a) (0+k) x := by
    unfold bulkCorrDet
    rw [← Matrix.det_submatrix_equiv_self En (Matrix.of (fun i j => bulkPhysicalK n y₀ a (E x i) (E x j)))]
    congr 1
    all_goals ext i j <;> simp [hE]
  rw [hK]
  unfold bulkTailWeight
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have hi : En (Fin.natAdd 0 i) = i := by apply Fin.ext; simp [En]
  rw [← hE (Fin.natAdd 0 i), hi]

lemma bulkPartialWeightedMoment_desc (n l k : ℕ) (y₀ a : ℝ) (h : ℝ × ℝ → ℂ)
    (hm : Measurable h) (hb : ∀ t, ‖h t‖ ≤ 1) (hk : l+k ≤ n+1) :
    bulkPartialWeightedMoment n l k y₀ a h =
      (((n+1-k).descFactorial l:ℕ):ℂ)*bulkPlainWeightedMoment n k y₀ a h := by
  induction l with
  | zero => simp [bulkPartialWeightedMoment_zero]
  | succ l ih =>
    rw [bulkPartialWeightedMoment_succ n l k y₀ a h hm hb,ih (by omega),Nat.descFactorial_succ,Nat.cast_mul]
    have h₁ : (((n+1-k-l:ℕ):ℂ)) = (((n+1:ℕ):ℂ)-(l+k:ℕ)) := by
      rw [show n+1-k-l = n+1-(l+k) by omega,Nat.cast_sub (show l+k ≤ n+1 by omega)]
    rw [h₁]
    ring

lemma bulkPhysical_choose_subset (n : ℕ) (y₀ a : ℝ) (h : ℝ × ℝ → ℂ)
    (s : Finset (Fin (n+1))) :
    (∫ x : Fin (n+1) → ℝ × ℝ, (∏ i ∈ s,h (x i))*bulkCorrDet (bulkPhysicalK n y₀ a) (n+1) x
      ∂bulkPhysicalMu (n+1)) =
      bulkPartialWeightedMoment n (n+1-s.card) s.card y₀ a h := by
  classical
  let k := s.card
  let l := n+1-k
  have hk : k ≤ n+1 := by unfold k; simpa using Finset.card_le_univ s
  let E₁ : Fin k ≃ {i : Fin (n+1) // i ∈ s} := Fintype.equivOfCardEq (by simp [k])
  let E₀ : Fin l ≃ {i : Fin (n+1) // i ∉ s} := Fintype.equivOfCardEq (by simp [l,k,Fintype.card_subtype_compl])
  let E : Fin (l+k) ≃ Fin (n+1) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr E₀ E₁).trans
      ((Equiv.sumComm _ _).trans (Equiv.sumCompl (fun i : Fin (n+1) => i ∈ s))))
  let Φ := MeasurableEquiv.piCongrLeft (fun _ : Fin (n+1) => ℝ × ℝ) E
  have hmp : MeasurePreserving Φ (bulkPhysicalMu (l+k)) (bulkPhysicalMu (n+1)) :=
    measurePreserving_piCongrLeft (fun _ : Fin (n+1) => bulkHalfPlane) E
  rw [← hmp.integral_comp']
  unfold bulkPartialWeightedMoment
  apply integral_congr_ae
  filter_upwards [] with x
  have hΦ (i : Fin (l+k)) : Φ x (E i) = x i :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ × ℝ) E x i
  have hK : bulkCorrDet (bulkPhysicalK n y₀ a) (n+1) (Φ x) =
      bulkCorrDet (bulkPhysicalK n y₀ a) (l+k) x := by
    unfold bulkCorrDet
    rw [← Matrix.det_submatrix_equiv_self E (Matrix.of (fun i j => bulkPhysicalK n y₀ a (Φ x i) (Φ x j)))]
    congr 1
    all_goals ext i j <;> simp [hΦ]
  rw [hK]
  congr 1
  unfold bulkTailWeight
  have hE (i : Fin k) : E (Fin.natAdd l i) = (E₁ i).val := by simp [E,finSumFinEquiv_symm_apply_natAdd]
  have hi (i : Fin k) : h (x (Fin.natAdd l i)) = h (Φ x (E₁ i).val) := by
    rw [← hΦ, hE]
  change (∏ i ∈ s,h (Φ x i)) = ∏ i : Fin k, h (x (Fin.natAdd l i))
  simp_rw [hi]
  calc
    _ = ∏ i : {i : Fin (n+1) // i ∈ s}, h (Φ x i.val) := (Finset.prod_attach _ _).symm
    _ = _ := (E₁.prod_comp (fun i => h (Φ x i.val))).symm

lemma bulk_subset_average (n : ℕ) (y₀ a : ℝ) (h : ℝ × ℝ → ℂ)
    (hm : Measurable h) (hb : ∀ t, ‖h t‖ ≤ 1) (s : Finset (Fin (n+1))) :
    (∫ x : Fin (n+1) → ℝ × ℝ, (∏ i ∈ s,h (x i))*bulkCorrDet (bulkPhysicalK n y₀ a) (n+1) x
      ∂bulkPhysicalMu (n+1)) =
      (((n+1-s.card).factorial:ℕ):ℂ)*bulkPlainWeightedMoment n s.card y₀ a h := by
  have hk : s.card ≤ n+1 := by simpa using Finset.card_le_univ s
  rw [bulkPhysical_choose_subset,bulkPartialWeightedMoment_desc n (n+1-s.card) s.card y₀ a h hm hb (by omega),
    Nat.descFactorial_self]

def bulkFiniteLaplace (n : ℕ) (y₀ a : ℝ) (h : ℝ × ℝ → ℂ) : ℂ :=
  (((n+1:ℕ).factorial:ℕ):ℂ)⁻¹ *
    ∫ x : Fin (n+1) → ℝ × ℝ, (∏ i, (1+h (x i)))*
      bulkCorrDet (bulkPhysicalK n y₀ a) (n+1) x ∂bulkPhysicalMu (n+1)

theorem bulk_actual_finite_Laplace_series (n : ℕ) (y₀ a : ℝ) (h : ℝ × ℝ → ℂ)
    (hm : Measurable h) (hb : ∀ t, ‖h t‖ ≤ 1) :
    bulkFiniteLaplace n y₀ a h = ∑' k : ℕ, (k.factorial:ℂ)⁻¹*bulkPlainWeightedMoment n k y₀ a h := by
  classical
  let N := n+1
  let d := fun (k : ℕ) => (((N-k).factorial:ℕ):ℂ)*bulkPlainWeightedMoment n k y₀ a h
  have hint (s : Finset (Fin N)) : Integrable (fun x =>
      (∏ i ∈ s,h (x i))*bulkCorrDet (bulkPhysicalK n y₀ a) N x) (bulkPhysicalMu N) := by
    apply bulkCorrDet_integrable
    · exact Finset.measurable_prod _ (fun i _ => hm.comp (measurable_pi_apply i))
    · intro x
      rw [norm_prod]
      exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => hb _)
  change ((N.factorial:ℂ)⁻¹) * (∫ x : Fin N → ℝ × ℝ, (∏ i, (1+h (x i)))*
      bulkCorrDet (bulkPhysicalK n y₀ a) N x ∂bulkPhysicalMu N) = _
  have hexpand (x : Fin N → ℝ × ℝ) : (∏ i, (1+h (x i))) =
      ∑ s ∈ (Finset.univ : Finset (Fin N)).powerset, ∏ i ∈ s,h (x i) := by
    simp only [add_comm (1:ℂ),Finset.prod_add,Finset.prod_const_one,mul_one]
  simp_rw [hexpand]

  simp_rw [Finset.sum_mul]
  rw [integral_finset_sum _ (fun s _ => hint s)]
  have hsum :
      (∑ s ∈ (Finset.univ : Finset (Fin N)).powerset,
        ∫ x : Fin N → ℝ × ℝ, (∏ i ∈ s,h (x i))*bulkCorrDet (bulkPhysicalK n y₀ a) N x
          ∂bulkPhysicalMu N) = ∑ s ∈ (Finset.univ : Finset (Fin N)).powerset, d s.card := by
    apply Finset.sum_congr rfl
    intro s _
    exact bulk_subset_average n y₀ a h hm hb s
  rw [hsum]
  change ((N.factorial:ℂ)⁻¹) *
      (∑ s ∈ (Finset.univ : Finset (Fin N)).powerset, d s.card) = _
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun s : Finset (Fin N) => s.card) (t := Finset.range (N+1))
    (fun s (hs : s ∈ (Finset.univ : Finset (Fin N)).powerset) =>
      Finset.mem_range.mpr (by dsimp; have h := card_le_univ s; simp only [Fintype.card_fin] at h; omega))]
  have hBucket (k : ℕ) :
      (∑ s ∈ ((Finset.univ : Finset (Fin N)).powerset.filter fun s => s.card=k), d s.card) =
        (N.choose k:ℂ)*d k := by
    rw [← Finset.powersetCard_eq_filter]
    calc
      _ = ∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard k, d k := by
        apply Finset.sum_congr rfl
        intro s hs
        rw [(Finset.mem_powersetCard.mp hs).2]
      _ = _ := by simp
  simp_rw [hBucket]
  rw [Finset.mul_sum,tsum_eq_sum (s := Finset.range (N+1))]
  · apply Finset.sum_congr rfl
    intro k hk
    have hkl : k ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hc : ((N.choose k:ℕ):ℂ) * (k.factorial:ℂ) *
        (((N-k).factorial:ℕ):ℂ) = (N.factorial:ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkl
    unfold d
    have hn : (N.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero N)
    have hkn : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero k)
    field_simp [hn,hkn]
    linear_combination hc * bulkPlainWeightedMoment n k y₀ a h
  · intro k hk
    have hkn : n+1 < k := by
      have hn : ¬ k < N+1 := fun hh => hk (Finset.mem_range.mpr hh)
      omega
    unfold bulkPlainWeightedMoment
    simp_rw [bulkCorrDet_above_rank n k y₀ a hkn, mul_zero,integral_zero]
    exact mul_zero _

#print axioms bulk_actual_finite_Laplace_series
end
end GinibreWall
