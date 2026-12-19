import BoseActualChargedPowers

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Real InnerProductSpace
noncomputable section
namespace BoseTransfer
open Classical

theorem infiniteBondKernel_off_charge (β U μ J : ℝ) (a b : BondHistory)
    (hc : historyCharge a ≠ historyCharge b) :
    infiniteBondKernel β U μ J a b = 0 := by
  by_cases ht : Function.Injective (joinTimes a b)
  · have h (Q : ℕ) : bondKernel Q β U μ J a b = 0 := by
      rw [bondKernel,if_pos ht]
      apply kernel_zero_of_displacement_ne
      rw [joined_displacement]
      exact sub_ne_zero.mpr hc
    simp [infiniteBondKernel,h]
  · simp [infiniteBondKernel,bondKernel,ht]

theorem infiniteShiftedKernel_off_charge (β U μ J : ℝ) (r : ℤ) (a b : BondHistory)
    (hc : r+(historyCharge a-historyCharge b) ≠ 0) :
    infiniteShiftedKernel β U μ J r a b = 0 := by
  by_cases ht : Function.Injective (joinTimes a b)
  · have h (Q : ℕ) : shiftedBondKernel Q β U μ J r a b = 0 := by
      rw [shiftedBondKernel,if_pos ht]
      apply shiftedPathKernel_zero_of_imbalance
      rw [joined_displacement]
      exact hc
    simp [infiniteShiftedKernel,h]
  · simp [infiniteShiftedKernel,shiftedBondKernel,ht]

theorem ennEndpoint_left_off_charge (β U μ J : ℝ) (w : ℤ) (a : BondHistory)
    (hc : historyCharge a ≠ w) :
    ennEndpointKernel β U μ J w false a = 0 := by
  change infiniteShiftedKernel β U μ J w emptyBoseBondHistory a = _
  apply infiniteShiftedKernel_off_charge
  rw [empty_bose_history_charge]
  omega

theorem ennEndpoint_right_off_charge (β U μ J : ℝ) (w : ℤ) (a : BondHistory)
    (hc : historyCharge a ≠ w) :
    ennEndpointKernel β U μ J (-w) true a = 0 := by
  change infiniteShiftedKernel β U μ J (-w) a emptyBoseBondHistory = _
  apply infiniteShiftedKernel_off_charge
  rw [empty_bose_history_charge]
  omega

def historySector (w : ℤ) : Set BondHistory := {a | historyCharge a = w}

lemma historySector_measurable (w : ℤ) : MeasurableSet (historySector w) :=
  historyCharge_measurable (measurableSet_singleton w)

def blockRawKernel (β U μ J : ℝ) (w : ℤ) (z : BondHistory×BondHistory) : ℝ≥0∞ :=
  if z.1 ∈ historySector w ∧ z.2 ∈ historySector w then
    infiniteBondKernel β U μ J z.1 z.2 else 0

theorem blockRawKernel_measurable (β U μ J : ℝ) (w : ℤ) :
    Measurable (blockRawKernel β U μ J w) :=
  (infiniteBondKernel_measurable β U μ J).ite
    (((historySector_measurable w).preimage measurable_fst).inter
      ((historySector_measurable w).preimage measurable_snd)) measurable_const

def blockRealKernel (β U μ J : ℝ) (w : ℤ) (z : BondHistory×BondHistory) : ℝ :=
  (blockRawKernel β U μ J w z).toReal

theorem blockReal_memLp (β U μ J : ℝ) (hβ : 0 < β) (hU : 0 < U) (hJ : 0 ≤ J) (w : ℤ) :
    MemLp (blockRealKernel β U μ J w) 2 historyProduct := by
  apply (real_kernel_memLp (μ:=μ) hβ hU hJ).of_le_mul (c := 1)
    (blockRawKernel_measurable β U μ J w).ennreal_toReal.aestronglyMeasurable
  filter_upwards with z
  unfold blockRawKernel realHistoryKernel
  split <;> simp

def boseSectorKernelL2 (β U μ J : ℝ) (hβ : 0 < β) (hU : 0 < U) (hJ : 0 ≤ J) (w : ℤ) :
    HistL2 historyProduct :=
  (blockReal_memLp β U μ J hβ hU hJ w).toLp (blockRealKernel β U μ J w)

def boseSectorTransfer (β U μ J : ℝ) (hβ : 0 < β) (hU : 0 < U) (hJ : 0 ≤ J) (w : ℤ) :
    HistL2 bondMeasure →L[ℝ] HistL2 bondMeasure :=
  actualKernelTransfer bondMeasure (boseSectorKernelL2 β U μ J hβ hU hJ w)

theorem boseSectorKernel_positive_ae (β U μ J : ℝ) (hβ : 0 < β) (hU : 0 < U) (hJ : 0 < J) (w : ℤ) :
    ∀ᵐ z ∂historyProduct, 0 < blockRealKernel β U μ J w z ↔
      z.1 ∈ historySector w ∧ z.2 ∈ historySector w := by
  filter_upwards [actual_history_sector_support_ae β U μ J (mul_pos hβ hJ),
    infiniteKernel_finite_ae (μ:=μ) hβ hU hJ.le] with z h hf
  unfold blockRealKernel blockRawKernel
  split
  · rename_i hsec
    have hz : historyCharge z.1 = historyCharge z.2 := hsec.1.trans hsec.2.symm
    exact iff_of_true (ENNReal.toReal_pos (ne_of_gt (h.mpr hz)) hf) hsec
  · rename_i hsec
    simp [hsec]

theorem block_iterate_eq_on_sector (β U μ J : ℝ) (w : ℤ) (f : BondHistory → ℝ≥0∞)
    (n : ℕ) (a : BondHistory) (ha : a ∈ historySector w) :
    positiveKernelIterate bondMeasure (blockRawKernel β U μ J w) f n a =
    positiveKernelIterate bondMeasure (fun z => infiniteBondKernel β U μ J z.1 z.2) f n a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [positiveKernelIterate,positiveKernelIterate]
    apply lintegral_congr
    intro b
    by_cases hb : b ∈ historySector w
    · rw [blockRawKernel,if_pos ⟨ha,hb⟩,ih b hb]
    · rw [blockRawKernel,if_neg (fun h => hb h.2)]
      have hn : historyCharge a ≠ historyCharge b := by
        intro he
        exact hb (he.symm.trans ha)
      rw [infiniteBondKernel_off_charge β U μ J a b hn,zero_mul,zero_mul]

theorem charged_chain_same_sector {n : ℕ} (β U μ J : ℝ) (w : ℤ)
    (H : Fin (n+1) → BondHistory) :
    ennEndpointKernel β U μ J w false (H 0) *
      (∏ i : Fin n, blockRawKernel β U μ J w (H i.castSucc,H i.succ)) *
      ennEndpointKernel β U μ J (-w) true (H (Fin.last n)) =
    ennEndpointKernel β U μ J w false (H 0) *
      (∏ i : Fin n, infiniteBondKernel β U μ J (H i.castSucc) (H i.succ)) *
      ennEndpointKernel β U μ J (-w) true (H (Fin.last n)) := by
  by_cases h0 : H 0 ∈ historySector w
  · by_cases hall : ∀ i, H i ∈ historySector w
    · congr 1
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      rw [blockRawKernel,if_pos (And.intro (hall i.castSucc) (hall i.succ))]
    · have hne : ∃ i : Fin n, historyCharge (H i.castSucc) ≠ historyCharge (H i.succ) := by
        by_contra hn
        push_neg at hn
        apply hall
        intro i
        induction i using Fin.induction with
        | zero => exact h0
        | succ i ih => exact (hn i).symm.trans ih
      obtain ⟨i,hi⟩ := hne
      have hh : ¬ (H i.castSucc ∈ historySector w ∧ H i.succ ∈ historySector w) :=
        fun h => hi (h.1.trans h.2.symm)
      have h1 : (∏ i : Fin n, blockRawKernel β U μ J w (H i.castSucc,H i.succ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [blockRawKernel,hh])
      have h2 : (∏ i : Fin n, infiniteBondKernel β U μ J (H i.castSucc) (H i.succ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (infiniteBondKernel_off_charge β U μ J _ _ hi)
      rw [h1,h2]
  · simp only [ennEndpoint_left_off_charge β U μ J w (H 0) h0,zero_mul]

theorem actual_bose_charged_sector_powers {n : ℕ} (hn : 1 ≤ n)
    (β U μ J : ℝ) (hβ : 0 < β) (hU : 0 < U) (hJ : 0 ≤ J) (w : ℤ) :
    (⨆ Q : ℕ, ENNReal.ofReal (BoseWinding.chargedZ (n+2) Q (by omega) β U μ J w)) =
      ENNReal.ofReal ⟪((boseSectorTransfer β U μ J hβ hU hJ w)^n)
        (boseEndpointL2 β U μ J hβ hU hJ (-w) true), boseEndpointL2 β U μ J hβ hU hJ w false⟫_ℝ := by
  letI : SigmaFinite bondMeasure := bondMeasure_sigmaFinite
  let K := boseSectorKernelL2 β U μ J hβ hU hJ w
  let f := boseEndpointL2 β U μ J hβ hU hJ (-w) true
  let g := boseEndpointL2 β U μ J hβ hU hJ w false
  let k := blockRealKernel β U μ J w
  let E := blockRawKernel β U μ J w
  let F := ennEndpointKernel β U μ J (-w) true
  let G := ennEndpointKernel β U μ J w false
  have hm := blockRawKernel_measurable β U μ J w
  have hp : E =ᵐ[historyProduct] fun z => ENNReal.ofReal (k z) := by
    filter_upwards [infiniteKernel_finite_ae (μ:=μ) hβ hU hJ] with z hz
    unfold E k blockRealKernel
    apply (ENNReal.ofReal_toReal _).symm
    unfold blockRawKernel
    split
    · exact hz
    · simp
  obtain hEq := kernel_powers_linear_chain_raw bondMeasure K f g k hm.ennreal_toReal
    (MemLp.coeFn_toLp (blockReal_memLp β U μ J hβ hU hJ w)).symm (fun _ => ENNReal.toReal_nonneg)
    (boseEndpointL2_ae_nonnegative β U μ J hβ hU hJ (-w) true)
    (boseEndpointL2_ae_nonnegative β U μ J hβ hU hJ w false)
    E F G hm (ennEndpoint_measurable β U μ J (-w) true) (ennEndpoint_measurable β U μ J w false)
    hp (boseEndpointL2_represents β U μ J hβ hU hJ (-w) true)
    (boseEndpointL2_represents β U μ J hβ hU hJ w false) n
  refine (actual_charged_partition_as_linear_chain hn β U μ J (mul_nonneg hβ.le hJ) w).symm.trans ?_
  refine (lintegral_congr ?_).trans hEq
  intro H
  exact (charged_chain_same_sector β U μ J w H).symm

#print axioms actual_bose_charged_sector_powers
#print axioms block_iterate_eq_on_sector
end BoseTransfer
