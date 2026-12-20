import FermionicRecovery.ActualOneBodyWeakAxisTools
import FermionicRecovery.WeightedActualQuotients
import FermionicRecovery.ExactMinimumRatioMasks

/-!
# Actual quotient cost of keep, lost, or unchanged one-body factors
The single bound applies to each literal factor inserted into the kept
and lost states. Uniform at fixed ε, independent of α=0 conventions.
The right side has only whole one-body weak derivatives, no phase
derivative assumptions or pointwise root differentiation.
-/
open MeasureTheory Filter Set Function
open scoped Topology ContDiff
namespace FermionicRecovery
open FermionicCompactness FermionicReservoir
set_option maxHeartbeats 1350000

inductive MinimumMaskKind
  | one | keep | lost

noncomputable def minimumMask (t : MinimumMaskKind) (ε a b : ℝ) : ℝ :=
  match t with
  | .one => 1
  | .keep => minimumKeep ε a b
  | .lost => minimumLost ε a b

noncomputable def equalRootMask (t : MinimumMaskKind) (ε : ℝ) : ℝ :=
  match t with
  | .one => 1
  | .keep => √(1-ε)
  | .lost => √ε

theorem actual_minimumMask_measurable {α : Type*} [MeasurableSpace α]
    (t : MinimumMaskKind) (ε : ℝ) {a b : α → ℝ} (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun x => minimumMask t ε (a x) (b x)) := by
  have hr : Measurable (fun x => minimumDefectRatio (a x) (b x)) :=
    ((ha.sub hb).max measurable_const).div ha
  have hm : Measurable (fun x => minimumKeep ε (a x) (b x)) :=
    measurable_const.mul (measurable_const.sub hr)
  cases t
  · exact measurable_const
  · exact hm
  · exact Real.continuous_sqrt.measurable.comp (measurable_const.sub (hm.pow_const 2))

theorem actual_minimumMask_mem_unit (t : MinimumMaskKind)
    {ε a b : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    minimumMask t ε a b ∈ Icc 0 1 := by
  have h := (literal_minimum_mask_square_identities hε hε₁ ha hb).2.2
  cases t
  · exact ⟨zero_le_one,le_rfl⟩
  · exact ⟨h.1,h.2.1⟩
  · exact ⟨h.2.2.1,h.2.2.2.1⟩

theorem actual_minimumMask_equal_root_limit (t : MinimumMaskKind)
    {ε a : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (ha : 0 ≤ a) (b : ℕ → ℝ)
    (hb₀ : Tendsto b atTop (𝓝 a)) :
    Tendsto (fun k => minimumMask t ε a (b k)) atTop (𝓝 (equalRootMask t ε)) := by
  have hR : Tendsto (fun k => minimumDefectRatio a (b k)) atTop (𝓝 0) := by
    by_cases he : a=0
    · subst a
      simpa only [minimumDefectRatio,div_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
    · have h := (((tendsto_const_nhds (x := a)).sub hb₀).max
        (tendsto_const_nhds (x := (0:ℝ)))).div_const a
      simpa only [minimumDefectRatio,sub_self,max_self,zero_div] using h
  have hM : Tendsto (fun k => minimumKeep ε a (b k)) atTop (𝓝 √(1-ε)) := by
    simpa only [minimumKeep,sub_zero,mul_one] using
      (tendsto_const_nhds (x := √(1-ε))).mul ((tendsto_const_nhds (x := (1:ℝ))).sub hR)
  cases t
  · exact tendsto_const_nhds
  · exact hM
  · have h := Real.continuous_sqrt.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := (1:ℝ))).sub (hM.pow 2))
    simpa only [Function.comp_apply,minimumMask,equalRootMask,minimumLost,
      Real.sq_sqrt (sub_nonneg.mpr hε₁),sub_sub_cancel] using h

theorem actual_minimumMask_weighted_difference (t : MinimumMaskKind)
    {ε a b A B : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    a*|minimumMask t ε A B-minimumMask t ε a b| ≤
      (|(A-B)-(a-b)|+minimumDefectRatio A B*|A-a|)/√ε := by
  have h := literal_weighted_minimum_mask_differences hε hε₁ ha hb hA hB
  let R := |(A-B)-(a-b)|+minimumDefectRatio A B*|A-a|
  have hR : 0 ≤ R := add_nonneg (abs_nonneg _) (mul_nonneg (literal_min_ratio_bounds hA hB).1 (abs_nonneg _))
  cases t
  · simp only [minimumMask,sub_self,abs_zero,mul_zero]
    exact div_nonneg hR (Real.sqrt_nonneg _)
  · apply h.1.trans
    have hS : √ε ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa only [one_pow] using hε₁⟩
    change R ≤ R/√ε
    apply (le_div_iff₀ (Real.sqrt_pos.mpr hε)).mpr
    exact mul_le_of_le_one_right hR hS
  · exact h.2

variable {d : ℕ}

theorem literal_mask_quotient_energy_bound_has_true_limit
    (t : MinimumMaskKind) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (i : Fin (d+1))
    (a b da db : PhysicalPoint d → ℝ)
    (ha : Measurable a) (hb : Measurable b) (hda : Measurable da) (hdb : Measurable db)
    (ha₀ : ∀ x, 0 ≤ a x) (hb₀ : ∀ x, 0 ≤ b x)
    (ha₂ : Integrable (fun x => a x^2) volume) (hb₂ : Integrable (fun x => b x^2) volume)
    (hda₂ : Integrable (fun x => da x^2) volume) (hdb₂ : Integrable (fun x => db x^2) volume)
    (hAW : IsWeakEuclidCoordDerivative i a da) (hBW : IsWeakEuclidCoordDerivative i b db) :
    ∃ E : ℕ → ℝ,
      Tendsto E atTop (𝓝 ((2/ε)*((∫ x, ((minimumDefectRatio (a x) (b x))*da x)^2)+
        ∫ x, (da x-db x)^2))) ∧
      ∀ k, (∫ x, (literalForwardQuotient (EuclideanSpace.single i (1:ℝ))
        (fun x => minimumMask t ε (a x) (b x)) k x*a x)^2) ≤ E k := by
  let v : PhysicalPoint d := EuclideanSpace.single i (1:ℝ)
  let r (x : PhysicalPoint d) := minimumDefectRatio (a x) (b x)
  let E₀ (k : ℕ) := literalForwardQuotient v (fun x => a x-b x) k
  let A (k : ℕ) (x : PhysicalPoint d) := r (x+positiveShiftStep k • v)*literalForwardQuotient v a k x
  let M (k : ℕ) := literalForwardQuotient v (fun x => minimumMask t ε (a x) (b x)) k
  let E (k : ℕ) := (2/ε)*((∫ x, (A k x)^2)+∫ x, (E₀ k x)^2)
  have hTr (w : PhysicalPoint d) : MeasurePreserving (fun x : PhysicalPoint d => x+w) volume volume :=
    measurePreserving_add_right _ _
  have hr : Measurable r := ((ha.sub hb).max measurable_const).div ha
  have hR (x : PhysicalPoint d) : |r x|≤1 := by
    have h := literal_min_ratio_bounds (ha₀ x) (hb₀ x)
    exact (abs_of_nonneg h.1).trans_le h.2
  have hAT : Tendsto (fun k => ∫ x, (A k x)^2) atTop (𝓝 (∫ x, (r x*da x)^2)) := by
    have hC := (actual_weak_body_coordinate_strong_quotients i a da ha hda ha₂ hda₂ hAW).2
    have h := literal_weighted_energy_convergence_of_strong_real_squares r hr hR
      (literalForwardQuotient (-v) a) (fun x => -da x)
      (literalForwardQuotient_measurable (-v) a ha) hda.neg
      (fun k => (literalForwardQuotient_memLp (-v) a ha ha₂ hTr k).integrable_sq)
      (by simpa only [neg_sq] using hda₂) (by simpa only [sub_neg_eq_add] using hC)
    have h' := h.congr (fun k => (literal_weighted_quotient_translation v r a k hTr).symm)
    simpa only [A,mul_neg,neg_sq] using h'
  let hAL := (memLp_two_iff_integrable_sq ha.aestronglyMeasurable).mpr ha₂
  let hBL := (memLp_two_iff_integrable_sq hb.aestronglyMeasurable).mpr hb₂
  let hDaL := (memLp_two_iff_integrable_sq hda.aestronglyMeasurable).mpr hda₂
  let hDbL := (memLp_two_iff_integrable_sq hdb.aestronglyMeasurable).mpr hdb₂
  have hErr : IsWeakEuclidCoordDerivative i (fun x => a x-b x) (fun x => da x-db x) := by
    simpa only [one_mul,neg_mul,sub_eq_add_neg] using
      literal_weak_test_affine_combination v a b da db hAL hBL hDaL hDbL 1 (-1) hAW hBW
  have hEL (k : ℕ) : MemLp (E₀ k) 2 volume :=
    literalForwardQuotient_memLp v _ (ha.sub hb) (hAL.sub hBL).integrable_sq hTr k
  have hET : Tendsto (fun k => ∫ x, (E₀ k x)^2) atTop (𝓝 (∫ x, (da x-db x)^2)) := by
    have hC := (actual_weak_body_coordinate_strong_quotients i (fun x => a x-b x)
      (fun x => da x-db x) (ha.sub hb) (hda.sub hdb) (hAL.sub hBL).integrable_sq
      (hDaL.sub hDbL).integrable_sq hErr).1
    have h := strong_real_L2_from_actual_square_difference E₀ (fun x => da x-db x) hEL
      (hDaL.sub hDbL) hC
    simpa only [actual_realL2_norm_sq] using (h.norm.pow 2)
  refine ⟨E,(hAT.add hET).const_mul (2/ε),fun k => ?_⟩
  let h := positiveShiftStep k
  have hh := positiveShiftStep_pos k
  have hA₂ : Integrable (fun x => (A k x)^2) volume := by
    have hMeas : Measurable (A k) := (hr.comp (measurable_id.add measurable_const)).mul
      (literalForwardQuotient_measurable v a ha k)
    apply (literalForwardQuotient_memLp v a ha ha₂ hTr k).integrable_sq.mono' (hMeas.pow_const 2).aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      change (r (x+h • v)*literalForwardQuotient v a k x)^2 ≤ _
      rw [mul_pow]
      have hSQ : r (x+h • v)^2 ≤ 1 := by
        simpa only [sq_abs,one_pow] using (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr (hR (x+h • v))
      exact (mul_le_mul_of_nonneg_right hSQ (sq_nonneg _)).trans_eq (one_mul _)
  have hM₂ : Integrable (fun x => (M k x*a x)^2) volume := by
    have hMeas := literalForwardQuotient_measurable v _ (actual_minimumMask_measurable t ε ha hb) k
    apply (ha₂.const_mul ((1/h)^2)).mono' ((hMeas.mul ha).pow_const 2).aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _),mul_pow]
      have hB : |M k x| ≤ 1/h := by
        change |(minimumMask t ε (a (x+h • v)) (b (x+h • v))-
          minimumMask t ε (a x) (b x))/h| ≤ 1/h
        rw [abs_div,abs_of_nonneg hh.le]
        apply div_le_div_of_nonneg_right _ hh.le
        apply abs_le.mpr
        have hV := actual_minimumMask_mem_unit t hε hε₁ (ha₀ (x+h • v)) (hb₀ (x+h • v))
        have hW := actual_minimumMask_mem_unit t hε hε₁ (ha₀ x) (hb₀ x)
        constructor <;> linarith only [hV.1,hV.2,hW.1,hW.2]
      have hs : (M k x)^2 ≤ (1/h)^2 := by
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hB
      exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)
  change (∫ x, (M k x*a x)^2) ≤ (2/ε)*((∫ x, (A k x)^2)+∫ x, (E₀ k x)^2)
  rw [← integral_add hA₂ (hEL k).integrable_sq,← integral_const_mul]
  apply integral_mono hM₂ ((hA₂.add (hEL k).integrable_sq).const_mul _)
  intro x
  let y := x+h • v
  have H := actual_minimumMask_weighted_difference t hε hε₁ (ha₀ x) (hb₀ x) (ha₀ y) (hb₀ y)
  have hW : |M k x*a x| ≤ (|A k x|+|E₀ k x|)/√ε := by
    rw [abs_mul, abs_of_nonneg (ha₀ x)]
    change |(minimumMask t ε (a y) (b y)-minimumMask t ε (a x) (b x))/h| *a x ≤ _
    rw [abs_div,abs_of_nonneg hh.le]
    have hId : (|A k x|+|E₀ k x|)/√ε =
        ((|(a y-b y)-(a x-b x)|+r y*|a y-a x|)/√ε)/h := by
      change (|r y*((a y-a x)/h)|+|((a y-b y)-(a x-b x))/h|)/√ε = _
      have hrY : 0 ≤ r y := (literal_min_ratio_bounds (ha₀ y) (hb₀ y)).1
      have hh₀ : 0 ≤ h := hh.le
      rw [abs_mul,abs_div,abs_div,abs_of_nonneg hrY,abs_of_nonneg hh₀]
      let p := |a y-a x|
      let e := |(a y-b y)-(a x-b x)|
      change (r y*(p/h)+e/h)/√ε = ((e+r y*p)/√ε)/h
      have hCombine : r y*(p/h)+e/h = (r y*p+e)/h := by
        rw [add_div (r y*p) e h,mul_div_assoc (r y) p h]
      calc
        _ = ((r y*p+e)/h)/√ε := congrArg (fun z : ℝ => z/√ε) hCombine
        _ = ((e+r y*p)/h)/√ε := by rw [add_comm (r y*p) e]
        _ = _ := div_right_comm (e+r y*p) h (√ε)
    rw [hId,div_mul_eq_mul_div₀]
    have hCross : |minimumMask t ε (a y) (b y)-minimumMask t ε (a x) (b x)| * a x ≤
         (|(a y-b y)-(a x-b x)|+r y*|a y-a x|)/√ε := by
      rw [mul_comm _ (a x)]
      exact H
    exact div_le_div_of_nonneg_right hCross hh.le
  have hY := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hW
  rw [sq_abs,div_pow,Real.sq_sqrt hε.le] at hY
  have hYY : (|A k x|+|E₀ k x|)^2 ≤ 2*((A k x)^2+(E₀ k x)^2) := by
    nlinarith only [sq_nonneg (|A k x|-|E₀ k x|),sq_abs (A k x),sq_abs (E₀ k x)]
  refine hY.trans ((div_le_div_of_nonneg_right hYY hε.le).trans_eq ?_)
  change (2*((A k x)^2+(E₀ k x)^2))/ε = (2/ε)*((A k x)^2+(E₀ k x)^2)
  exact (div_mul_eq_mul_div₀ 2 _ ε).symm

end FermionicRecovery
