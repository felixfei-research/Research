import NeutralFrohlichIntegratedSpinHardy
import Mathlib.Topology.MetricSpace.Basic

/-!
The actual nearest-distance and cut-off radius in §§3–5, and the final
absorption into the Hardy form. The normalized configuration measure
represents the physical state, but the shifted Fock-form estimate (4.4)
is an explicit input rather than an asserted Lean construction of H.
-/

noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

namespace NeutralFrohlichSplit

section Geometry

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]

def reciprocalSquareWeights (x : ι → X) : ι → ι → ℝ≥0 :=
  fun i j => ⟨(dist (x i) (x j))⁻¹ ^ (2 : ℕ), sq_nonneg _⟩

private theorem distinctLabels_nonempty [Nontrivial ι] (i : ι) :
    (Finset.univ.erase i : Finset ι).Nonempty := by
  obtain ⟨j, hj⟩ := exists_ne i
  exact ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩⟩

/-- Actual nearest distinct label distance in the configuration. -/
def nearestSeparation [Nontrivial ι] (x : ι → X) (i : ι) : ℝ :=
  (Finset.univ.erase i).inf' (distinctLabels_nonempty i) (fun j => dist (x i) (x j))

theorem nearestSeparation_pos [Nontrivial ι] (x : ι → X)
    (hx : Function.Injective x) (i : ι) : 0 < nearestSeparation x i := by
  obtain ⟨j, hj, hJ⟩ := Finset.exists_mem_eq_inf' (distinctLabels_nonempty i)
    (fun j => dist (x i) (x j))
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  change 0 < (Finset.univ.erase i).inf' (distinctLabels_nonempty i) (fun j => dist (x i) (x j))
  rw [hJ]
  exact dist_pos.mpr (fun he => hji (hx he).symm)

theorem real_fullPenalty_eq_actual_nearest [Nontrivial ι] (x : ι → X)
    (hx : Function.Injective x) (i : ι) :
    (fullPenalty (reciprocalSquareWeights x) i : ℝ) = (nearestSeparation x i)⁻¹ ^ (2 : ℕ) := by
  obtain ⟨j, hj, hJ⟩ := Finset.exists_mem_eq_inf' (distinctLabels_nonempty i)
    (fun j => dist (x i) (x j))
  have hNear : nearestSeparation x i = dist (x i) (x j) := hJ
  apply le_antisymm
  · have hLe : fullPenalty (reciprocalSquareWeights x) i ≤
        (⟨(nearestSeparation x i)⁻¹ ^ (2 : ℕ), sq_nonneg _⟩ : ℝ≥0) := by
      change (Finset.univ.erase i).sup (reciprocalSquareWeights x i) ≤ _
      apply Finset.sup_le
      intro k hk
      change (dist (x i) (x k))⁻¹ ^ (2 : ℕ) ≤ (nearestSeparation x i)⁻¹ ^ (2 : ℕ)
      have hMin : nearestSeparation x i ≤ dist (x i) (x k) := Finset.inf'_le _ hk
      have hInv : (dist (x i) (x k))⁻¹ ≤ (nearestSeparation x i)⁻¹ := by
        simpa only [one_div] using one_div_le_one_div_of_le (nearestSeparation_pos x hx i) hMin
      exact pow_le_pow_left₀ (inv_nonneg.mpr dist_nonneg) hInv 2
    exact NNReal.coe_le_coe.mpr hLe
  · have ht : reciprocalSquareWeights x i j ≤ fullPenalty (reciprocalSquareWeights x) i :=
      Finset.le_sup hj
    have hReal : (reciprocalSquareWeights x i j : ℝ) ≤
        (fullPenalty (reciprocalSquareWeights x) i : ℝ) := NNReal.coe_le_coe.mpr ht
    rw [hNear]
    exact hReal

/-- This is the same integrated cost used by the nearest-neighbor Hardy
estimate, in the actual geometry, with collisions excluded almost everywhere. -/
theorem integrated_totalPenalty_eq_reciprocal_nearest
    {Ω : Type*} [MeasurableSpace Ω] [Nontrivial ι] (μ : Measure Ω) (x : Ω → ι → X)
    (hCollisionFree : ∀ᵐ Y ∂μ, Function.Injective (x Y)) :
    (∫ Y, totalPenalty (reciprocalSquareWeights (x Y)) ∂μ) =
      ∫ Y, ∑ i, (nearestSeparation (x Y) i)⁻¹ ^ (2 : ℕ) ∂μ := by
  apply integral_congr_ae
  filter_upwards [hCollisionFree] with Y hY
  unfold totalPenalty
  apply Finset.sum_congr rfl
  intro i _
  exact real_fullPenalty_eq_actual_nearest (x Y) hY i

end Geometry

section Absorption

def globalRadius (c0 α : ℝ) : ℝ := min 1 (c0 / α)
def localRadius (c0 α d : ℝ) : ℝ := min (globalRadius c0 α) (d / 4)

theorem globalRadius_pos {c0 α : ℝ} (hc0 : 0 < c0) (hα : 0 < α) :
    0 < globalRadius c0 α := lt_min zero_lt_one (div_pos hc0 hα)

theorem globalRadius_le_one (c0 α : ℝ) : globalRadius c0 α ≤ 1 := min_le_left _ _

theorem globalRadius_inv_le {c0 α : ℝ} (hc0 : 0 < c0) (hα : 0 < α) :
    (globalRadius c0 α)⁻¹ ≤ 1 + α / c0 := by
  unfold globalRadius
  by_cases h : 1 ≤ c0 / α
  · rw [min_eq_left h, inv_one]
    exact le_add_of_nonneg_right (div_nonneg hα.le hc0.le)
  · rw [min_eq_right (le_of_lt (lt_of_not_ge h))]
    have hInv : (c0 / α)⁻¹ = α / c0 := by
      field_simp [hc0.ne', hα.ne'] <;> ring
    rw [hInv]
    exact le_add_of_nonneg_left zero_le_one

/-- Exact R_i choice of the manuscript, with the same 4/d_i coefficient. -/
theorem localRadius_inv_le {c0 α d : ℝ} (hc0 : 0 < c0) (hα : 0 < α) (hd : 0 < d) :
    (localRadius c0 α d)⁻¹ ≤ (globalRadius c0 α)⁻¹ + 4 * d⁻¹ := by
  unfold localRadius
  by_cases h : globalRadius c0 α ≤ d / 4
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (inv_nonneg.2 hd.le))
  · rw [min_eq_right (le_of_lt (lt_of_not_ge h))]
    have hInv : (d / 4)⁻¹ = 4 * d⁻¹ := by
      field_simp [hd.ne'] <;> ring
    rw [hInv]
    exact le_add_of_nonneg_left (inv_nonneg.2 (globalRadius_pos hc0 hα).le)

/-- Young's inequality in the exact physical reciprocal distance variable
with the coefficient used to absorb a quarter of the kinetic form. -/
theorem reciprocal_young_for_hardy (C α z : ℝ) {k : ℝ} (hk : 0 < k) :
    4 * C * α * z ≤ (k / 4) * z ^ 2 + (16 * C ^ 2 / k) * α ^ 2 := by
  have hsq := sq_nonneg (k * z - 8 * C * α)
  apply (mul_le_mul_iff_of_pos_left (show 0 < 4 * k by positivity)).1
  have h :
      (4 * k) * ((k / 4) * z ^ 2 + (16 * C ^ 2 / k) * α ^ 2) -
        (4 * k) * (4 * C * α * z) = (k * z - 8 * C * α) ^ 2 := by
    field_simp [hk.ne'] <;> ring
  exact sub_nonneg.mp (h.symm ▸ hsq)

def uniformStabilityConstant (C c0 k : ℝ) : ℝ := 2 * C + C / c0 + 16 * C ^ 2 / k

/-- Original neutral-coupling last step: the §4.4 shifted form bound plus the
actual all-spin Hardy estimate yield the linear-in-N lower bound. The
coefficient depends only on the fixed form constants and Hardy constant. -/
theorem neutral_shifted_form_stability_of_nearest_hardy
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω) [IsFiniteMeasure μ]
    (d : Ω → ι → ℝ) (α C c0 k H T G : ℝ)
    (hμ : μ.real univ = 1) (hα : 0 < α) (hC : 0 ≤ C) (hc0 : 0 < c0) (hk : 0 < k)
    (hG : 0 ≤ G) (hd : ∀ᵐ Y ∂μ, ∀ i, 0 < d Y i)
    (hIR : Integrable (fun Y => ∑ i, (localRadius c0 α (d Y i))⁻¹) μ)
    (hID : Integrable (fun Y => ∑ i, (d Y i)⁻¹ ^ (2 : ℕ)) μ)
    (hHardy : k * (∫ Y, ∑ i, (d Y i)⁻¹ ^ (2 : ℕ) ∂μ) ≤ T)
    (hShifted :
      (3 / 4 : ℝ) * T + (1 / 2 : ℝ) * G -
        C * α * (∫ Y, ∑ i, (localRadius c0 α (d Y i))⁻¹ ∂μ) -
        C * α * globalRadius c0 α * (Fintype.card ι : ℝ) ≤ H) :
    (1 / 2 : ℝ) * T -
      uniformStabilityConstant C c0 k * (α + α ^ 2) * (Fintype.card ι : ℝ) ≤ H := by
  let N : ℝ := Fintype.card ι
  let R : ℝ := globalRadius c0 α
  let J : ℝ := ∫ Y, ∑ i, (d Y i)⁻¹ ^ (2 : ℕ) ∂μ
  let Q : ℝ := ∫ Y, ∑ i, (localRadius c0 α (d Y i))⁻¹ ∂μ
  let A : ℝ := 16 * C ^ 2 / k
  let Z : ℝ := (C * α * R⁻¹ + A * α ^ 2) * N
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hCA : 0 ≤ C * α := mul_nonneg hC hα.le
  have hPt : ∀ᵐ Y ∂μ,
      C * α * (∑ i, (localRadius c0 α (d Y i))⁻¹) ≤
        Z + (k / 4) * (∑ i, (d Y i)⁻¹ ^ (2 : ℕ)) := by
    filter_upwards [hd] with Y hdY
    have hi (i : ι) :
        C * α * (localRadius c0 α (d Y i))⁻¹ ≤
          (C * α * R⁻¹ + A * α ^ 2) + (k / 4) * (d Y i)⁻¹ ^ (2 : ℕ) := by
      calc
        _ ≤ C * α * (R⁻¹ + 4 * (d Y i)⁻¹) :=
          mul_le_mul_of_nonneg_left (localRadius_inv_le hc0 hα (hdY i)) hCA
        _ = C * α * R⁻¹ + 4 * C * α * (d Y i)⁻¹ := by ring
        _ ≤ C * α * R⁻¹ + ((k / 4) * (d Y i)⁻¹ ^ (2 : ℕ) + A * α ^ 2) :=
          add_le_add_left (reciprocal_young_for_hardy C α ((d Y i)⁻¹) hk) _
        _ = _ := by ring
    calc
      _ = ∑ i, C * α * (localRadius c0 α (d Y i))⁻¹ := Finset.mul_sum _ _ _
      _ ≤ ∑ i : ι, ((C * α * R⁻¹ + A * α ^ 2) + (k / 4) * (d Y i)⁻¹ ^ (2 : ℕ)) :=
        Finset.sum_le_sum (fun i _ => hi i)
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        dsimp only [Z, N]
        ring
  have hConst : Integrable (fun _ : Ω => Z) μ := integrable_const _
  have hRight := hID.const_mul (k / 4)
  have hIRaw := integral_mono_ae (hIR.const_mul (C * α)) (hConst.add hRight) hPt
  rw [integral_const_mul] at hIRaw
  change C * α * Q ≤ (∫ Y, Z + (k / 4) * (∑ i, (d Y i)⁻¹ ^ (2 : ℕ)) ∂μ) at hIRaw
  rw [integral_add hConst hRight, integral_const, hμ, one_smul, integral_const_mul] at hIRaw
  have hAbs : (k / 4) * J ≤ T / 4 := by
    change k * J ≤ T at hHardy
    calc
      _ = (k * J) / 4 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hHardy (by norm_num)
  have hRcost : C * α * Q ≤ Z + T / 4 := hIRaw.trans (add_le_add_left hAbs Z)
  have hStart : (3 / 4 : ℝ) * T + (1 / 2 : ℝ) * G - C * α * Q - C * α * R * N ≤ H :=
    hShifted
  have hAfter : (1 / 2 : ℝ) * T - (Z + C * α * R * N) ≤ H := by linarith
  have hR1 : R ≤ 1 := globalRadius_le_one c0 α
  have hR2 : R⁻¹ ≤ 1 + α / c0 := globalRadius_inv_le hc0 hα
  have hPoly : C * α * R⁻¹ + A * α ^ 2 + C * α * R ≤
      uniformStabilityConstant C c0 k * (α + α ^ 2) := by
    have hCA1 : C * α * R ≤ C * α * 1 := mul_le_mul_of_nonneg_left hR1 hCA
    have hCA2 : C * α * R⁻¹ ≤ C * α * (1 + α / c0) := mul_le_mul_of_nonneg_left hR2 hCA
    have hB : 0 ≤ C / c0 + A := add_nonneg (div_nonneg hC hc0.le)
      (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hk.le)
    calc
      _ ≤ C * α * (1 + α / c0) + A * α ^ 2 + C * α * 1 := by linarith
      _ = (2 * C) * α + (C / c0 + A) * α ^ 2 := by ring
      _ ≤ (2 * C + (C / c0 + A)) * α + (2 * C + (C / c0 + A)) * α ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) hα.le)
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (mul_nonneg zero_le_two hC))
            (sq_nonneg _))
      _ = _ := by dsimp only [A, uniformStabilityConstant]; ring
  have hErr : Z + C * α * R * N ≤ uniformStabilityConstant C c0 k * (α + α ^ 2) * N := by
    calc
      _ = (C * α * R⁻¹ + A * α ^ 2 + C * α * R) * N := by dsimp only [Z]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hPoly hN
  exact (sub_le_sub_left hErr _).trans hAfter

end Absorption
end NeutralFrohlichSplit

#print axioms NeutralFrohlichSplit.real_fullPenalty_eq_actual_nearest
#print axioms NeutralFrohlichSplit.localRadius_inv_le
#print axioms NeutralFrohlichSplit.neutral_shifted_form_stability_of_nearest_hardy
