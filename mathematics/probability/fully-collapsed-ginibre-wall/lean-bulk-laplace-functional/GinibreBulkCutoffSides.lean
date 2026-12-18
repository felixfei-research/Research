import GinibreBulkCutoffPowers

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace GinibreWall
noncomputable section

def bulkN (n : ℕ) : ℝ := (n:ℝ)+1
lemma bulkN_pos (n : ℕ) : 0 < bulkN n := by unfold bulkN; positivity
def bulkRN (n : ℕ) (y₀ : ℝ) := bulkResolventFinite (bulkN n) (bulkN_pos n) y₀
def bulkPN (n : ℕ) (y₀ c : ℝ) := bulkDefFiniteCutoff (bulkN n) (bulkN_pos n) y₀ c
def bulkBN (n : ℕ) (y₀ : ℝ) := (bulkPhysicalBasis (bulkN n) (bulkN_pos n) y₀).repr

def bulkOne : BulkL2 →L[ℂ] BulkL2 := ContinuousLinearMap.id ℂ BulkL2

lemma bulkRN_comp_coeff (n : ℕ) (y₀ : ℝ) (f : BulkL2) (j : ℕ) :
    bulkBN n y₀ ((bulkOne-bulkRN n y₀) f) j =
      ((1-bulkFinR (bulkN n) j : ℝ) : ℂ) * bulkBN n y₀ f j := by
  simp only [ContinuousLinearMap.sub_apply, bulkOne, ContinuousLinearMap.id_apply,
    map_sub, lp.coeFn_sub, Pi.sub_apply, Complex.ofReal_sub, Complex.ofReal_one]
  change _ - (bulkPhysicalBasis (bulkN n) (bulkN_pos n) y₀).repr (bulkRN n y₀ f) j = _
  rw [bulkRN, bulkResolventFinite_coeff]
  change _ - (bulkFinR (bulkN n) j : ℂ) * bulkBN n y₀ f j = _
  ring

lemma bulkRLimit_comp_ae (y₀ : ℝ) (f : BulkL2) :
    bulkFourierL2Unitary ((bulkOne-bulkResolventLimit y₀) f) =ᵐ[volume]
    fun p => ((1-bulkLimR y₀ p : ℝ) : ℂ) * bulkFourierL2Unitary f p := by
  simp only [ContinuousLinearMap.sub_apply, bulkOne, ContinuousLinearMap.id_apply,
    map_sub]
  filter_upwards [Lp.coeFn_sub (bulkFourierL2Unitary f) (bulkFourierL2Unitary (bulkResolventLimit y₀ f)),
    bulkResolventLimit_ae y₀ f] with p hp hq
  rw [hp,Pi.sub_apply,hq,Complex.ofReal_sub,Complex.ofReal_one]
  ring

lemma bulkRN_comp_contraction (y₀ : ℝ) : ∀ n f, ‖(bulkOne-bulkRN n y₀) f‖ ≤ ‖f‖ := by
  intro n f
  rw [← (bulkBN n y₀).norm_map ((bulkOne-bulkRN n y₀) f), ← (bulkBN n y₀).norm_map f]
  apply bulkCutoff_seq_norm_mono
  intro j
  have hh := bulkFinR_mem (bulkN n) (bulkN_pos n) j
  rw [bulkRN_comp_coeff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hh.2)]
  simpa using mul_le_mul_of_nonneg_right (show 1 - bulkFinR (bulkN n) j ≤ 1 by linarith [hh.1])
    (norm_nonneg (bulkBN n y₀ f j))

lemma bulkRN_comp_strong (y₀ : ℝ) (f : BulkL2) :
    Tendsto (fun n => (bulkOne-bulkRN n y₀) f) atTop (𝓝 ((bulkOne-bulkResolventLimit y₀) f)) := by
  simpa only [ContinuousLinearMap.sub_apply] using
    (tendsto_const_nhds (x := bulkOne f)).sub (bulk_actual_strong_resolvent_limit y₀ f)

theorem bulkCutoff_low_support (y₀ c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ) (hδc : δ ≤ c)
    (f : BulkL2) (hf : ∀ᵐ p ∂(volume : Measure ℝ), bulkFourierL2Unitary f p ≠ 0 → bulkLimR y₀ p ≤ c-δ) :
    Tendsto (fun n => bulkPN n y₀ c f) atTop (𝓝 0) := by
  classical
  apply bulkCutoff_strong_vanish_of_power (fun n => bulkRN n y₀) (bulkResolventLimit y₀)
    (fun n => bulkPN n y₀ c) f c (c-δ) hc (sub_nonneg.mpr hδc) (by linarith)
  · exact fun n => bulkResolventFinite_contracts _ _ _
  · exact bulk_actual_strong_resolvent_limit y₀
  · intro n m
    refine bulkCutoff_power_dominates (bulkBN n y₀) (bulkRN n y₀) (bulkPN n y₀ c)
      (bulkFinR (bulkN n)) (fun j => c < bulkFinR (bulkN n) j) c
      (fun j h => ⟨hc.le,h.le⟩) ?_ ?_ hc.le m f
    · exact bulkResolventFinite_coeff _ _ _
    · intro g j
      change (bulkPhysicalBasis (bulkN n) (bulkN_pos n) y₀).repr
        (bulkDefFiniteCutoff (bulkN n) (bulkN_pos n) y₀ c g) j = _
      rw [bulkDefFiniteCutoff_coeff]
      simp only [bulkThresholdFn]
      split <;> simp_all [bulkBN]
  · intro m
    apply bulkCutoff_power_supported_bound (bulkResolventLimit y₀) (bulkLimR y₀)
      (bulkResolventLimit_ae y₀) m f _ (sub_nonneg.mpr hδc)
    filter_upwards [hf] with p hp hp'
    rw [abs_of_nonneg (bulkLimR_mem y₀ p).1]
    exact hp hp'

theorem bulkCutoff_high_support (y₀ c δ : ℝ) (hc : c < 1) (hδ : 0 < δ) (hδc : δ ≤ 1-c)
    (f : BulkL2) (hf : ∀ᵐ p ∂(volume : Measure ℝ), bulkFourierL2Unitary f p ≠ 0 → c+δ ≤ bulkLimR y₀ p) :
    Tendsto (fun n => (bulkOne-bulkPN n y₀ c) f) atTop (𝓝 0) := by
  classical
  apply bulkCutoff_strong_vanish_of_power (fun n => bulkOne-bulkRN n y₀) (bulkOne-bulkResolventLimit y₀)
    (fun n => bulkOne-bulkPN n y₀ c) f (1-c) (1-c-δ) (by linarith) (sub_nonneg.mpr hδc) (by linarith)
  · exact bulkRN_comp_contraction y₀
  · exact bulkRN_comp_strong y₀
  · intro n m
    refine bulkCutoff_power_dominates (bulkBN n y₀) (bulkOne-bulkRN n y₀) (bulkOne-bulkPN n y₀ c)
      (fun j => 1-bulkFinR (bulkN n) j) (fun j => bulkFinR (bulkN n) j ≤ c) (1-c)
      (fun j h => ⟨by linarith, by linarith⟩) (bulkRN_comp_coeff n y₀) ?_ (by linarith) m f
    intro g j
    simp only [ContinuousLinearMap.sub_apply, bulkOne, ContinuousLinearMap.id_apply,
      map_sub, lp.coeFn_sub, Pi.sub_apply]
    change bulkBN n y₀ g j - (bulkPhysicalBasis (bulkN n) (bulkN_pos n) y₀).repr
      (bulkDefFiniteCutoff (bulkN n) (bulkN_pos n) y₀ c g) j = _
    rw [bulkDefFiniteCutoff_coeff]
    change bulkBN n y₀ g j - bulkThresholdFn c (bulkFinR (bulkN n) j) * bulkBN n y₀ g j = _
    by_cases hj : bulkFinR (bulkN n) j ≤ c
    · simp [hj,bulkThresholdFn,not_lt.mpr hj]
    · simp [hj,bulkThresholdFn,lt_of_not_ge hj]
  · intro m
    apply bulkCutoff_power_supported_bound (bulkOne-bulkResolventLimit y₀) (fun p => 1-bulkLimR y₀ p)
      (bulkRLimit_comp_ae y₀) m f _ (sub_nonneg.mpr hδc)
    filter_upwards [hf] with p hp hp'
    rw [abs_of_nonneg (sub_nonneg.mpr (bulkLimR_mem y₀ p).2)]
    linarith [hp hp']

#print axioms bulkCutoff_low_support
#print axioms bulkCutoff_high_support

end
end GinibreWall
