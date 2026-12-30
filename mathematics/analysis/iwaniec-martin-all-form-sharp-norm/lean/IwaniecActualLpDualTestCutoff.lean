import IwaniecActualLpNormingVector
set_option maxHeartbeats 2500000
noncomputable section
open MeasureTheory Filter Set Metric Complex Real
open scoped ENNReal
namespace IwaniecMartin
variable {V E:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
local instance : InnerProductSpace ℝ E:=InnerProductSpace.rclikeToReal ℂ E

def actualLpDualCutoffSet (u:V→E) (j:ℕ) : Set V :=
  closedBall (0:V) (j:ℝ) ∩ {x|‖u x‖≤(j:ℝ)}

def actualLpDualTest (p:ℝ) (u:V→E) (j:ℕ) : V→E :=
  (actualLpDualCutoffSet u j).indicator (fun x=>actualLpNormingVector p (u x))

def actualLpDualPower (p:ℝ) (u:V→E) (j:ℕ) : V→ℝ :=
  (actualLpDualCutoffSet u j).indicator (fun x=>‖u x‖^p)

theorem actual_Lp_dual_cutoff_measurable (u:V→E) (hu:Measurable u) (j:ℕ) :
    MeasurableSet (actualLpDualCutoffSet u j) :=
  isClosed_closedBall.measurableSet.inter (measurableSet_le (measurable_norm.comp hu) measurable_const)

theorem actual_Lp_dual_cutoff_measure_finite (u:V→E) (j:ℕ) :
    volume (actualLpDualCutoffSet u j)<⊤ :=
  (measure_mono inter_subset_left).trans_lt (isCompact_closedBall _ _).measure_lt_top

theorem actual_Lp_dual_test_memLp (u:V→E) (hu:Measurable u) (p:ℝ) (hp:1<p)
    (j:ℕ) (q:ℝ≥0∞) : MemLp (actualLpDualTest p u j) q volume := by
  let K:=actualLpDualCutoffSet u j
  have hK:MeasurableSet K:=actual_Lp_dual_cutoff_measurable u hu j
  rw [actualLpDualTest,memLp_indicator_iff_restrict hK]
  letI : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact actual_Lp_dual_cutoff_measure_finite u j⟩
  apply MemLp.of_bound ((actual_Lp_norming_vector_measurable p).comp hu).aestronglyMeasurable ((j:ℝ)^(p-1))
  filter_upwards [ae_restrict_mem hK] with x hx
  change ‖actualLpNormingVector p (u x)‖≤_
  rw [actual_Lp_norming_vector_norm p hp]
  exact Real.rpow_le_rpow (norm_nonneg _) hx.2 (by linarith)

theorem actual_Lp_dual_power_integrable (u:V→E) (hu:Measurable u) (p:ℝ) (hp:0≤p)
    (j:ℕ) : Integrable (actualLpDualPower p u j) := by
  let K:=actualLpDualCutoffSet u j
  have hK:MeasurableSet K:=actual_Lp_dual_cutoff_measurable u hu j
  apply memLp_one_iff_integrable.mp
  rw [actualLpDualPower,memLp_indicator_iff_restrict hK]
  letI : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact actual_Lp_dual_cutoff_measure_finite u j⟩
  apply MemLp.of_bound ((measurable_norm.comp hu).pow_const p).aestronglyMeasurable ((j:ℝ)^p)
  filter_upwards [ae_restrict_mem hK] with x hx
  change ‖‖u x‖^p‖≤_
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact Real.rpow_le_rpow (norm_nonneg _) hx.2 hp

theorem actual_Lp_dual_test_inner (p:ℝ) (hp:1<p) (u:V→E) (j:ℕ) (x:V) :
    inner ℂ (u x) (actualLpDualTest p u j x) = (actualLpDualPower p u j x:ℝ) := by
  by_cases hx:x∈actualLpDualCutoffSet u j
  · simpa [actualLpDualTest,actualLpDualPower,hx] using actual_Lp_norming_vector_inner p hp (u x)
  · simp [actualLpDualTest,actualLpDualPower,hx]

theorem actual_Lp_dual_power_nonnegative (p:ℝ) (u:V→E) (j:ℕ) (x:V) :
    0≤actualLpDualPower p u j x := by
  by_cases hx:x∈actualLpDualCutoffSet u j <;> simp [actualLpDualPower,hx,Real.rpow_nonneg (norm_nonneg _) _]

theorem actual_Lp_dual_test_conjugate_power (p q:ℝ) (hpq:p.HolderConjugate q) (u:V→E) (j:ℕ) (x:V) :
    ‖actualLpDualTest p u j x‖^q=actualLpDualPower p u j x := by
  by_cases hx:x∈actualLpDualCutoffSet u j
  · simpa [actualLpDualTest,actualLpDualPower,hx] using actual_Lp_norming_vector_conjugate_power p q hpq (u x)
  · have hq:0<q := lt_trans zero_lt_one (Real.holderConjugate_iff.mp hpq.symm).1
    simp [actualLpDualTest,actualLpDualPower,hx,Real.zero_rpow hq.ne']

#print axioms IwaniecMartin.actual_Lp_dual_cutoff_measurable
#print axioms IwaniecMartin.actual_Lp_dual_cutoff_measure_finite
#print axioms IwaniecMartin.actual_Lp_dual_test_memLp
#print axioms IwaniecMartin.actual_Lp_dual_power_integrable
#print axioms IwaniecMartin.actual_Lp_dual_test_inner
#print axioms IwaniecMartin.actual_Lp_dual_power_nonnegative
#print axioms IwaniecMartin.actual_Lp_dual_test_conjugate_power
end IwaniecMartin
