import IwaniecActualProductKernel
import IwaniecActualPrimitiveShiftBound
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Genuine shrinking even probability measures from the normalized
smooth product kernels. Their support tends to the identity in the
actual Haar torus, and their L¹ derivative cost is scale invariant. -/
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 120000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace IwaniecMartin
local instance : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩
attribute [local instance] Real.fact_zero_lt_one
variable {n : ℕ}
local notation "d" => Fin (n+1)
local notation "μ" => actualTorusHaar d

def actualMollifierStep (k : ℕ) : ℝ := 1/((k:ℝ)+3)

theorem actualMollifierStep_pos (k : ℕ) : 0<actualMollifierStep k := by
  unfold actualMollifierStep
  positivity

theorem actualMollifierStep_lt_half (k : ℕ) : actualMollifierStep k<1/2 := by
  unfold actualMollifierStep
  apply (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr
  have hk : (0:ℝ)≤(k:ℝ) := by positivity
  linarith

theorem actualMollifierStep_to_zero : Tendsto actualMollifierStep atTop (𝓝 0) := by
  have h := tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)
  convert h using 1
  funext k
  simp [actualMollifierStep,Nat.cast_add]
  ring_nf

def actualMollifierKernel (k : ℕ) : ActualTorusC1Test d ℝ :=
  actualProductKernel (actualMollifierStep k) (actualMollifierStep_pos k) (actualMollifierStep_lt_half k)

def actualMollifierMeasure (k : ℕ) : Measure (ActualTorus d) :=
  actualKernelMeasure (actualMollifierKernel k).value

instance actualMollifierProbability (k : ℕ) : IsProbabilityMeasure (actualMollifierMeasure (n:=n) k) :=
  actual_kernel_probability _ (actual_product_kernel_nonnegative _ _ _) (actual_product_kernel_mass _ _ _)

theorem actual_torus_neg_preserving : MeasurePreserving (fun q : ActualTorus d=>-q) μ μ := by
  unfold actualTorusHaar
  exact measurePreserving_pi _ _ (fun j : d=>Measure.measurePreserving_neg (volume:Measure UnitAddCircle))

theorem actual_mollifier_even_measure (k : ℕ) :
    MeasurePreserving (fun q : ActualTorus d=>-q) (actualMollifierMeasure k) (actualMollifierMeasure k) := by
  refine ⟨measurable_neg,?_⟩
  ext s hs
  unfold actualMollifierMeasure actualKernelMeasure
  rw [Measure.map_apply measurable_neg hs,withDensity_apply _ (measurable_neg hs),withDensity_apply _ hs,
    ←lintegral_indicator (measurable_neg hs),←lintegral_indicator hs]
  let f (q : ActualTorus d) := s.indicator (fun x=>ENNReal.ofReal ((actualMollifierKernel k).value x)) q
  have hf : Measurable f := (ENNReal.measurable_ofReal.comp (actualMollifierKernel k).value.continuous.measurable).indicator hs
  have he : (fun q : ActualTorus d=>(- ·)⁻¹' s |>.indicator (fun x=>ENNReal.ofReal ((actualMollifierKernel k).value x)) q)=fun q=>f (-q) := by
    funext q
    unfold f
    by_cases hq : -q∈s
    · simp only [Set.indicator_of_mem (show q ∈ (fun q : ActualTorus d=>-q)⁻¹' s from hq),Set.indicator_of_mem hq]
      congr 1
      exact (actual_product_kernel_even _ _ _ q).symm
    · rw [Set.indicator_of_notMem (show q ∉ (fun q : ActualTorus d=>-q)⁻¹' s from hq),Set.indicator_of_notMem hq]
  rw [he]
  exact actual_torus_neg_preserving.lintegral_comp hf

theorem actual_mollifier_ae_representative (k : ℕ) :
    ∀ᵐ q ∂(actualMollifierMeasure (n:=n) k), ∃ x : d→ℝ,actualTorusFold x=q ∧
      ∀ j,|x j|≤actualMollifierStep k := by
  unfold actualMollifierMeasure actualKernelMeasure
  rw [ae_withDensity_iff (f:=fun q : ActualTorus d=>ENNReal.ofReal ((actualMollifierKernel k).value q)) (ENNReal.measurable_ofReal.comp (actualMollifierKernel k).value.continuous.measurable)]
  filter_upwards [] with q hq
  have hn : (actualMollifierKernel k).value q≠0 := by
    intro he
    exact hq (by rw [he,ENNReal.ofReal_zero])
  obtain ⟨x,hx,hr⟩ := actual_product_kernel_supported _ _ _ q hn
  exact ⟨x,hx,fun j=>(hr j).le⟩

theorem actual_mollifier_support_shrinks (s : Set (ActualTorus d)) (hs : s∈𝓝 0) :
    ∀ᶠ k in atTop,∀ᵐ q ∂(actualMollifierMeasure (n:=n) k),q∈s := by
  have hz : actualTorusFold (0:d→ℝ)=0 := by funext j; simp [actualTorusFold]
  have hp : actualTorusFold ⁻¹' s ∈ 𝓝 (0:d→ℝ) := by
    apply actualTorusFold_continuous.continuousAt
    rwa [hz]
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hp
  filter_upwards [actualMollifierStep_to_zero.eventually (gt_mem_nhds hδ)] with k hk
  filter_upwards [actual_mollifier_ae_representative (n:=n) k] with q hq
  obtain ⟨x,hx,hr⟩ := hq
  have hnorm : ‖x‖≤actualMollifierStep k :=
    (pi_norm_le_iff_of_nonneg (actualMollifierStep_pos k).le).mpr (fun j=>by simpa [Real.norm_eq_abs] using hr j)
  have hb : x∈Metric.ball (0:d→ℝ) δ := by simpa [Metric.mem_ball,dist_zero_right] using hnorm.trans_lt hk
  rw [←hx]
  exact hball hb

#print axioms IwaniecMartin.actualMollifierStep_to_zero
#print axioms IwaniecMartin.actualMollifierProbability
#print axioms IwaniecMartin.actual_mollifier_even_measure
#print axioms IwaniecMartin.actual_mollifier_ae_representative
#print axioms IwaniecMartin.actual_mollifier_support_shrinks
end IwaniecMartin
