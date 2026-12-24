import IwaniecActualKernelSequence

/-! The gauge projection commutes with actual Haar translations
because the closed weak exterior kernel and its orthogonal complement
are both invariant. Thus the original smooth primitive's translation
cost is inherited by its projected primitive without assuming smoothness
of the projection. -/
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace IwaniecMartin
local instance : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩
attribute [local instance] Real.fact_zero_lt_one
variable {n : ℕ}
local notation "d" => Fin (n+1)
local notation "μ" => actualTorusHaar d
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

theorem actualGauge_kernel_annihilation (A : d→U→L[ℝ]U)
    (v : H2 μ U) (hv : v∈weakExteriorKernel μ (actualWeakTestAdjoint A)) :
    weakGaugePi μ (actualWeakTestAdjoint A) v=0 := by
  let P := weakGaugePi μ (actualWeakTestAdjoint A)
  have hP := weakGaugePi_mem μ (actualWeakTestAdjoint A) v
  rw [Submodule.mem_orthogonal] at hP
  have h0 : ⟪v,P v⟫=0 := hP v hv
  have hi := weakGaugePi_selfadjoint μ (actualWeakTestAdjoint A) v (P v)
  rw [weakGaugePi_idem] at hi
  exact inner_self_eq_zero.mp (hi.trans h0)

theorem actualGauge_commutes_translation (A : d→U→L[ℝ]U)
    (y : ActualTorus d) (v : H2 μ U) :
    weakGaugePi μ (actualWeakTestAdjoint A) (actualTorusShift y v)=
      actualTorusShift y (weakGaugePi μ (actualWeakTestAdjoint A) v) := by
  let P := weakGaugePi μ (actualWeakTestAdjoint A)
  have hv := actualPeriodicKernel_shift A y (v-P v) (weakGaugePi_remainder μ (actualWeakTestAdjoint A) v)
  have hz := actualGauge_kernel_annihilation A _ hv
  rw [map_sub,map_sub] at hz
  exact (sub_eq_zero.mp hz).trans (actualPeriodicGauge_shift A y (P v) (weakGaugePi_idem μ (actualWeakTestAdjoint A) v))

theorem actualGauge_translation_cost_le (A : d→U→L[ℝ]U) (y : ActualTorus d) (v : H2 μ U) :
    ‖actualTorusShift y (weakGaugePi μ (actualWeakTestAdjoint A) v)-weakGaugePi μ (actualWeakTestAdjoint A) v‖≤
      ‖actualTorusShift y v-v‖ := by
  rw [←actualGauge_commutes_translation,←map_sub]
  exact Submodule.norm_starProjection_apply_le _ _

theorem actual_projected_primitive_kernel_shift (A : d→U→L[ℝ]U) (φ : ActualTorusC1Test d U) :
    let η := weakGaugePi μ (actualWeakTestAdjoint A) (actualWeakTestValue φ)
    let L := ∑ j,‖φ.jet j‖
    (∀ j t,‖actualTorusShift (actualCoordinateShift j t) η-η‖≤L*|t|) ∧
    ∀ k,∀ᵐ q ∂(actualMollifierMeasure (n:=n) k),‖η-actualTorusShift q η‖≤L*actualMollifierStep k := by
  dsimp only
  constructor
  · intro j t
    apply (actualGauge_translation_cost_le A _ _).trans
    apply (actual_periodic_test_coordinate_L2_bound φ j t).trans
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _=>norm_nonneg (φ.jet i)) (Finset.mem_univ j)) (abs_nonneg _)
  · intro k
    filter_upwards [actual_mollifier_ae_representative (n:=n) k] with q hq
    obtain ⟨x,hx,hbound⟩ := hq
    rw [norm_sub_rev,←hx]
    exact (actualGauge_translation_cost_le A _ _).trans (actual_periodic_test_supported_shift_bound φ x _ hbound)

#print axioms IwaniecMartin.actualGauge_kernel_annihilation
#print axioms IwaniecMartin.actualGauge_commutes_translation
#print axioms IwaniecMartin.actualGauge_translation_cost_le
#print axioms IwaniecMartin.actual_projected_primitive_kernel_shift
end IwaniecMartin
