import FrohlichActualClusterRepulsionWeight
/-! The literal electronic ordered Coulomb expectation on a physical
compact sector is integrable in the full joint electron-phonon measure,
including the singleton case. -/
noncomputable section
set_option maxHeartbeats 1400000
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {I:Type*}[Fintype I][DecidableEq I]{q n:ℕ}
local instance : InnerProductSpace ℝ (ComplexSpinTensor I q):=InnerProductSpace.rclikeToReal ℂ _
local instance (n:ℕ):Measure.IsAddHaarMeasure (physicalSectorMeasure I n):=physical_sector_measure_haar n

theorem repulsion_weight_nonneg (X:I→PhysSpace):0≤repulsionWeight X:=by
  unfold repulsionWeight
  exact Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>inv_nonneg.mpr dist_nonneg))

theorem repulsion_weight_measurable:Measurable (repulsionWeight (ι:=I)):=by
  unfold repulsionWeight
  apply Finset.measurable_sum
  intro i _
  apply Finset.measurable_sum
  intro j _
  exact ((continuous_apply i).dist (continuous_apply j)).measurable.inv

def actualSectorRepulsion (F:PhysicalSectorTest I q n):ℝ:=
  ∫p,repulsionWeight p.1*‖F.value p‖^2 ∂physicalSectorMeasure I n

theorem actual_sector_repulsion_integrable (F:PhysicalSectorTest I q n):
    Integrable (fun p=>repulsionWeight p.1*‖F.value p‖^2) (physicalSectorMeasure I n):=by
  by_cases h:Subsingleton I
  · haveI:=h
    have H:∀X:I→PhysSpace,repulsionWeight X=0:=by
      intro X
      rw [repulsion_weight_full_sum]
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro j _
      rw [Subsingleton.elim i j,dist_self,inv_zero]
    simp [H]
  · haveI:Nontrivial I:=not_subsingleton_iff_nontrivial.mp h
    have hR:=sector_repulsion_integrable F.value F.smooth F.compact
    have hM:=((physical_sector_test_memLp F).1.integrable_norm_pow (by norm_num))
    let μ:=particleVolume I
    let ν0:=ν n
    let f:PhysicalJointSpace I n→ℝ:=fun p=>repulsionWeight p.1*‖F.value p‖^2
    have hM':Integrable (fun p:PhysicalJointSpace I n=>‖F.value p‖^2) (μ.prod ν0):=hM
    have hF:Measurable f:=(repulsion_weight_measurable.comp measurable_fst).mul (F.smooth.continuous.norm.pow 2).measurable
    change Integrable f (μ.prod ν0)
    have hInt:∀ᵐ X∂μ,Integrable (fun t=>f (X,t)) ν0:=by
      filter_upwards [hM'.prod_right_ae] with X hX
      change Integrable (fun t=>repulsionWeight X*‖F.value (X,t)‖^2) ν0
      exact hX.const_mul _
    apply (integrable_prod_iff hF.aestronglyMeasurable).2
    refine ⟨hInt,?_⟩
    have H: (fun X=>∫t,‖f (X,t)‖ ∂ν0)=fun X=>repulsionWeight X*sectorEnergy (fun t=>F.value (X,t)):=by
      funext X
      simp only [f,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (repulsion_weight_nonneg X) (sq_nonneg _))]
      rw [integral_const_mul]
      rfl
    rw [H]
    exact hR

theorem actual_sector_repulsion_original (F:PhysicalSectorTest I q n):
    actualSectorRepulsion F=∫X,repulsionWeight X*sectorEnergy (fun t=>F.value (X,t)) ∂particleVolume I:=by
  unfold actualSectorRepulsion
  rw [show physicalSectorMeasure I n=(particleVolume I).prod (ν n) from rfl,
    integral_prod _ (actual_sector_repulsion_integrable F)]
  apply integral_congr_ae
  exact Eventually.of_forall (fun X=>by change (∫t,repulsionWeight X*‖F.value (X,t)‖^2 ∂ν n)=_;rw [integral_const_mul];rfl)

theorem actual_sector_mass_integral (F:PhysicalSectorTest I q n):
    (∫p,‖F.value p‖^2 ∂physicalSectorMeasure I n)=‖F.graph.1‖^2:=by
  unfold PhysicalSectorTest.graph
  rw [lp_sq_norm_actual_integral]

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_sector_repulsion_integrable
#print axioms NeutralFrohlichFock.actual_sector_repulsion_original
