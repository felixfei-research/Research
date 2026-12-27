import FrohlichActualClusterIntraField
/-! Uniform inverse-square control of the genuine remote field integral.
Only the separated support is used, not a bound on the full singular field. -/
noncomputable section
set_option maxHeartbeats 1600000
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit
variable {I J:Type*}[Fintype I][DecidableEq I][Fintype J]

theorem cluster_selected_vertex_bound (φ:(I→PhysSpace)×PhysSpace→ℝ)
    (hφ:ContDiff ℝ 1 φ)(hc:HasCompactSupport φ)(e:J→I)(C:ℝ)(hC:0≤C)
    (hp:∀X y j,φ (X,y)≠0→physicalCoulombField (X (e j)) y≤C):
    ‖∫X,∑j:J,∫y,physicalCoulombField (X (e j)) y*φ (X,y) ∂volume ∂particleVolume I‖≤
      (Fintype.card J:ℝ)*C*(∫p,‖φ p‖ ∂(particleVolume I).prod volume):=by
  let μ:=particleVolume I
  have hN:Integrable (fun p=>‖φ p‖) (μ.prod volume):=by
    rw [show μ.prod (volume:Measure PhysSpace)=volume by rw [show μ=volume from particleVolume_eq_volume I]; rfl]
    exact hφ.continuous.norm.integrable_of_hasCompactSupport hc.norm
  have hS(X:I→PhysSpace):Integrable (fun y=>‖φ (X,y)‖) volume:=by
    have hK:HasCompactSupport (fun y=>φ (X,y)):=by
      apply HasCompactSupport.of_support_subset_isCompact (hc.isCompact.image continuous_snd)
      intro y hy
      exact ⟨(X,y),subset_tsupport _ hy,rfl⟩
    exact (hφ.continuous.comp (continuous_const.prodMk continuous_id)).norm.integrable_of_hasCompactSupport hK.norm
  let A:=fun X:I→PhysSpace=>∫y,‖φ (X,y)‖
  let f:=fun X:I→PhysSpace=>∑j:J,∫y,physicalCoulombField (X (e j)) y*φ (X,y)
  have H(X:I→PhysSpace)(j:J):‖∫y,physicalCoulombField (X (e j)) y*φ (X,y)‖≤C*A X:=by
    apply (norm_integral_le_integral_norm _).trans
    rw [show C*A X=∫y,C*‖φ (X,y)‖ from (integral_const_mul C _).symm]
    apply integral_mono (cluster_coulomb_slice_integrable φ hφ hc X (e j)).norm ((hS X).const_mul C)
    intro y
    by_cases hz:φ (X,y)=0
    · simp [hz]
    · change ‖physicalCoulombField (X (e j)) y*φ (X,y)‖≤C*‖φ (X,y)‖
      rw [norm_mul,Real.norm_eq_abs (physicalCoulombField _ _),abs_of_nonneg (by unfold physicalCoulombField;positivity)]
      exact mul_le_mul_of_nonneg_right (hp X y j hz) (norm_nonneg _)
  have hP(X:I→PhysSpace):‖f X‖≤(Fintype.card J:ℝ)*C*A X:=by
    unfold f
    apply (norm_sum_le _ _).trans
    apply (Finset.sum_le_sum (fun j _=>H X j)).trans
    simp [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]
  have hI:Integrable f μ:=integrable_finset_sum _ (fun j _=>fixed_any_particle_coulomb_expectation_integrable φ hφ hc (e j))
  have hA:Integrable A μ:=hN.integral_prod_left
  apply (norm_integral_le_integral_norm f).trans
  change (∫X,‖f X‖ ∂μ)≤_
  calc
    _≤∫X,(Fintype.card J:ℝ)*C*A X ∂μ:=integral_mono hI.norm (hA.const_mul _) hP
    _=(Fintype.card J:ℝ)*C*(∫p,‖φ p‖ ∂μ.prod volume):=by
      rw [integral_const_mul,integral_prod _ hN]
end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.cluster_selected_vertex_bound
