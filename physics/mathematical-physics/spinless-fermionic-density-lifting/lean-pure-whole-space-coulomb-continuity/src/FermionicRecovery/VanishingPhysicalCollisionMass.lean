import FermionicRecovery.PhysicalOddCollisionCube
import FermionicRecovery.CollisionDistanceGeometry
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Full physical common-collision probability is little-o of δ²

This is not an input estimate about a proxy transition measure. Exact
physical pair charts and antisymmetry imply a derivative charge on the
same shrinking cube. The cube shrinks onto the null first-pair diagonal.
Its whole-configuration Lebesgue dominated convergence therefore turns
the quadratic estimate into the strictly vanishing scaled probability.
-/
open MeasureTheory Filter Set Function
open scoped BigOperators Topology
namespace FermionicRecovery
open FermionicCompactness FermionicReservoir
set_option maxHeartbeats 1050000

variable {d n : ℕ}

private theorem relative_first_pair_coordinate
    (X : PhysicalConfig d (n+1)) (i : Fin (d+1)) :
    (flattenedPhysicalRelative d n X).1 i = X 0 i-X 1 i := by
  unfold flattenedPhysicalRelative
  rw [MeasurableEquiv.trans_apply,actualRelativeTensorChart_fst,physicalPairRelative_apply,
    relativePairCLE_apply]
  change (X 0-X 1) i = X 0 i - X 1 i
  rw [PiLp.sub_apply]

theorem first_pair_norm_le_actual_collision (X : PhysicalConfig d (n+1)) :
    ‖X 0-X 1‖ ≤ collisionDistance X := by
  rw [collisionDistance_eq_collisionLengthVector_norm]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [collisionLengthVector_norm_sq]
  unfold collisionSq
  let f (i j : Fin (n+2)) : ℝ := if i<j then ‖X i-X j‖^2 else 0
  change ‖X 0-X 1‖^2 ≤ ∑ i, ∑ j, f i j
  have hPos (i j : Fin (n+2)) : 0 ≤ f i j := by
    unfold f
    split <;> positivity
  calc
    _ = f 0 1 := by
      have h01 : (0 : Fin (n+2)) < 1 := by
        change (0:ℕ) < 1
        omega
      simp only [f,if_pos h01]
    _ ≤ ∑ j, f 0 j := Finset.single_le_sum (fun j _ => hPos 0 j) (Finset.mem_univ _)
    _ ≤ ∑ i, ∑ j, f i j :=
      Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hPos i j) (Finset.mem_univ _)

def actualCollisionBall (s : ℝ) : Set (PhysicalConfig d (n+1)) :=
  {X | collisionDistance X ≤ s}

theorem actualCollisionBall_measurable (s : ℝ) :
    MeasurableSet (actualCollisionBall (d := d) (n := n) s) :=
  measurableSet_le (Real.continuous_sqrt.measurable.comp actual_collisionSq_contDiff.continuous.measurable)
    measurable_const

theorem actualCollisionBall_subset_pairCube (s : ℝ) :
    actualCollisionBall (d := d) (n := n) s ⊆ physicalRelativeCube s := by
  intro X hX
  change (flattenedPhysicalRelative d n X) ∈ relativeTensorCube s
  rw [relativeTensorCube,mem_prod]
  refine ⟨?_,mem_univ _⟩
  rw [mem_univ_pi]
  intro i
  rw [mem_Icc,relative_first_pair_coordinate]
  apply abs_le.mp
  calc
    _ = ‖(X 0-X 1) i‖ := by rw [PiLp.sub_apply,Real.norm_eq_abs]
    _ ≤ ‖X 0-X 1‖ := PiLp.norm_apply_le _ _
    _ ≤ collisionDistance X := first_pair_norm_le_actual_collision X
    _ ≤ s := hX

private theorem actual_first_relative_coordinate_ae_nonzero :
    ∀ᵐ X : PhysicalConfig d (n+1) ∂volume, (flattenedPhysicalRelative d n X).1 0 ≠ 0 := by
  let T := flattenedPhysicalRelative d n
  let μ := (volume : Measure (Fin (d+1) → ℝ))
  let ν := (volume : Measure (PhysicalAxis d n → ℝ))
  have hz : ∀ᵐ z ∂μ, z 0 ≠ (0:ℝ) := by
    change ∀ᵐ z ∂(volume : Measure (Fin (d+1) → ℝ)), z 0 ≠ (0:ℝ)
    rw [MeasureTheory.volume_pi]
    exact Measure.ae_eval_ne (fun _ : Fin (d+1) => (volume : Measure ℝ)) 0 0
  have hf : ∀ᵐ z ∂μ.prod ν, z.1 0 ≠ (0:ℝ) :=
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae hz
  exact (flattenedPhysicalRelative_preserving d n).quasiMeasurePreserving.ae hf

theorem actual_pair_cube_integral_tendsto_zero
    (s : ℕ → ℝ) (hs : Tendsto s atTop (𝓝 0))
    (f : PhysicalConfig d (n+1) → ℝ) (hf : Integrable f volume) :
    Tendsto (fun k => ∫ X in physicalRelativeCube (s k), f X) atTop (𝓝 0) := by
  let I (k : ℕ) := (physicalRelativeCube (d := d) (n := n) (s k)).indicator f
  have hIM (k : ℕ) : AEStronglyMeasurable (I k) volume :=
    hf.aestronglyMeasurable.indicator (physicalRelativeCube_measurable (s k))
  have hBound (k : ℕ) : ∀ᵐ X ∂volume, ‖I k X‖ ≤ ‖f X‖ :=
    Eventually.of_forall fun X => by
      change ‖(physicalRelativeCube (s k)).indicator f X‖ ≤ ‖f X‖
      by_cases hX : X∈physicalRelativeCube (s k)
      · rw [indicator_of_mem hX]
      · rw [indicator_of_notMem hX,norm_zero]
        exact norm_nonneg _
  have hSmall : ∀ᵐ X ∂volume, Tendsto (fun k => I k X) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [actual_first_relative_coordinate_ae_nonzero (d := d) (n := n)] with X hX
    have hP : 0 < |(flattenedPhysicalRelative d n X).1 0| := abs_pos.mpr hX
    have hScale : ∀ᶠ k in atTop, s k < |(flattenedPhysicalRelative d n X).1 0| :=
      hs.eventually (gt_mem_nhds hP)
    have hZero : (fun _ : ℕ => (0:ℝ)) =ᶠ[atTop] (fun k => I k X) := by
      filter_upwards [hScale] with k hk
      have hNot : X ∉ physicalRelativeCube (s k) := by
        intro hIn
        have hR : (flattenedPhysicalRelative d n X) ∈
          relativeTensorCube (s k) := hIn
        rw [relativeTensorCube,mem_prod,mem_univ_pi] at hR
        exact (not_le_of_gt hk) (abs_le.mpr (hR.1 0))
      change (0:ℝ) = (physicalRelativeCube (s k)).indicator f X
      rw [indicator_of_notMem hNot]
    exact tendsto_const_nhds.congr' hZero
  have hD := tendsto_integral_of_dominated_convergence (fun X => ‖f X‖) hIM hf.norm hBound hSmall
  simpa only [I,integral_indicator (physicalRelativeCube_measurable _),integral_zero] using hD

theorem literal_spinless_common_collision_mass_is_little_o_sq
    (ψ : PhysicalConfig d (n+1) → ℂ) (q : PhysicalAxis d (n+1) → PhysicalConfig d (n+1) → ℂ)
    (hψ : Measurable ψ) (hP : Integrable (complexConfigurationProbability ψ) volume)
    (hA : complexSpinlessAntisymmetric ψ)
    (hq : ∀ p, Measurable (q p) ∧ Integrable (complexConfigurationProbability (q p)) volume ∧
      complexPhysicalWeakDerivative p ψ (q p))
    (δ : ℕ → ℝ) (hδ : ∀ k, 0 < δ k) (hδ₀ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun k => (∫ X in actualCollisionBall (2*δ k), complexConfigurationProbability ψ X)
      /(δ k)^2) atTop (𝓝 0) := by
  obtain ⟨hK,hE⟩ := literal_physical_odd_collision_cube_kinetic_bound ψ q hψ hP hA hq
  have hRadii : Tendsto (fun k => 2*δ k) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hδ₀
  have hC := actual_pair_cube_integral_tendsto_zero (fun k => 2*δ k) hRadii _ hK
  have hMajor : Tendsto (fun k => (4*((d+1:ℕ):ℝ)) *
      ∫ X in physicalRelativeCube (2*δ k), literalRelativeKinetic q X) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hC
  apply squeeze_zero (fun k => div_nonneg (integral_nonneg fun X => Complex.normSq_nonneg _)
    (sq_nonneg (δ k))) _ hMajor
  intro k
  have hSubset :
      (∫ X in actualCollisionBall (2*δ k), complexConfigurationProbability ψ X) ≤
      ∫ X in physicalRelativeCube (2*δ k), complexConfigurationProbability ψ X := by
    apply setIntegral_mono_set hP.integrableOn
    · exact Eventually.of_forall (fun X => Complex.normSq_nonneg (ψ X))
    · exact Eventually.of_forall (fun X hX => actualCollisionBall_subset_pairCube (2*δ k) hX)
  apply (div_le_iff₀ (sq_pos_of_pos (hδ k))).mpr
  calc
    _ ≤ ∫ X in physicalRelativeCube (2*δ k), complexConfigurationProbability ψ X := hSubset
    _ ≤ ((d+1:ℕ):ℝ)*(2*δ k)^2 * ∫ X in physicalRelativeCube (2*δ k), literalRelativeKinetic q X :=
      hE (2*δ k) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hδ k).le)
    _ = _ := by ring

end FermionicRecovery
