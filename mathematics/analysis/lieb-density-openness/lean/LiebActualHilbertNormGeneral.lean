import LiebActualCompactWavefieldFibre

/-! No ambient separability postulate is needed for Hilbert fibre
locality. Strong measurability gives a separable essential range
of the limiting derivative, so test countably many scalar projections
dense in that range, then close by continuity. This yields the same
literal AC norm and derivative on an arbitrary real Hilbert L² fibre. -/
set_option maxHeartbeats 2400000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace
namespace LiebFiniteSpinSewing
theorem actual_Hilbert_Sobolev_approximation_locality_general
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U W : ℕ→ℝ→H) (u w : ℝ→H)
    (hU : ∀ n,MemLp (U n) 2) (hu : MemLp u 2)
    (hW : ∀ n,MemLp (W n) 2) (hw : MemLp w 2)
    (hD : ∀ n t,HasDerivAt (U n) (W n t) t)
    (hS : Tendsto (fun n=>∫ t,‖U n t-u t‖^2) atTop (𝓝 0))
    (hSd : Tendsto (fun n=>∫ t,‖W n t-w t‖^2) atTop (𝓝 0)) :
    ∀ᵐ t ∂volume,u t=0→w t=0 := by
  obtain ⟨S,⟨T,hT,hST⟩,hAe⟩ := hw.aestronglyMeasurable.isSeparable_ae_range
  letI : Countable T := hT.to_subtype
  have hScalar (j : T) : ∀ᵐ t ∂volume,inner ℝ (j:H) (u t)=0→inner ℝ (j:H) (w t)=0 := by
    let a (n : ℕ) (t : ℝ) := inner ℝ (j:H) (U n t)
    let da (n : ℕ) (t : ℝ) := inner ℝ (j:H) (W n t)
    let a0 (t : ℝ) := inner ℝ (j:H) (u t)
    let da0 (t : ℝ) := inner ℝ (j:H) (w t)
    have hDer (n t) : HasDerivAt (a n) (da n t) t := by
      have h := (innerSL ℝ (j:H)).hasFDerivAt.comp_hasDerivAt t (hD n t)
      exact h
    exact actual_scalar_Sobolev_approximation_locality a da a0 da0
      (fun n=>actual_Hilbert_coordinate_memLp volume (j:H) (U n) (hU n))
      (actual_Hilbert_coordinate_memLp volume (j:H) u hu)
      (fun n=>actual_Hilbert_coordinate_memLp volume (j:H) (W n) (hW n))
      (actual_Hilbert_coordinate_memLp volume (j:H) w hw) hDer
      (actual_Hilbert_coordinate_strong_L2 volume (j:H) U u hU hu hS)
      (actual_Hilbert_coordinate_strong_L2 volume (j:H) W w hW hw hSd) 0
  have hAll := ae_all_iff.mpr hScalar
  filter_upwards [hAll,hAe] with t ht hwt hzero
  let K := {x : H|inner ℝ x (w t)=0}
  have hClosed : IsClosed K := isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hSub : T ⊆ K := fun j hj=>ht ⟨j,hj⟩ (by simp [hzero])
  have he : w t∈K := (closure_minimal hSub hClosed) (hST hwt)
  exact inner_self_eq_zero.mp he

theorem actual_Hilbert_norm_Sobolev_representative_general
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U W : ℕ→ℝ→H) (u w : ℝ→H)
    (hU : ∀ n,MemLp (U n) 2) (hu : MemLp u 2)
    (hW : ∀ n,MemLp (W n) 2) (hw : MemLp w 2)
    (hD : ∀ n t,HasDerivAt (U n) (W n t) t)
    (hS : Tendsto (fun n=>∫ t,‖U n t-u t‖^2) atTop (𝓝 0))
    (hSd : Tendsto (fun n=>∫ t,‖W n t-w t‖^2) atTop (𝓝 0)) :
    let da (t : ℝ) := inner ℝ (actualHilbertDirection (u t)) (w t)
    ∃ a : ℝ→ℝ, a=ᵐ[volume] (fun t=>‖u t‖) ∧ Continuous a ∧ MemLp a 2 ∧ MemLp da 2 ∧
      HasACIntervalRepresentation a da ∧
      (∫ t,(da t)^2)≤∫ t,‖w t‖^2 := by
  dsimp only
  let A (n : ℕ) (t : ℝ) := ‖U n t‖
  let DA (n : ℕ) (t : ℝ) := inner ℝ (actualHilbertDirection (U n t)) (W n t)
  let a0 (t : ℝ) := ‖u t‖
  let da (t : ℝ) := inner ℝ (actualHilbertDirection (u t)) (w t)
  have hDA (n) : MemLp (DA n) 2 :=
    actual_Hilbert_unit_slot_memLp volume _ (W n)
      (actual_Hilbert_direction_measurable volume (U n) (hU n).aestronglyMeasurable)
      (fun t=>actual_Hilbert_direction_bound (U n t)) (hW n)
  have hda : MemLp da 2 :=
    actual_Hilbert_unit_slot_memLp volume _ w (actual_Hilbert_direction_measurable volume u hu.aestronglyMeasurable)
      (fun t=>actual_Hilbert_direction_bound (u t)) hw
  have hLoc := actual_Hilbert_Sobolev_approximation_locality_general U W u w hU hu hW hw hD hS hSd
  have hF := actual_Hilbert_norm_value_strong volume U u (fun n=>(hU n).aestronglyMeasurable) hu.aestronglyMeasurable
    (fun n=>(memLp_two_iff_integrable_sq_norm ((hU n).sub hu).aestronglyMeasurable).mp ((hU n).sub hu)) hS
  have hG := actual_Hilbert_norm_gradient_strong_without_pointwise volume U u W w hU hu hW hw hS hSd hLoc
  obtain ⟨a,hEq,hC,ham,haRep,_⟩ := actual_AC_representative_from_strong_approximants A DA a0 da
    (fun n=>(hU n).norm) hu.norm hDA hda
    (fun n=>actual_differentiable_Hilbert_norm_AC (U n) (W n) (hD n) (hU n) (hW n)) hF hG
  refine ⟨a,hEq,hC,ham,hda,haRep,?_⟩
  have hdI := (memLp_two_iff_integrable_sq hda.aestronglyMeasurable).mp hda
  have hwI := (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).mp hw
  apply integral_mono hdI hwI
  intro t
  have h := (abs_real_inner_le_norm (actualHilbertDirection (u t)) (w t)).trans
    (mul_le_of_le_one_left (norm_nonneg _) (actual_Hilbert_direction_bound (u t)))
  simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr h

#print axioms actual_Hilbert_Sobolev_approximation_locality_general
#print axioms actual_Hilbert_norm_Sobolev_representative_general
end LiebFiniteSpinSewing
