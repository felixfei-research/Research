import NeutralFrohlichActualParticleSpinHardy

/-! Derive actual inverse-square pair integrability for a compact
smooth particle state by one-coordinate Hardy and Tonelli. -/
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators ENNReal
namespace NeutralFrohlichGram
open NeutralFrohlichSplit NeutralFrohlichLT
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def oneParticleSlice (i : ι) (ψ : (ι→PhysSpace)→E)
    (z : {j : ι // j≠i}→PhysSpace) (y : PhysSpace) : E :=
  ψ ((splitOne i).symm (y,z))

theorem splitOne_symm_other (i : ι) (p : PhysSpace × ({j : ι // j≠i}→PhysSpace)) (j : {j : ι // j≠i}) :
    (splitOne i).symm p j.1 = p.2 j := by
  rw [←splitOne_other i ((splitOne i).symm p) j,MeasurableEquiv.apply_symm_apply]

theorem oneParticleChart_affine (i : ι) (z : {j : ι // j≠i}→PhysSpace) :
    (fun y : PhysSpace => (splitOne i).symm (y,z)) =
      fun y => (splitOne i).symm (0,z)+particleProbeInsertion i y := by
  funext y j
  rw [Pi.add_apply,particleProbeInsertion_apply]
  by_cases h:j=i
  · subst j
    rw [if_pos rfl,splitOne_symm_first,splitOne_symm_first,zero_add]
  · rw [if_neg h,add_zero,splitOne_symm_other i (y,z) ⟨j,h⟩,
      splitOne_symm_other i (0,z) ⟨j,h⟩]

theorem oneParticleSlice_contDiff (i : ι) (ψ : (ι→PhysSpace)→E)
    (hψ : ContDiff ℝ 1 ψ) (z : {j : ι // j≠i}→PhysSpace) :
    ContDiff ℝ 1 (oneParticleSlice i ψ z) := by
  unfold oneParticleSlice
  have h : ContDiff ℝ 1 (fun y : PhysSpace => (splitOne i).symm (y,z)) := by
    rw [oneParticleChart_affine]
    exact contDiff_const.add (particleProbeInsertion i).contDiff
  exact hψ.comp h

theorem oneParticleSlice_compact (i : ι) (ψ : (ι→PhysSpace)→E)
    (hc : HasCompactSupport ψ) (z : {j : ι // j≠i}→PhysSpace) :
    HasCompactSupport (oneParticleSlice i ψ z) := by
  refine HasCompactSupport.of_support_subset_isCompact (hc.image (continuous_apply i)) ?_
  intro y hy
  refine ⟨(splitOne i).symm (y,z),subset_tsupport _ hy,?_⟩
  exact splitOne_symm_first i (y,z)

theorem oneParticleSlice_partial (i : ι) (ψ : (ι→PhysSpace)→E)
    (hψ : ContDiff ℝ 1 ψ) (z : {j : ι // j≠i}→PhysSpace) (y u : PhysSpace) :
    fderiv ℝ (oneParticleSlice i ψ z) y u = actualParticlePartial ψ i u ((splitOne i).symm (y,z)) := by
  have hJ : HasFDerivAt (fun y : PhysSpace => (splitOne i).symm (y,z)) (particleProbeInsertion i) y := by
    rw [oneParticleChart_affine]
    exact (particleProbeInsertion i).hasFDerivAt.const_add _
  exact congrArg (fun D : PhysSpace→L[ℝ] E => D u)
    (((hψ.differentiable le_rfl _).hasFDerivAt.comp y hJ).fderiv)

theorem actual_particle_pair_integrable (ψ : (ι→PhysSpace)→E)
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (i j : ι) :
    Integrable (fun X=>(dist (X i) (X j))⁻¹^2*‖ψ X‖^2) (particleVolume ι) := by
  by_cases hij:i=j
  · subst j
    simp
  let k : {j : ι // j≠i} := ⟨j,Ne.symm hij⟩
  let μ := particleVolume {j : ι // j≠i}
  let e := (splitOne i).symm
  let A : (ι→PhysSpace)→ℝ := fun X => (dist (X i) (X j))⁻¹^2*‖ψ X‖^2
  let B : (ι→PhysSpace)→ℝ := fun X => 4*∑ d : Fin 3,‖actualParticlePartial ψ i (physBasis d) X‖^2
  have hA : Measurable A := by
    unfold A
    exact (by fun_prop : Measurable (fun X : ι→PhysSpace => (dist (X i) (X j))⁻¹^2)).mul
      (hψ.continuous.norm.pow 2).measurable
  have hAn : ∀ X, 0≤A X := by intro X;unfold A;positivity
  have hBn : ∀ X, 0≤B X := by intro X;unfold B;positivity
  have hB : Integrable B (particleVolume ι) := by
    unfold B
    exact (integrable_finset_sum _ fun d _=>actualParticlePartial_sq_integrable ψ hψ hc i (physBasis d)).const_mul 4
  have hBm : Measurable B := by
    unfold B
    exact (Finset.measurable_sum _ fun d _=>(actualParticlePartial_continuous ψ i (physBasis d) hψ).norm.measurable.pow_const 2).const_mul 4
  have he := (splitOne_volume i).symm _
  have hslice (z : {j : ι // j≠i}→PhysSpace) :
      (∫⁻ y : PhysSpace, ENNReal.ofReal (A (e (y,z)))) ≤ ∫⁻ y : PhysSpace, ENNReal.ofReal (B (e (y,z))) := by
    let u := oneParticleSlice i ψ z
    have hu := oneParticleSlice_contDiff i ψ hψ z
    have hcu := oneParticleSlice_compact i ψ hc z
    have h1 := actual_oneCenterHardy_four (z k) u hu hcu
    have h2 := mul_le_mul_of_nonneg_left (actual_integrated_kinetic_domination u hu hcu) (by norm_num : (0:ℝ)≤4)
    have hAe : (fun y : PhysSpace => A (e (y,z))) = fun y => (dist y (z k))⁻¹^2*physicalMassDensity u y := by
      funext y
      unfold A e physicalMassDensity u oneParticleSlice
      rw [splitOne_symm_first,splitOne_symm_other i (y,z) k]
    have hBe : (fun y : PhysSpace => B (e (y,z))) = fun y => 4*physicalCoordinateKinetic u y := by
      funext y
      unfold B physicalCoordinateKinetic u e
      simp_rw [oneParticleSlice_partial i ψ hψ z y]
    simp_rw [congrFun hAe,congrFun hBe]
    rw [←ofReal_integral_eq_lintegral_ofReal h1.1 (Eventually.of_forall fun x=>by unfold physicalMassDensity;positivity),
      ←ofReal_integral_eq_lintegral_ofReal ((actual_coordinate_kinetic_integrable u hu hcu).const_mul 4)
        (Eventually.of_forall fun x=>by unfold physicalCoordinateKinetic;positivity)]
    rw [integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (h1.2.trans h2)
  have hInt : (∫⁻ X,ENNReal.ofReal (A X) ∂particleVolume ι) ≤ ∫⁻ X,ENNReal.ofReal (B X) ∂particleVolume ι := by
    rw [←he.lintegral_comp_emb e.measurableEmbedding,←he.lintegral_comp_emb e.measurableEmbedding]
    change (∫⁻ p,ENNReal.ofReal (A (e p)) ∂volume.prod μ) ≤
      ∫⁻ p,ENNReal.ofReal (B (e p)) ∂volume.prod μ
    rw [lintegral_prod_symm' (fun p=>ENNReal.ofReal (A (e p)))
      ((ENNReal.measurable_ofReal.comp hA).comp e.measurable),
      lintegral_prod_symm' (fun p=>ENNReal.ofReal (B (e p)))
      ((ENNReal.measurable_ofReal.comp hBm).comp e.measurable)]
    exact lintegral_mono hslice
  exact (lintegral_ofReal_ne_top_iff_integrable hA.aestronglyMeasurable (Eventually.of_forall hAn)).1
    (ne_of_lt (hInt.trans_lt ((lintegral_ofReal_ne_top_iff_integrable hBm.aestronglyMeasurable
      (Eventually.of_forall hBn)).2 hB).lt_top))

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.oneParticleSlice_contDiff
#print axioms NeutralFrohlichGram.oneParticleSlice_compact
#print axioms NeutralFrohlichGram.oneParticleSlice_partial
#print axioms NeutralFrohlichGram.actual_particle_pair_integrable
