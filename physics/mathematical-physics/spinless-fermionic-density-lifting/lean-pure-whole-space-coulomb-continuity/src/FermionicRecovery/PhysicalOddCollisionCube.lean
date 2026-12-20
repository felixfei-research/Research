import FermionicRecovery.ActualOddCubeWeakEstimate

/-!
# Actual spinless complex-state mass on a shrinking first-pair cube
The transported state is the literal antisymmetric input. Its two real
components are odd under simultaneous inversion of all relative
coordinates, and its relative derivatives are half the difference of the
first two physical weak derivatives. This keeps the localized kinetic
charge, which is indispensable to an o(δ²) probability, not just O(δ²).
-/
open MeasureTheory Filter Set Function
open scoped BigOperators
namespace FermionicRecovery
open FermionicCompactness FermionicReservoir
set_option maxHeartbeats 1200000

variable {d n : ℕ}

def physicalRelativeCube (s : ℝ) : Set (PhysicalConfig d (n+1)) :=
  (flattenedPhysicalRelative d n) ⁻¹' relativeTensorCube s

theorem physicalRelativeCube_measurable (s : ℝ) :
    MeasurableSet (physicalRelativeCube (d := d) (n := n) s) :=
  (relativeTensorCube_measurable _).preimage (flattenedPhysicalRelative d n).measurable

private theorem actualRelativeTensor_flip (z : PairRelativeState d n) :
    actualRelativeTensorChart d n ((-z.1.1,z.1.2),z.2) =
      ((fun i => -(actualRelativeTensorChart d n z).1 i),(actualRelativeTensorChart d n z).2) := by
  apply Prod.ext
  · funext i
    simp only [actualRelativeTensorChart_fst,PiLp.neg_apply]
  · funext j
    simp only [actualRelativeTensorChart_snd]

theorem actual_flattened_antisymmetry
    (ψ : PhysicalConfig d (n+1) → ℂ) (hA : complexSpinlessAntisymmetric ψ) :
    ∀ᵐ z ∂relativeTensorVolume d n,
      (ψ ∘ (flattenedPhysicalRelative d n).symm) ((fun i => -z.1 i),z.2) =
        -(ψ ∘ (flattenedPhysicalRelative d n).symm) z := by
  let T := actualRelativeTensorChart d n
  let P := physicalPairRelative d n
  have hP := (actualRelativeTensorChart_preserving d n).symm T
  have hOdd := physical_spinless_relative_first_pair_is_odd d n ψ hA
  filter_upwards [hP.quasiMeasurePreserving.ae hOdd] with z hz
  let y := T.symm z
  have hy : T y = z := T.apply_symm_apply z
  have hFlip : T.symm ((fun i => -z.1 i),z.2) = ((-y.1.1,y.1.2),y.2) := by
    apply T.injective
    rw [MeasurableEquiv.apply_symm_apply]
    have hF : T ((-y.1.1,y.1.2),y.2) = ((fun i => -(T y).1 i),(T y).2) :=
      actualRelativeTensor_flip y
    rw [hy] at hF
    exact hF.symm
  change ψ (P.symm (T.symm ((fun i => -z.1 i),z.2))) = -ψ (P.symm y)
  rw [hFlip]
  exact hz

noncomputable def literalRelativeKinetic
    (q : PhysicalAxis d (n+1) → PhysicalConfig d (n+1) → ℂ) (X : PhysicalConfig d (n+1)) :=
  ∑ i : Fin (d+1), (((1/2:ℝ)*((q (0,i) X).re-(q (1,i) X).re))^2+
                    ((1/2:ℝ)*((q (0,i) X).im-(q (1,i) X).im))^2)

theorem literalRelativeKinetic_nonneg
    (q : PhysicalAxis d (n+1) → PhysicalConfig d (n+1) → ℂ) (X : PhysicalConfig d (n+1)) :
    0 ≤ literalRelativeKinetic q X :=
  Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem real_component_memLp (f : PhysicalConfig d (n+1) → ℂ)
    (hf : Measurable f) (hF : Integrable (complexConfigurationProbability f) volume) :
    MemLp (fun X => (f X).re) 2 volume ∧ MemLp (fun X => (f X).im) 2 volume := by
  have hR := Complex.continuous_re.measurable.comp hf
  have hI := Complex.continuous_im.measurable.comp hf
  constructor
  · apply (memLp_two_iff_integrable_sq hR.aestronglyMeasurable).mpr
    exact hF.mono' (hR.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun X => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (component_squares_le_complexProbability (f X)).1)
  · apply (memLp_two_iff_integrable_sq hI.aestronglyMeasurable).mpr
    exact hF.mono' (hI.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun X => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (component_squares_le_complexProbability (f X)).2)

theorem literal_physical_odd_collision_cube_kinetic_bound
    (ψ : PhysicalConfig d (n+1) → ℂ) (q : PhysicalAxis d (n+1) → PhysicalConfig d (n+1) → ℂ)
    (hψ : Measurable ψ) (hP : Integrable (complexConfigurationProbability ψ) volume)
    (hA : complexSpinlessAntisymmetric ψ)
    (hq : ∀ p, Measurable (q p) ∧ Integrable (complexConfigurationProbability (q p)) volume ∧
      complexPhysicalWeakDerivative p ψ (q p)) :
    Integrable (literalRelativeKinetic q) volume ∧
    ∀ s : ℝ, 0 ≤ s →
      (∫ X in physicalRelativeCube s, complexConfigurationProbability ψ X) ≤
        ((d+1:ℕ):ℝ)*s^2 * ∫ X in physicalRelativeCube s, literalRelativeKinetic q X := by
  let T := flattenedPhysicalRelative d n
  let μ := relativeTensorVolume d n
  have hT : MeasurePreserving T volume μ := flattenedPhysicalRelative_preserving d n
  have hInv := hT.symm T
  let U (X : PhysicalConfig d (n+1)) := (ψ X).re
  let V (X : PhysicalConfig d (n+1)) := (ψ X).im
  let a (p : PhysicalAxis d (n+1)) (X : PhysicalConfig d (n+1)) := (q p X).re
  let b (p : PhysicalAxis d (n+1)) (X : PhysicalConfig d (n+1)) := (q p X).im
  let r (i : Fin (d+1)) (X : PhysicalConfig d (n+1)) := (1/2:ℝ)*(a (0,i) X-a (1,i) X)
  let j (i : Fin (d+1)) (X : PhysicalConfig d (n+1)) := (1/2:ℝ)*(b (0,i) X-b (1,i) X)
  have hUV : MemLp U 2 volume ∧ MemLp V 2 volume := real_component_memLp ψ hψ hP
  have hab (p : PhysicalAxis d (n+1)) : MemLp (a p) 2 volume ∧ MemLp (b p) 2 volume :=
    real_component_memLp (q p) (hq p).1 (hq p).2.1
  have hr₂ (i : Fin (d+1)) : Integrable (fun X => r i X ^ 2) volume := by
    have hR := ((hab (0,i)).1.sub (hab (1,i)).1).const_smul (1/2:ℝ)
    exact hR.integrable_sq
  have hj₂ (i : Fin (d+1)) : Integrable (fun X => j i X ^ 2) volume := by
    have hJ := ((hab (0,i)).2.sub (hab (1,i)).2).const_smul (1/2:ℝ)
    exact hJ.integrable_sq
  have hrM (i : Fin (d+1)) : Measurable (r i) := by
    exact measurable_const.mul
      ((Complex.continuous_re.measurable.comp (hq (0,i)).1).sub
        (Complex.continuous_re.measurable.comp (hq (1,i)).1))
  have hjM (i : Fin (d+1)) : Measurable (j i) := by
    exact measurable_const.mul
      ((Complex.continuous_im.measurable.comp (hq (0,i)).1).sub
        (Complex.continuous_im.measurable.comp (hq (1,i)).1))
  have hK : Integrable (literalRelativeKinetic q) volume :=
    integrable_finset_sum Finset.univ (fun i _ => (hr₂ i).add (hj₂ i))
  refine ⟨hK,fun s hs => ?_⟩
  let R := relativeTensorCube (m := d+1) (Y := PhysicalAxis d n → ℝ) s
  let B := physicalRelativeCube (d := d) (n := n) s
  have hRR : MeasurePreserving T.symm (μ.restrict R) (volume.restrict B) := by
    have hRest : MeasurePreserving T (volume.restrict B) (μ.restrict R) :=
      hT.restrict_preimage (relativeTensorCube_measurable s)
    exact hRest.symm T
  have hOdd := actual_flattened_antisymmetry ψ hA
  have hUodd : ∀ᵐ z ∂μ, (U ∘ T.symm) ((fun i => -z.1 i),z.2) = -(U ∘ T.symm) z := by
    filter_upwards [hOdd] with z hz
    simpa only [T,U,Function.comp_apply,Complex.neg_re] using congrArg Complex.re hz
  have hVodd : ∀ᵐ z ∂μ, (V ∘ T.symm) ((fun i => -z.1 i),z.2) = -(V ∘ T.symm) z := by
    filter_upwards [hOdd] with z hz
    simpa only [T,V,Function.comp_apply,Complex.neg_im] using congrArg Complex.im hz
  have hUR := actual_odd_relative_tensor_cube_mass (U ∘ T.symm) (fun i => r i ∘ T.symm)
    ((Complex.continuous_re.measurable.comp hψ).comp T.symm.measurable)
    (hInv.integrable_comp_of_integrable hUV.1.integrable_sq)
    (fun i => (hrM i).comp T.symm.measurable)
    (fun i => hInv.integrable_comp_of_integrable (hr₂ i))
    (fun i => actual_flat_relative_coordinate_weak d n i U (a (0,i)) (a (1,i))
      hUV.1 (hab (0,i)).1 (hab (1,i)).1 (hq (0,i)).2.2.1 (hq (1,i)).2.2.1) hUodd hs
  have hVI := actual_odd_relative_tensor_cube_mass (V ∘ T.symm) (fun i => j i ∘ T.symm)
    ((Complex.continuous_im.measurable.comp hψ).comp T.symm.measurable)
    (hInv.integrable_comp_of_integrable hUV.2.integrable_sq)
    (fun i => (hjM i).comp T.symm.measurable)
    (fun i => hInv.integrable_comp_of_integrable (hj₂ i))
    (fun i => actual_flat_relative_coordinate_weak d n i V (b (0,i)) (b (1,i))
      hUV.2 (hab (0,i)).2 (hab (1,i)).2 (hq (0,i)).2.2.2 (hq (1,i)).2.2.2) hVodd hs
  have hU (i : Fin (d+1)) : (∫ z in R, (r i (T.symm z))^2 ∂μ) = ∫ X in B, (r i X)^2 :=
    hRR.integral_comp' (fun X => (r i X)^2)
  have hV (i : Fin (d+1)) : (∫ z in R, (j i (T.symm z))^2 ∂μ) = ∫ X in B, (j i X)^2 :=
    hRR.integral_comp' (fun X => (j i X)^2)
  have hPSplit : (∫ X in B, complexConfigurationProbability ψ X) =
      (∫ z in R, (U (T.symm z))^2 ∂μ)+(∫ z in R, (V (T.symm z))^2 ∂μ) := by
    rw [hRR.integral_comp' (fun X => (U X)^2),hRR.integral_comp' (fun X => (V X)^2),
      ← integral_add hUV.1.integrable_sq.integrableOn hUV.2.integrable_sq.integrableOn]
    simp only [complexConfigurationProbability,Complex.normSq_apply,U,V,pow_two]
  have hKSplit : (∫ X in B, literalRelativeKinetic q X) =
      (∑ i, ∫ X in B, (r i X)^2)+(∑ i, ∫ X in B, (j i X)^2) := by
    change (∫ X in B, ∑ i, ((r i X)^2+(j i X)^2)) = _
    have hInt (i : Fin (d+1)) : Integrable (fun X => (r i X)^2+(j i X)^2)
        (volume.restrict B) := ((hr₂ i).add (hj₂ i)).integrableOn
    calc
      _ = ∑ i, ∫ X in B, ((r i X)^2+(j i X)^2) :=
        integral_finset_sum (μ := volume.restrict B) Finset.univ
          (f := fun i X => (r i X)^2+(j i X)^2) (fun i _ => hInt i)
      _ = _ := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        exact integral_add (hr₂ i).integrableOn (hj₂ i).integrableOn
  rw [hPSplit,hKSplit,mul_add]
  apply add_le_add
  · rw [Finset.sum_fin_eq_sum_range]
    simpa only [Function.comp_apply,R,μ,hU] using hUR
  · rw [Finset.sum_fin_eq_sum_range]
    simpa only [Function.comp_apply,R,μ,hV] using hVI

end FermionicRecovery
