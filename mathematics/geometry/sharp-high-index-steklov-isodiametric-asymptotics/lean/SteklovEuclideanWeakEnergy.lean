import SteklovCellVerticalEnergy
import SteklovWeakGlue
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
Admissibility as a real weak H¹ probe on the genuine Euclidean interior,
and identification of its actual Euclidean bulk energy with the
Cartesian directional derivatives used in the collar construction.
The boundary is not measured in the Cartesian product metric.
-/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology NNReal ENNReal

namespace SharpSteklov

def euclideanTrial (u : PlanarTest) (z : Plane) : ℝ :=
  u (euclideanX z) (euclideanY z)

def euclideanCoordinates : Plane ≃ᵐ (ℝ × ℝ) :=
  (EuclideanSpace.measurableEquiv (Fin 2)).trans MeasurableEquiv.finTwoArrow

theorem euclideanCoordinates_fst (z : Plane) : (euclideanCoordinates z).1 = euclideanX z := rfl
theorem euclideanCoordinates_snd (z : Plane) : (euclideanCoordinates z).2 = euclideanY z := rfl

theorem euclideanCoordinates_volumePreserving : MeasurePreserving euclideanCoordinates :=
  (volume_preserving_finTwoArrow ℝ).comp (EuclideanSpace.volume_preserving_measurableEquiv (Fin 2))

theorem euclideanCoordinates_lipschitz : LipschitzWith 1 euclideanCoordinates := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hy : dist (euclideanY x) (euclideanY y) ≤ dist x y := by
    simpa only [euclideanY,dist_eq_norm,PiLp.sub_apply] using (PiLp.norm_apply_le (x-y) (1 : Fin 2))
  have hx : dist (euclideanX x) (euclideanX y) ≤ dist x y := by
    simpa only [NNReal.coe_one,one_mul] using euclideanX_lipschitz.dist_le_mul x y
  change max (dist (euclideanX x) (euclideanX y)) (dist (euclideanY x) (euclideanY y)) ≤ _
  simpa only [NNReal.coe_one,one_mul] using max_le hx hy

def EuclideanWeakH1 (D : Set Plane) (u : Plane → ℝ) : Prop :=
  MemLp u 2 (volume.restrict D) ∧ ∀ i : Fin 2,
    let g (z : Plane) := lineDeriv ℝ u z (EuclideanSpace.single i (1 : ℝ))
    MemLp g 2 (volume.restrict D) ∧
    ∀ φ : Plane → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ D →
      (∫ z in D, g z * φ z) =
        -(∫ z in D, u z * lineDeriv ℝ φ z (EuclideanSpace.single i (1 : ℝ)))

theorem actual_euclidean_weakH1_of_compact_Lipschitz {C : Set Plane} (hC : IsCompact C)
    {D : Set Plane} (hD : IsOpen D) (hDC : D ⊆ C) {u : Plane → ℝ} {K : ℝ≥0}
    (hu : LipschitzOnWith K u C) : EuclideanWeakH1 D u := by
  letI : IsFiniteMeasure ((volume : Measure Plane).restrict D) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact (measure_mono hDC).trans_lt hC.measure_lt_top⟩
  have hLip : LipschitzOnWith K u D := hu.mono hDC
  obtain ⟨M,hM⟩ := (hC.image_of_continuousOn hu.continuousOn).isBounded.exists_norm_le
  obtain ⟨hV,hG⟩ := memLp_probe_and_lineDeriv_of_lipschitzOn volume hD hLip M
    (fun z hz => hM _ (mem_image_of_mem u (hDC hz)))
  refine ⟨hV,?_⟩
  intro i
  refine ⟨hG _,?_⟩
  intro φ hφ hφS hInside
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hφS hφ le_rfl
  exact weak_lineDeriv_open_of_lipschitzOn volume hD hLip hL hφS hInside _

theorem euclideanTrial_dx (u : PlanarTest) (z : Plane) :
    lineDeriv ℝ (euclideanTrial u) z (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
      deriv (fun x => u x (euclideanY z)) (euclideanX z) := by
  unfold lineDeriv
  have e (t : ℝ) : euclideanTrial u (z+t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
      u (euclideanX z+t) (euclideanY z) := by
    norm_num [euclideanTrial,euclideanX,euclideanY,PiLp.add_apply,PiLp.smul_apply,
      EuclideanSpace.single_apply]
  simp only [e]
  simpa only [add_zero] using
    (deriv_comp_const_add (fun x : ℝ => u x (euclideanY z)) (euclideanX z) (0 : ℝ))

theorem euclideanTrial_dy (u : PlanarTest) (z : Plane) :
    lineDeriv ℝ (euclideanTrial u) z (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
      deriv (u (euclideanX z)) (euclideanY z) := by
  unfold lineDeriv
  have e (t : ℝ) : euclideanTrial u (z+t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
      u (euclideanX z) (euclideanY z+t) := by
    norm_num [euclideanTrial,euclideanX,euclideanY,PiLp.add_apply,PiLp.smul_apply,
      EuclideanSpace.single_apply]
  simp only [e,deriv_comp_const_add,add_zero]

def actualEuclideanWeakEnergy (D : Set Plane) (u : Plane → ℝ) : ℝ :=
  ∫ z in D, (lineDeriv ℝ u z (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))^2 +
    (lineDeriv ℝ u z (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))^2

theorem actual_euclidean_weakEnergy_cartesian (D : Set Plane) (u : PlanarTest) :
    actualEuclideanWeakEnergy D (euclideanTrial u) =
      ∫ p in euclideanCoordinates.symm ⁻¹' D, probeEnergyDensity u p.1 p.2 := by
  let g (z : Plane) :=
    (lineDeriv ℝ (euclideanTrial u) z (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))^2 +
    (lineDeriv ℝ (euclideanTrial u) z (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))^2
  change (∫ z in D, g z) = _
  rw [← euclideanCoordinates_volumePreserving.symm.setIntegral_preimage_emb
    euclideanCoordinates.symm.measurableEmbedding g D]
  have he (p : ℝ × ℝ) : g (euclideanCoordinates.symm p) = probeEnergyDensity u p.1 p.2 := by
    simp only [g,euclideanTrial_dx,euclideanTrial_dy,probeEnergyDensity,
      ← euclideanCoordinates_fst,← euclideanCoordinates_snd,MeasurableEquiv.apply_symm_apply]
  simp only [he]

#print axioms actual_euclidean_weakH1_of_compact_Lipschitz
#print axioms actual_euclidean_weakEnergy_cartesian

end SharpSteklov
