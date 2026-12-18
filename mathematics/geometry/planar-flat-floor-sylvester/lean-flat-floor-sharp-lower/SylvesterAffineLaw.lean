import SylvesterCapArea
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace SylvesterTriangle

def affineHomeo (e : Plane ≃ᵃ[ℝ] Plane) : Plane ≃ₜ Plane where
  toEquiv := e.toEquiv
  continuous_toFun := by
    have he : (e : Plane → Plane) = fun x => e.linear x+e 0 := by
      ext x : 1
      simpa using (e.map_vadd (0:Plane) x)
    change Continuous (e : Plane → Plane)
    rw [he]
    exact e.linear.toLinearMap.continuous_of_finiteDimensional.add continuous_const
  continuous_invFun := by
    have he : (e.symm : Plane → Plane) = fun x => e.symm.linear x+e.symm 0 := by
      ext x : 1
      simpa using (e.symm.map_vadd (0:Plane) x)
    change Continuous (e.symm : Plane → Plane)
    rw [he]
    exact e.symm.linear.toLinearMap.continuous_of_finiteDimensional.add continuous_const

theorem affine_map_volume (e : Plane ≃ᵃ[ℝ] Plane) :
    Measure.map e volume = ENNReal.ofReal |(LinearMap.det e.linear.toLinearMap)⁻¹| •
      (volume : Measure Plane) := by
  letI : (volume : Measure Plane).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  have he : (e : Plane → Plane) = (fun x => e 0+x) ∘ e.linear := by
    ext x : 1
    simpa [Function.comp_apply,add_comm] using (e.map_vadd (0:Plane) x)
  rw [he, ← Measure.map_map (show Measurable (fun x : Plane => e 0+x) from measurable_const.add measurable_id)
    (show Measurable (e.linear : Plane → Plane) from e.linear.toLinearMap.continuous_of_finiteDimensional.measurable)]
  have hD : LinearMap.det e.linear.toLinearMap ≠ 0 := LinearEquiv.isUnit_det' e.linear |>.ne_zero
  change Measure.map (fun x : Plane => e 0+x)
    (Measure.map e.linear.toLinearMap volume) = _
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hD,Measure.map_smul]
  congr 1
  exact Measure.IsAddLeftInvariant.map_add_left_eq_self _

theorem affine_uniform_map (e : Plane ≃ᵃ[ℝ] Plane) (K : Set Plane)
    (hm : MeasurableSet K) (h₀ : volume K ≠ 0) (hfin : volume K ≠ ⊤) :
    Measure.map e (uniformOn K) = uniformOn (e '' K) := by
  let f := (affineHomeo e).toMeasurableEquiv
  let c := ENNReal.ofReal |(LinearMap.det e.linear.toLinearMap)⁻¹|
  have hD : LinearMap.det e.linear.toLinearMap ≠ 0 := LinearEquiv.isUnit_det' e.linear |>.ne_zero
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (abs_pos.mpr (inv_ne_zero hD))).ne'
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hvol : (volume : Measure Plane) K = c*volume (e '' K) := by
    have h := congrArg (fun (μ : Measure Plane) => μ (e '' K)) (affine_map_volume e)
    change (Measure.map f volume) (f '' K) = _ at h
    simpa only [MeasurableEquiv.map_apply, MeasurableEquiv.preimage_image,Measure.smul_apply,
      smul_eq_mul] using h
  have hci : volume (e '' K) ≠ 0 := fun h => h₀ (by simp [hvol,h])
  have hciT : volume (e '' K) ≠ ⊤ := fun h => hfin (by simp [hvol,h,hc])
  unfold uniformOn
  rw [Measure.map_smul]
  change (volume K)⁻¹ • Measure.map f (volume.restrict K) =
    (volume (f '' K))⁻¹ • volume.restrict (f '' K)
  rw [show Measure.map f (volume.restrict K) = (Measure.map f volume).restrict (f '' K) from
    by
      apply Measure.ext
      intro S hs
      rw [MeasurableEquiv.map_apply,Measure.restrict_apply (f.measurable hs),Measure.restrict_apply hs,
        MeasurableEquiv.map_apply]
      congr 1
      rw [preimage_inter, f.preimage_image]]
  change (volume K)⁻¹ • (Measure.map e volume).restrict (e '' K) = _
  rw [affine_map_volume,Measure.restrict_smul,smul_smul,hvol,ENNReal.mul_inv]
  · change (c⁻¹ * (volume (e '' K))⁻¹ * c) • _ = _
    rw [mul_comm c⁻¹ ((volume (e '' K))⁻¹),mul_assoc,
      ENNReal.inv_mul_cancel hc hct, mul_one]
    rfl
  · exact Or.inl hc
  · exact Or.inl hct

theorem affine_success_iff (e : Plane ≃ᵃ[ℝ] Plane) {m : ℕ} (A B : Plane)
    (x : Fin m → Plane) :
    (fun i => e (x i)) ∈ success (e A) (e B) ↔ x ∈ success A B := by
  have he : {(e A),(e B)} ∪ range (fun i => e (x i)) = e '' ({A,B} ∪ range x) := by
    rw [image_union, Set.image_insert_eq, Set.image_singleton]
    congr 1
    exact range_comp e x
  simp only [success, mem_setOf_eq, he]
  have hh : convexHull ℝ (e '' ({A,B} ∪ range x)) = e '' convexHull ℝ ({A,B} ∪ range x) :=
    (e.toAffineMap.image_convexHull _).symm
  rw [hh]
  change (∀ i, affineHomeo e (x i) ∈ frontier ((affineHomeo e) '' convexHull ℝ ({A,B} ∪ range x))) ↔ _
  simp only [← (affineHomeo e).image_frontier, (affineHomeo e).injective.mem_set_image]

theorem affine_successProbability (e : Plane ≃ᵃ[ℝ] Plane)
    (m : ℕ) (K : Set Plane) (hm : MeasurableSet K) (h₀ : volume K ≠ 0) (hfin : volume K ≠ ⊤)
    (A B : Plane) :
    successProbability m (e '' K) (e A) (e B) = successProbability m K A B := by
  letI : IsProbabilityMeasure (uniformOn K) := uniformOn_probability K h₀ hfin
  have hM : MeasurePreserving e (uniformOn K) (uniformOn (e '' K)) :=
    ⟨(affineHomeo e).continuous.measurable,affine_uniform_map e K hm h₀ hfin⟩
  letI : IsProbabilityMeasure (uniformOn (e '' K)) := (hM.map_eq ▸
    Measure.isProbabilityMeasure_map hM.measurable.aemeasurable)
  have hP : MeasurePreserving (fun x : Fin m → Plane => fun i => e (x i))
      (iidLaw m K) (iidLaw m (e '' K)) := measurePreserving_pi _ _ (fun _ => hM)
  unfold successProbability
  congr 1
  rw [← hP.map_eq, Measure.map_apply hP.measurable (success_measurable (e A) (e B))]
  congr 1
  ext x
  exact affine_success_iff e A B x
end SylvesterTriangle
