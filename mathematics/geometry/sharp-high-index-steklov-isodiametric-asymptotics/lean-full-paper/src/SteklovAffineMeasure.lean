import SteklovAffineGradient
import SteklovEuclideanWeakEnergy
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal NNReal Pointwise Topology
namespace SharpSteklov
set_option maxHeartbeats 2000000

def steklovAffineHomeo (r : ℝ) (hr : r≠0) (U : Plane≃ₗᵢ[ℝ]Plane) (b : Plane) : Plane≃ₜ Plane :=
  U.toHomeomorph.trans ((Homeomorph.smulOfNeZero r hr).trans (IsometryEquiv.addRight b).toHomeomorph)

theorem steklov_affine_homeo_apply (r : ℝ) (hr : r≠0) (U : Plane≃ₗᵢ[ℝ]Plane) (b z : Plane) :
    steklovAffineHomeo r hr U b z=steklovAffineSim r U b z := rfl

theorem steklov_measure_image_preserving {e : Plane≃ₜ Plane} {μ : Measure Plane}
    (he : MeasurePreserving e μ μ) {s : Set Plane} (hs : MeasurableSet s) : μ (e '' s)=μ s := by
  have hM : MeasurableSet (e '' s) := e.toMeasurableEquiv.measurableSet_image.mpr hs
  conv_lhs => rw [←he.map_eq,Measure.map_apply he.measurable hM]
  rw [preimage_image_eq _ e.injective]

theorem steklov_affine_volume_image {r : ℝ} (hr : 0<r) (U : Plane≃ₗᵢ[ℝ]Plane) (b : Plane)
    (s : Set Plane) (hs : MeasurableSet s) :
    volume (steklovAffineHomeo r hr.ne' U b '' s)=ENNReal.ofReal (r^2)*volume s := by
  let e:=(IsometryEquiv.addRight b).toHomeomorph
  let R:=Homeomorph.smulOfNeZero (α:=Plane) r hr.ne'
  have h : steklovAffineHomeo r hr.ne' U b '' s=e '' (R '' (U '' s)) := by
    simp only [steklovAffineHomeo,Homeomorph.trans_apply,Set.image_image];rfl
  have hU : MeasurableSet (U '' s) := U.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr hs
  have hR : MeasurableSet (R '' (U '' s)) := R.toMeasurableEquiv.measurableSet_image.mpr hU
  rw [h,steklov_measure_image_preserving (e:=e) (measurePreserving_add_right volume b) hR]
  change volume (r • (U '' s))=_
  have HVol : volume (U '' s)=volume s := steklov_measure_image_preserving (e:=U.toHomeomorph) U.measurePreserving hs
  rw [Measure.addHaar_smul,HVol]
  have H : Module.finrank ℝ Plane=2 := by simp [Plane]
  rw [H,abs_of_nonneg (sq_nonneg r)]

theorem steklov_affine_Hausdorff_image {r : ℝ} (hr : 0<r) (U : Plane≃ₗᵢ[ℝ]Plane) (b : Plane)
    (s : Set Plane) :
    Measure.hausdorffMeasure (X:=Plane) 1 (steklovAffineHomeo r hr.ne' U b '' s)=
      ENNReal.ofReal r*Measure.hausdorffMeasure (X:=Plane) 1 s := by
  have h : steklovAffineHomeo r hr.ne' U b '' s=(IsometryEquiv.addRight b) '' (r • (U '' s)) := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨r • U x,⟨U x,mem_image_of_mem U hx,rfl⟩,rfl⟩
    · rintro ⟨y,⟨w,⟨x,hx,rfl⟩,rfl⟩,rfl⟩
      exact ⟨x,hx,rfl⟩
  rw [h,IsometryEquiv.hausdorffMeasure_image,Measure.hausdorffMeasure_smul₀ zero_le_one hr.ne',
    NNReal.rpow_one]
  change (‖r‖₊:ℝ≥0∞)*Measure.hausdorffMeasure (X:=Plane) 1 (U '' s)=_
  rw [show (‖r‖₊:ℝ≥0∞)=ENNReal.ofReal r by rw [ENNReal.ofReal];congr 1;apply NNReal.eq;simpa [Real.norm_eq_abs,abs_of_pos hr] using (Real.coe_toNNReal r hr.le).symm]
  congr 1
  exact U.toIsometryEquiv.hausdorffMeasure_image 1 s

theorem steklov_measure_image_restrict {e : Plane≃ₜ Plane} {μ : Measure Plane} {c : ℝ≥0∞} {s : Set Plane}
    (hs : MeasurableSet s) (h : ∀ t,MeasurableSet t→μ (e '' t)=c*μ t) :
    μ.restrict (e '' s)=c • Measure.map e (μ.restrict s) := by
  ext t ht
  rw [Measure.restrict_apply ht,Measure.smul_apply,Measure.map_apply e.continuous.measurable ht,
    Measure.restrict_apply (e.continuous.measurable ht)]
  have H : t∩e '' s=e '' (e ⁻¹' t ∩ s) := by
    ext z;constructor
    · rintro ⟨hz,⟨x,hx,rfl⟩⟩;exact ⟨x,⟨hz,hx⟩,rfl⟩
    · rintro ⟨x,⟨hx,hsx⟩,rfl⟩;exact ⟨hx,mem_image_of_mem e hsx⟩
  rw [H,h _ ((e.continuous.measurable ht).inter hs)]
  rfl

#print axioms steklov_affine_volume_image
#print axioms steklov_affine_Hausdorff_image
#print axioms steklov_measure_image_restrict
end SharpSteklov
