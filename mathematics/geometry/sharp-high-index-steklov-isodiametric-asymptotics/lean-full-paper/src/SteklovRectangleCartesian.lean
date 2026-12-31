import SteklovAffinePhysicalForms
import SteklovRectangleSeries
noncomputable section
open Set Filter MeasureTheory
open scoped InnerProductSpace Topology
namespace SharpSteklov
open EndoConnected
set_option maxHeartbeats 3000000

def steklovCartesianCLM : ℝ×ℝ→L[ℝ]Plane :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single (0:Fin 2) (1:ℝ))+
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single (1:Fin 2) (1:ℝ))

theorem steklov_cartesian_apply (z : ℝ×ℝ) : steklovCartesianCLM z=planeCart z.1 z.2 := by
  rw [steklov_cart_basis];rfl

def steklovCartesianHomeo : (ℝ×ℝ)≃ₜ Plane where
  toEquiv:=euclideanCoordinates.symm.toEquiv
  continuous_toFun:=by
    change Continuous (fun z : ℝ×ℝ=>planeCart z.1 z.2)
    simpa only [←steklov_cartesian_apply] using steklovCartesianCLM.continuous
  continuous_invFun:=euclideanCoordinates_lipschitz.continuous

theorem steklov_cartesian_homeo_apply (z : ℝ×ℝ) : steklovCartesianHomeo z=planeCart z.1 z.2 := rfl

def steklovPhysicalRect (a b : ℝ) : Set Plane :=
  steklovCartesianHomeo '' (Icc 0 a ×ˢ Icc 0 b)

theorem steklov_cartesian_rect_energy {a b : ℝ} {f : Plane→ℝ} (hf : ContDiff ℝ 1 f) :
    steklovSmoothActualEnergy (steklovPhysicalRect a b) f=
    steklovRectEnergy a b (f ∘ steklovCartesianCLM) := by
  have H (z : ℝ×ℝ) : steklovSmoothGradientSq f (steklovCartesianCLM z)=
      (fderiv ℝ (f ∘ steklovCartesianCLM) z (1,0))^2+
      (fderiv ℝ (f ∘ steklovCartesianCLM) z (0,1))^2 := by
    have hD:=((hf.differentiable (by norm_num)).differentiableAt (x:=steklovCartesianCLM z)).hasFDerivAt.comp z steklovCartesianCLM.hasFDerivAt
    rw [hD.fderiv]
    unfold steklovSmoothGradientSq
    change _=(fderiv ℝ f (steklovCartesianCLM z) (steklovCartesianCLM (1,0)))^2+
      (fderiv ℝ f (steklovCartesianCLM z) (steklovCartesianCLM (0,1)))^2
    simp [steklovCartesianCLM]
  unfold steklovSmoothActualEnergy steklovPhysicalRect
  rw [←steklovCartesianHomeo.image_interior,interior_prod_eq,interior_Icc,interior_Icc]
  have hP : MeasurePreserving steklovCartesianHomeo := euclideanCoordinates_volumePreserving.symm
  have hM : MeasurableEmbedding steklovCartesianHomeo := steklovCartesianHomeo.toMeasurableEquiv.measurableEmbedding
  rw [hP.setIntegral_image_emb hM (steklovSmoothGradientSq f) (Ioo 0 a ×ˢ Ioo 0 b)]
  rw [Measure.volume_eq_prod,←Measure.prod_restrict,restrict_Ioo_eq_restrict_Icc,restrict_Ioo_eq_restrict_Icc]
  simp_rw [steklov_cartesian_homeo_apply,←steklov_cartesian_apply]
  change (∫ z,steklovSmoothGradientSq f (steklovCartesianCLM z) ∂endoRectVolume a b)=_
  unfold steklovRectEnergy
  simp_rw [H]

theorem steklov_cartesian_rect_pull_smooth {f : Plane→ℝ} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (f ∘ steklovCartesianCLM) := hf.comp steklovCartesianCLM.contDiff
#print axioms steklov_cartesian_rect_energy
end SharpSteklov
