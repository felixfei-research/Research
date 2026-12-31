import SteklovAffineMeasure
import SteklovSmoothFunctionPlane
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal
namespace SharpSteklov
set_option maxHeartbeats 3000000

theorem steklov_affine_physical_energy {r : ℝ} (hr : 0<r) (U : Plane≃ₗᵢ[ℝ]Plane) (b : Plane)
    (Ω : Set Plane) {f : Plane→ℝ} (hf : ContDiff ℝ 1 f) :
    steklovSmoothActualEnergy (steklovAffineHomeo r hr.ne' U b '' Ω) f=
    steklovSmoothActualEnergy Ω (f ∘ steklovAffineSim r U b) := by
  let F:=steklovAffineHomeo r hr.ne' U b
  have HM := steklov_measure_image_restrict (e:=F) (μ:=volume) (c:=ENNReal.ofReal (r^2))
    (s:=interior Ω) isOpen_interior.measurableSet (fun s hs=>steklov_affine_volume_image hr U b s hs)
  unfold steklovSmoothActualEnergy
  rw [←F.image_interior,HM,integral_smul_measure,ENNReal.toReal_ofReal (sq_nonneg r)]
  have hF : MeasurableEmbedding F:=F.toMeasurableEquiv.measurableEmbedding
  rw [hF.integral_map]
  change r^2*(∫ z in interior Ω,steklovSmoothGradientSq f (steklovAffineSim r U b z))=_
  simp_rw [steklov_affine_sim_gradient r U b hf]
  rw [integral_const_mul]

theorem steklov_affine_physical_trace {r : ℝ} (hr : 0<r) (U : Plane≃ₗᵢ[ℝ]Plane) (b : Plane)
    (Ω : Set Plane) (f : Plane→ℝ) :
    steklovSmoothActualTrace (steklovAffineHomeo r hr.ne' U b '' Ω) f=
    r*steklovSmoothActualTrace Ω (f ∘ steklovAffineSim r U b) := by
  let F:=steklovAffineHomeo r hr.ne' U b
  have HM := steklov_measure_image_restrict (e:=F) (μ:=Measure.hausdorffMeasure (X:=Plane) 1)
    (c:=ENNReal.ofReal r) (s:=frontier Ω) isClosed_frontier.measurableSet
    (fun s _=>steklov_affine_Hausdorff_image hr U b s)
  unfold steklovSmoothActualTrace
  rw [←F.image_frontier,HM,integral_smul_measure,ENNReal.toReal_ofReal hr.le]
  have hF : MeasurableEmbedding F:=F.toMeasurableEquiv.measurableEmbedding
  rw [hF.integral_map]
  rfl

def steklovSmoothAffinePull (r : ℝ) (U : Plane≃ₗᵢ[ℝ]Plane) (b : Plane) :
    steklovSmoothFunctions→ₗ[ℝ]steklovSmoothFunctions where
  toFun f:=⟨f.val ∘ steklovAffineSim r U b,
    (show ContDiff ℝ 1 f.val from f.property).comp (steklov_affine_sim_smooth r U b)⟩
  map_add' f g:=rfl
  map_smul' c f:=rfl

theorem steklov_affine_inverse (r : ℝ) (hr : r≠0) (U : Plane≃ₗᵢ[ℝ]Plane) (b z : Plane) :
    (steklovAffineHomeo r hr U b).symm z = steklovAffineSim r⁻¹ U.symm (-(r⁻¹ • U.symm b)) z := by
  apply (steklovAffineHomeo r hr U b).injective
  rw [Homeomorph.apply_symm_apply]
  change z=r • U (r⁻¹ • U.symm z-(r⁻¹ • U.symm b))+b
  simp only [map_sub,map_smul,LinearIsometryEquiv.apply_symm_apply,smul_sub,smul_smul,mul_inv_cancel₀ hr,one_smul]
  abel

#print axioms steklov_affine_physical_energy
#print axioms steklov_affine_physical_trace
#print axioms steklov_affine_inverse
end SharpSteklov
