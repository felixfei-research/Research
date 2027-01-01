import RobinThinReflection
import RobinSurfaceIntrinsic
noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace ContDiff
namespace RobinFull
set_option maxHeartbeats 1100000
def thinReflectionIso (k : ℕ) : Point (k+3)≃ₗᵢ[ℝ]Point (k+3) :=
  { (LinearEquiv.ofInvolutive (thinReflectionLinear k) (thin_reflection_involutive k)) with
    norm_map' := thin_reflection_norm k }
theorem thin_reflection_comp_norm (k : ℕ) (N : Point (k+3)→L[ℝ]ℝ) :
    ‖N.comp (thinReflectionCLM k)‖=‖N‖ := by
  apply le_antisymm
  · apply opNorm_le_bound _ (norm_nonneg _)
    intro z
    rw [comp_apply,←thin_reflection_norm k z]
    -- use exact norm of the reflected vector
    simpa only [thin_reflection_norm] using N.le_opNorm (thinReflectionCLM k z)
  · apply opNorm_le_bound _ (norm_nonneg _)
    intro z
    have H:=(N.comp (thinReflectionCLM k)).le_opNorm (thinReflectionCLM k z)
    change ‖N (thinPhysicalReflection k (thinPhysicalReflection k z))‖≤_ at H
    rw [thin_reflection_involutive,thin_reflection_norm] at H
    exact H
theorem thin_reflection_lineDeriv (k : ℕ) {φ : Point (k+3)→ℝ} (hφ : ContDiff ℝ ∞ φ) (x v : Point (k+3)) :
    lineDeriv ℝ (φ ∘ thinPhysicalReflection k) x (thinPhysicalReflection k v)=lineDeriv ℝ φ (thinPhysicalReflection k x) v := by
  let R:=thinReflectionCLM k
  have hF : ContDiff ℝ ∞ (φ ∘ R):=hφ.comp R.contDiff
  change lineDeriv ℝ (φ ∘ R) x (R v)=lineDeriv ℝ φ (R x) v
  rw [(hF.differentiable (by simp) x).lineDeriv_eq_fderiv,(hφ.differentiable (by simp) (R x)).lineDeriv_eq_fderiv]
  have H := ((hφ.differentiable (by simp) (R x)).hasFDerivAt.comp x R.hasFDerivAt).fderiv
  rw [H,comp_apply]
  change fderiv ℝ φ (R x) (thinPhysicalReflection k (thinPhysicalReflection k v))=_
  rw [thin_reflection_involutive]
theorem thin_reflection_surface (k : ℕ) {D ε : ℝ} (hD : 0<D) (hε : 0<ε) :
    MeasurePreserving (thinPhysicalReflection k) (surfaceMeasure (thinPhysicalCentered k D ε hD hε))
      (surfaceMeasure (thinPhysicalCentered k D ε hD hε)) := by
  let K:=thinPhysicalCentered k D ε hD hε
  let R:=thinPhysicalReflection k
  let T:=thinReflectionCLM k
  let σ:=surfaceMeasure K
  let μ:=Measure.map R σ
  let N:=fun y=> (outwardCovector K.region K.center (R y)).comp T
  have hR : Measurable R:=R.measurable
  letI : IsFiniteMeasure μ := MeasureTheory.Measure.isFiniteMeasure_map σ R
  have hm : Measurable N := ((ContinuousLinearMap.compL ℝ (Point (k+3)) (Point (k+3)) ℝ).flip T).continuous.measurable.comp
    ((outward_covector_measurable K.region K.center).comp hR)
  have hn : ∀ᵐ y ∂μ,‖N y‖=1 := by
    rw [ae_map_iff hR.aemeasurable (measurableSet_eq_fun hm.norm measurable_const)]
    filter_upwards [surface_covector_norm_one K.region K.inside] with x hx
    dsimp [N,T,R]
    rw [thin_reflection_comp_norm,thin_reflection_involutive]
    exact hx
  have hGreen : ∀ φ : Point (k+3)→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→
      ∀ v : Point (k+3),(∫ x in K.region.carrier,lineDeriv ℝ φ x v)=∫ x,φ x*N x v ∂μ := by
    intro φ hφ hC v
    have hG : Measurable (fun y=>φ y*N y v) := hφ.continuous.measurable.mul
      (((ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable).comp hm)
    rw [integral_map hR.aemeasurable hG.aestronglyMeasurable]
    have he (x : Point (k+3)) : φ (R x)*N (R x) v=(φ∘R) x*outwardCovector K.region K.center x (R v) := by
      dsimp [N,R,T]
      rw [thin_reflection_involutive]
      rfl
    simp_rw [he]
    have hφ' : ContDiff ℝ ∞ (φ∘R) := hφ.comp (thinReflectionCLM k).contDiff
    have hC' : HasCompactSupport (φ∘R) := hC.comp_homeomorph (thinReflectionIso k).toContinuousLinearEquiv.toHomeomorph
    rw [←smooth_surface_gauss_green K.region K.inside (by omega) (R v) hφ' hC']
    have hDer : (fun x=>lineDeriv ℝ (φ∘R) x (R v))=fun x=>lineDeriv ℝ φ (R x) v :=
      funext fun x=>thin_reflection_lineDeriv k hφ x v
    rw [hDer]
    exact ((thin_reflection_bulk k D ε hD hε).integral_comp' (fun x=>lineDeriv ℝ φ x v)).symm
  refine ⟨hR,?_⟩
  exact (radial_surface_intrinsic_unique K.region K.inside (by omega) μ N hm hn hGreen).symm
#print axioms thin_reflection_comp_norm
#print axioms thin_reflection_lineDeriv
#print axioms thin_reflection_surface
end RobinFull
