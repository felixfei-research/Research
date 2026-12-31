import SteklovActualSpectrum
import SteklovSmoothNormLink
noncomputable section
open Set Filter MeasureTheory
open scoped InnerProductSpace Topology
namespace SharpSteklov
set_option maxHeartbeats 3000000
def steklovSmoothFunctions : Submodule ℝ (Plane→ℝ) where
  carrier:={f | ContDiff ℝ 1 f}
  zero_mem':=by change ContDiff ℝ 1 (0:Plane→ℝ);exact contDiff_const
  add_mem':=by
    intro f g hf hg
    change ContDiff ℝ 1 f at hf
    change ContDiff ℝ 1 g at hg
    exact hf.add hg
  smul_mem':=by
    intro c f hf
    change ContDiff ℝ 1 f at hf
    exact hf.const_smul c

def steklovSmoothH1Map (K : DiameterAlignedBody) : steklovSmoothFunctions→ₗ[ℝ] steklovH1 K where
  toFun f:=⟨steklovSmoothJet K f.val f.property,
    Submodule.le_topologicalClosure _ ⟨f.val,f.property,rfl⟩⟩
  map_add' f g:=Subtype.ext (steklov_smooth_jet_add K f.val g.val f.property g.property)
  map_smul' c f:=Subtype.ext (steklov_smooth_jet_smul K c f.val f.property)

def steklovSmoothEnergyMap (K : DiameterAlignedBody) : steklovSmoothFunctions→ₗ[ℝ] steklovEnergySpace K :=
  (steklovEnergyEquiv K).toLinearEquiv.toLinearMap.comp (steklovSmoothH1Map K)

def steklovSmoothActualEnergy (Ω : Set Plane) (f : Plane→ℝ) : ℝ :=
  ∫ z in interior Ω,steklovSmoothGradientSq f z

def steklovSmoothActualTrace (Ω : Set Plane) (f : Plane→ℝ) : ℝ :=
  ∫ z in frontier Ω,(f z)^2 ∂Measure.hausdorffMeasure (X:=Plane) 1

theorem steklov_smooth_actual_energy_norm (K : DiameterAlignedBody) (f : steklovSmoothFunctions) :
    steklovSmoothActualEnergy K.carrier f.val =
    ‖steklovDxMap K (steklovSmoothH1Map K f).val‖^2+‖steklovDyMap K (steklovSmoothH1Map K f).val‖^2 := by
  change _=‖(steklov_bulk_cont_memLp K (steklov_partial_cont f.property 0)).toLp (steklovPartial 0 f.val)‖^2+
    ‖(steklov_bulk_cont_memLp K (steklov_partial_cont f.property 1)).toLp (steklovPartial 1 f.val)‖^2
  simp only [EndoConnected.endo_memLp_norm_sq]
  unfold steklovSmoothActualEnergy steklovSmoothGradientSq steklovPartial
  exact integral_add (memLp_two_iff_integrable_sq (steklov_partial_cont f.property 0).aestronglyMeasurable |>.1
    (steklov_bulk_cont_memLp K (steklov_partial_cont f.property 0)))
    (memLp_two_iff_integrable_sq (steklov_partial_cont f.property 1).aestronglyMeasurable |>.1
    (steklov_bulk_cont_memLp K (steklov_partial_cont f.property 1)))

theorem steklov_smooth_actual_trace_norm (K : DiameterAlignedBody) (f : steklovSmoothFunctions) :
    steklovSmoothActualTrace K.carrier f.val=‖steklovEnergyTrace K (steklovSmoothEnergyMap K f)‖^2 := by
  change _=‖steklovEnergyTrace K (steklovEnergyEquiv K (steklovSmoothH1Map K f))‖^2
  rw [steklov_energy_trace_actual]
  have hf : ContDiff ℝ 1 f.val:=f.property
  change _=‖(steklov_trace_cont_memLp K hf.continuous).toLp f.val‖^2
  exact (EndoConnected.endo_memLp_norm_sq _).symm

theorem steklov_smooth_actual_norm_sum (K : DiameterAlignedBody) (f : steklovSmoothFunctions) :
    ‖steklovSmoothEnergyMap K f‖^2=
      steklovSmoothActualEnergy K.carrier f.val+steklovSmoothActualTrace K.carrier f.val := by
  rw [steklov_smooth_actual_energy_norm,steklov_smooth_actual_trace_norm]
  change ‖steklovEnergyMap K (steklovSmoothH1Map K f).val‖^2=_
  rw [steklov_energy_norm_sq]
  change _=_+‖steklovEnergyTrace K (steklovEnergyEquiv K (steklovSmoothH1Map K f))‖^2
  rw [steklov_energy_trace_actual]
#print axioms steklov_smooth_actual_norm_sum
end SharpSteklov
