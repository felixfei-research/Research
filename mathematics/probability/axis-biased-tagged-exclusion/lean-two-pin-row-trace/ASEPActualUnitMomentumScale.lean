import ASEPActualJointTranslationCoordinates
import Mathlib.Analysis.Fourier.AddCircleMulti
open Finset BigOperators ENNReal MeasureTheory Set Filter TopologicalSpace
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩

def unitToMomentum : UnitAddCircle≃ₜ MomentumCircle :=
  AddCircle.homeomorphAddCircle (1:ℝ) (2*Real.pi) (by norm_num) (by positivity)

theorem unitToMomentum_mk (x:ℝ):
    unitToMomentum (x:UnitAddCircle)=((x*(2*Real.pi)):MomentumCircle):=by
  unfold unitToMomentum
  rw [AddCircle.homeomorphAddCircle_apply_mk]
  norm_num

theorem unitHaar_eq_volume : (AddCircle.haarAddCircle:Measure UnitAddCircle)=volume:=by
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  simp

theorem actualUnitMomentumMeasurePreserving:
    MeasurePreserving unitToMomentum (volume:Measure UnitAddCircle) (AddCircle.haarAddCircle:Measure MomentumCircle):=by
  let e:=AddCircle.equivAddCircle (1:ℝ) (2*Real.pi) (by norm_num) (by positivity)
  have hc:Continuous e:=unitToMomentum.continuous
  have hprop:Tendsto e (cocompact UnitAddCircle) (cocompact MomentumCircle):=by rw [cocompact_eq_bot];exact tendsto_bot
  have hhaar:=Measure.isAddHaarMeasure_map (volume:Measure UnitAddCircle) e.toAddMonoidHom hc e.surjective hprop
  let μ:Measure MomentumCircle:=Measure.map unitToMomentum volume
  letI : μ.IsAddHaarMeasure:=hhaar
  letI : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by rw [←unitHaar_eq_volume];infer_instance
  letI : IsProbabilityMeasure μ:=Measure.isProbabilityMeasure_map unitToMomentum.measurable.aemeasurable
  refine ⟨unitToMomentum.measurable,?_⟩
  change μ=_
  have h:=Measure.addHaarMeasure_unique μ (⊤:PositiveCompacts MomentumCircle)
  simp only [PositiveCompacts.coe_top,measure_univ,one_smul] at h
  exact h

theorem unitToMomentum_fourier (m:ℤ) (x:UnitAddCircle):
    fourier m (unitToMomentum x)=fourier m x:=by
  induction x using QuotientAddGroup.induction_on with
  | H x =>
    rw [unitToMomentum_mk,fourier_coe_apply,fourier_coe_apply]
    congr 1
    push_cast
    field_simp

#print axioms actualUnitMomentumMeasurePreserving
#print axioms unitToMomentum_fourier
end
end ASEPTwoPin
