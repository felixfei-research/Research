import SteklovWeakH1Lift
noncomputable section
open Set Filter Metric MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace NNReal Topology ContDiff
namespace SharpSteklov
set_option maxHeartbeats 1000000
theorem steklov_weak_H1_lift (K : DiameterAlignedBody) {c : Plane}
    (hc : c∈interior K.carrier)
    (f g h : Plane→ℝ) (hf : MemLp f 2 (steklovInteriorVolume K))
    (hg : MemLp g 2 (steklovInteriorVolume K)) (hh : MemLp h 2 (steklovInteriorVolume K))
    (hw0 : SteklovWeakPartial (interior K.carrier) f g 0)
    (hw1 : SteklovWeakPartial (interior K.carrier) f h 1) :
    steklovTriple K (hf.toLp f) (hg.toLp g) (hh.toLp h) ∈ range (steklovH1Physical K) := by
  have hF:=steklov_dilation_allL2_strong K hc (hf.toLp f)
  have hG:=steklov_dilation_allL2_strong K hc (hg.toLp g)
  have hH:=steklov_dilation_allL2_strong K hc (hh.toLp h)
  have hG' := steklov_scale_tendsto.smul hG
  have hH' := steklov_scale_tendsto.smul hH
  simp only [one_smul] at hG' hH'
  apply (steklov_H1_physical_closed K).mem_of_tendsto (steklov_triple_tendsto K hF hG' hH')
  exact Eventually.of_forall (fun n=>steklov_weak_dilated_lift K hc (steklov_scale_pos n)
    (steklov_scale_lt_one n) f g h hf hg hh hw0 hw1)
#print axioms steklov_weak_H1_lift
end SharpSteklov
