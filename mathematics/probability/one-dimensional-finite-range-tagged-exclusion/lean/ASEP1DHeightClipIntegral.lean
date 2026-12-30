import ASEP1DHeightBoxPathRepresentation
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
namespace ASEP1D
noncomputable section
def heightClipSlope (x:ℝ):ℝ:=if 0<x∧x≤1 then 1 else 0
theorem heightClipSlope_measurable : Measurable heightClipSlope := by
  unfold heightClipSlope
  apply Measurable.ite
  · exact measurableSet_Ioc (a:=0) (b:=1)
  · exact measurable_const
  · exact measurable_const
theorem heightClip_integral_le (a b:ℝ) (h:a≤b):
    (∫x in a..b,heightClipSlope x)=heightClip b-heightClip a:=by
  rw [intervalIntegral.integral_of_le h]
  have he:heightClipSlope=(Set.Ioc (0:ℝ) 1).indicator (fun _=>1):=by
    funext x
    simp [heightClipSlope,Set.indicator]
  rw [he,integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,Set.Ioc_inter_Ioc,setIntegral_const,Measure.real,Real.volume_Ioc]
  rw [ENNReal.toReal_ofReal',smul_eq_mul,mul_one]
  unfold heightClip
  simp only [min_def,max_def]
  split_ifs <;> linarith
theorem heightClip_integral (a b:ℝ):
    (∫x in a..b,heightClipSlope x)=heightClip b-heightClip a:=by
  rcases le_total a b with h|h
  · exact heightClip_integral_le a b h
  · rw [intervalIntegral.integral_symm,heightClip_integral_le b a h]
    ring
theorem heightClip_affineIntegral (a b c d:ℝ):
    (∫x in a..b,c*heightClipSlope (d+c*x))=heightClip (d+c*b)-heightClip (d+c*a):=by
  by_cases hc:c=0
  · simp [hc]
  · rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_add_mul _ hc d,heightClip_integral]
    simp only [smul_eq_mul]
    field_simp
#print axioms heightClipSlope_measurable
#print axioms heightClip_integral
#print axioms heightClip_affineIntegral
end
end ASEP1D
