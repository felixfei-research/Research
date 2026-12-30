import ASEP1DHeightClipIntegral
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
namespace ASEP1D
noncomputable section
def heightClipFloorSlope (x:ℝ):ℝ:=if 0≤x∧x<1 then 1 else 0
theorem heightClipFloorSlope_measurable : Measurable heightClipFloorSlope := by
  unfold heightClipFloorSlope
  exact Measurable.ite measurableSet_Ico measurable_const measurable_const
theorem heightClipFloorSlope_ae : heightClipFloorSlope =ᵐ[(volume:Measure ℝ)] heightClipSlope := by
  have h0:∀ᵐx∂(volume:Measure ℝ),x≠0:=by rw [ae_iff];simpa using (measure_singleton (μ:=volume) (0:ℝ))
  have h1:∀ᵐx∂(volume:Measure ℝ),x≠1:=by rw [ae_iff];simpa using (measure_singleton (μ:=volume) (1:ℝ))
  filter_upwards [h0,h1] with x hx hx'
  unfold heightClipFloorSlope heightClipSlope
  have h:(0≤x∧x<1)↔(0<x∧x≤1):=by
    constructor
    · intro h; exact ⟨lt_of_le_of_ne h.1 (Ne.symm hx),h.2.le⟩
    · intro h; exact ⟨h.1.le,lt_of_le_of_ne h.2 hx'⟩
  simp only [h]
theorem heightClipFloorSlope_integral (a b:ℝ):
    (∫x in a..b,heightClipFloorSlope x)=heightClip b-heightClip a:=by
  rw [←heightClip_integral a b]
  exact intervalIntegral.integral_congr_ae (heightClipFloorSlope_ae.mono fun _ h _=>h)
theorem heightClipFloorSlope_affineIntegral (a b c d:ℝ):
    (∫x in a..b,c*heightClipFloorSlope (d+c*x))=heightClip (d+c*b)-heightClip (d+c*a):=by
  by_cases hc:c=0
  · simp [hc]
  · rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_add_mul _ hc d,heightClipFloorSlope_integral]
    simp only [smul_eq_mul]
    field_simp
theorem heightClipFloorSlope_floor (y:ℝ) (k:ℤ):
    heightClipFloorSlope (y-k)=if k=⌊y⌋ then 1 else 0 := by
  unfold heightClipFloorSlope
  have h:0≤y-(k:ℝ)∧y-k<1↔k=⌊y⌋:=by
    rw [eq_comm,Int.floor_eq_iff]
    constructor <;> intro H <;> constructor <;> linarith [H.1,H.2]
  simp only [h]
def heightBoxTimeSlope (N:ℕ) (y c:ℝ) (k:ℤ):ℝ:=
  c*(heightClipFloorSlope (y+N-k)-heightClipFloorSlope (y-k))/N
theorem heightBoxTimeSlope_floor (N:ℕ) (y c:ℝ) (k:ℤ):
    heightBoxTimeSlope N y c k=c*((if k=⌊y⌋+(N:ℤ) then 1 else 0)-(if k=⌊y⌋ then 1 else 0))/N:=by
  unfold heightBoxTimeSlope
  rw [heightClipFloorSlope_floor,heightClipFloorSlope_floor]
  simp
#print axioms heightClipFloorSlope_affineIntegral
#print axioms heightClipFloorSlope_floor
#print axioms heightBoxTimeSlope_floor
end
end ASEP1D
