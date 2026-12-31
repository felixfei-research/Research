import SteklovSquareDirectionLip

noncomputable section
open Set Metric MeasureTheory
open scoped NNReal ENNReal Pointwise Topology
namespace SharpSteklov

def steklovSquareChartInv (c : Plane) (i : Fin 4) (z : Plane) : ℝ :=
  steklovSquareShort i (z-c)/steklovSquareLong i (z-c)

theorem steklov_chart_long (K : DiameterAlignedBody) (c : Plane) (i : Fin 4) (t : ℝ) :
    steklovSquareLong i (steklovRadialChart K c i t-c)=steklovRadialRadius K c i t := by
  unfold steklovRadialChart
  rw [add_sub_cancel_left,steklov_squareLong_dir]

theorem steklov_chart_short (K : DiameterAlignedBody) (c : Plane) (i : Fin 4) (t : ℝ) :
    steklovSquareShort i (steklovRadialChart K c i t-c)=steklovRadialRadius K c i t*t := by
  unfold steklovRadialChart
  rw [add_sub_cancel_left,steklov_squareShort_dir]

theorem steklov_square_chart_inv (K : DiameterAlignedBody) {c : Plane}
    (hc : c∈interior K.carrier) (i : Fin 4) (t : ℝ) :
    steklovSquareChartInv c i (steklovRadialChart K c i t)=t := by
  unfold steklovSquareChartInv
  rw [steklov_chart_long,steklov_chart_short,mul_div_cancel_left₀ _ (steklov_radial_radius_pos K hc i t).ne']

theorem steklov_square_chart_inverse_lip (K : DiameterAlignedBody) {c : Plane}
    (hc : c∈interior K.carrier) (i : Fin 4) :
    ∃ D : ℝ≥0,LipschitzOnWith D (steklovSquareChartInv c i)
      (steklovRadialChart K c i '' Icc (-1:ℝ) 1) := by
  obtain ⟨m,M,hm,hr⟩:=steklov_square_radius_bounds K hc i
  let D := (2/m).toNNReal
  refine ⟨D,LipschitzOnWith.of_dist_le_mul ?_⟩
  rintro z ⟨t,ht,rfl⟩ w ⟨s,hs,rfl⟩
  let γ:=steklovRadialChart K c i
  let r:=steklovRadialRadius K c i
  have hp : 0<r t:=hm.trans_le (hr t ht).1
  have hLong:= (steklov_squareLong_lip i).dist_le_mul (γ t-c) (γ s-c)
  have hShort:= (steklov_squareShort_lip i).dist_le_mul (γ t-c) (γ s-c)
  rw [steklov_chart_long,steklov_chart_long,dist_sub_right,NNReal.coe_one,one_mul,Real.dist_eq] at hLong
  rw [steklov_chart_short,steklov_chart_short,dist_sub_right,NNReal.coe_one,one_mul,Real.dist_eq] at hShort
  have hs1 : |s|≤1:=abs_le.mpr hs
  have hEq : r t*(t-s)= (r t*t-r s*s)-(r t-r s)*s := by ring
  have H : r t*|t-s|≤2*dist (γ t) (γ s) := by
    rw [←abs_of_pos hp,←abs_mul,hEq]
    calc
      _ ≤ |r t*t-r s*s|+|(r t-r s)*s| := abs_sub _ _
      _ ≤ dist (γ t) (γ s)+dist (γ t) (γ s)*1 := by
        rw [abs_mul]
        gcongr
      _ = _ := by ring
  rw [steklov_square_chart_inv K hc,steklov_square_chart_inv K hc,Real.dist_eq]
  change |t-s|≤(↑D:ℝ)*dist (γ t) (γ s)
  have hM : m*|t-s|≤2*dist (γ t) (γ s) :=
    (mul_le_mul_of_nonneg_right (hr t ht).1 (abs_nonneg _)).trans H
  have H' := (le_div_iff₀ hm).2 (by linarith only [hM] : |t-s| * m≤2*dist (γ t) (γ s))
  calc
    _ ≤ _ := H'
    _ = _ := by
      change 2*dist (γ t) (γ s)/m=(↑(2/m).toNNReal:ℝ)*dist (γ t) (γ s)
      rw [Real.coe_toNNReal _ (by positivity)]
      ring

theorem steklov_square_chart_measure_upper (K : DiameterAlignedBody) {c : Plane}
    (hc : c∈interior K.carrier) (i : Fin 4) :
    ∃ C : ℝ≥0, (Measure.hausdorffMeasure (X:=Plane) 1).restrict
        (steklovRadialChart K c i '' Icc (-1:ℝ) 1) ≤
      (C:ℝ≥0∞) • Measure.map (steklovRadialChart K c i) (volume.restrict (Icc (-1:ℝ) 1)) := by
  obtain ⟨C,hC⟩:=steklov_square_chart_lip K hc i
  exact ⟨C,steklov_chart_measure_dom isCompact_Icc hC⟩

theorem steklov_square_chart_measure_lower (K : DiameterAlignedBody) {c : Plane}
    (hc : c∈interior K.carrier) (i : Fin 4) :
    ∃ D : ℝ≥0, volume.restrict (Icc (-1:ℝ) 1) ≤ (D:ℝ≥0∞) •
      Measure.map (steklovSquareChartInv c i) ((Measure.hausdorffMeasure (X:=Plane) 1).restrict
        (steklovRadialChart K c i '' Icc (-1:ℝ) 1)) := by
  obtain ⟨C,hC⟩:=steklov_square_chart_lip K hc i
  obtain ⟨D,hD⟩:=steklov_square_chart_inverse_lip K hc i
  exact ⟨D,steklov_chart_inverse_measure_dom isCompact_Icc hC hD
    (fun t _=>steklov_square_chart_inv K hc i t)⟩

#print axioms steklov_square_chart_inv
#print axioms steklov_square_chart_inverse_lip
#print axioms steklov_square_chart_measure_upper
#print axioms steklov_square_chart_measure_lower
end SharpSteklov
