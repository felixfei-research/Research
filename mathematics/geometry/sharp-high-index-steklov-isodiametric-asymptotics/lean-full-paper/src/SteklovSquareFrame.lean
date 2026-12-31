import SteklovSquareChartInverse
import SteklovEuclideanWeakEnergy

noncomputable section
open Set Metric MeasureTheory
open scoped NNReal ENNReal Pointwise Topology
namespace SharpSteklov

def steklovNegFirst : (ℝ×ℝ) ≃ᵐ (ℝ×ℝ) :=
  (MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl ℝ)

theorem steklov_neg_first_preserving : MeasurePreserving steklovNegFirst := by
  rw [Measure.volume_eq_prod]
  exact (Measure.measurePreserving_neg (volume:Measure ℝ)).prod (MeasurePreserving.id volume)

def steklovFrameRect (i : Fin 4) : (ℝ×ℝ) ≃ᵐ (ℝ×ℝ) :=
  if i=0 then MeasurableEquiv.refl _ else if i=1 then steklovNegFirst
  else if i=2 then MeasurableEquiv.prodComm else steklovNegFirst.trans MeasurableEquiv.prodComm

theorem steklov_swap_preserving : MeasurePreserving (Prod.swap : ℝ×ℝ→ℝ×ℝ) := by
  rw [Measure.volume_eq_prod]
  exact Measure.measurePreserving_swap

theorem steklov_frame_rect_preserving (i : Fin 4) : MeasurePreserving (steklovFrameRect i) := by
  unfold steklovFrameRect
  split_ifs
  · exact MeasurePreserving.id _
  · exact steklov_neg_first_preserving
  · exact steklov_swap_preserving
  · exact steklov_swap_preserving.comp steklov_neg_first_preserving

def steklovSquareFrame (c : Plane) (i : Fin 4) : (ℝ×ℝ) ≃ᵐ Plane :=
  (steklovFrameRect i).trans (euclideanCoordinates.symm.trans (MeasurableEquiv.addLeft c))

theorem steklov_square_frame_preserving (c : Plane) (i : Fin 4) :
    MeasurePreserving (steklovSquareFrame c i) :=
  (measurePreserving_add_left volume c).comp
    (euclideanCoordinates_volumePreserving.symm.comp (steklov_frame_rect_preserving i))

theorem steklov_frame_radial (c : Plane) (i : Fin 4) (r t : ℝ) :
    steklovSquareFrame c i (r,r*t)=c+r • steklovSquareDir i t := by
  fin_cases i
  · change steklovSquareFrame c 0 (r,r*t)=c+r • steklovSquareDir 0 t
    rw [steklov_square_dir_zero,steklov_scale_cart,mul_one]
    rfl
  · change steklovSquareFrame c 1 (r,r*t)=c+r • steklovSquareDir 1 t
    rw [steklov_square_dir_one,steklov_scale_cart,mul_neg_one]
    rfl
  · change steklovSquareFrame c 2 (r,r*t)=c+r • steklovSquareDir 2 t
    rw [steklov_square_dir_two,steklov_scale_cart,mul_one]
    rfl
  · change steklovSquareFrame c 3 (r,r*t)=c+r • steklovSquareDir 3 t
    rw [steklov_square_dir_three,steklov_scale_cart,mul_neg_one]
    rfl

theorem steklov_radius_continuous (K : DiameterAlignedBody) {c : Plane}
    (hc : c∈interior K.carrier) (i : Fin 4) :
    Continuous (steklovRadialRadius K c i) := by
  obtain ⟨D,hD⟩:=steklov_gauge_lipschitz K.convex hc
  apply (hD.continuous.comp (steklov_square_direction_lip i).continuous).inv₀
  intro t
  exact (steklov_gauge_pos K.compact hc (steklov_squareDir_nonzero i t)).ne'

#print axioms steklov_square_frame_preserving
#print axioms steklov_frame_radial
#print axioms steklov_radius_continuous
end SharpSteklov
