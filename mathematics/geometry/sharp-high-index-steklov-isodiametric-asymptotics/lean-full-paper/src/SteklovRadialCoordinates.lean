import SteklovDiameterSlices
import SteklovRadialMeasureInverse

noncomputable section
open Set Metric
open scoped NNReal Pointwise Topology
namespace SharpSteklov

/-- One of the four edges of the square of direction vectors. -/
def steklovSquareDir (i : Fin 4) (t : ℝ) : Plane :=
  if i=0 then planeCart 1 t else if i=1 then planeCart (-1) t
  else if i=2 then planeCart t 1 else planeCart t (-1)

theorem steklov_squareDir_nonzero (i : Fin 4) (t : ℝ) :
    steklovSquareDir i t ≠ 0 := by
  intro H
  fin_cases i
  · change steklovSquareDir (0:Fin 4) t=0 at H
    have h:=congrArg euclideanX H
    norm_num [steklovSquareDir,planeCart_x,euclideanX,planeCart] at h
  · change steklovSquareDir (1:Fin 4) t=0 at H
    have h:=congrArg euclideanX H
    norm_num [steklovSquareDir,planeCart_x,euclideanX,planeCart] at h
  · change steklovSquareDir (2:Fin 4) t=0 at H
    simp only [steklovSquareDir,show (2:Fin 4)≠0 by decide,show (2:Fin 4)≠1 by decide,if_false,if_true] at H
    have h:=congrArg euclideanY H
    norm_num [steklovSquareDir,planeCart_y,euclideanY,planeCart] at h
  · change steklovSquareDir (3:Fin 4) t=0 at H
    simp only [steklovSquareDir,show (3:Fin 4)≠0 by decide,show (3:Fin 4)≠1 by decide,show (3:Fin 4)≠2 by decide,if_false] at H
    have h:=congrArg euclideanY H
    norm_num [steklovSquareDir,planeCart_y,euclideanY,planeCart] at h

def steklovRadialRadius (K : DiameterAlignedBody) (c : Plane) (i : Fin 4)
    (t : ℝ) : ℝ := (steklovGauge K.carrier c (steklovSquareDir i t))⁻¹

def steklovRadialChart (K : DiameterAlignedBody) (c : Plane) (i : Fin 4)
    (t : ℝ) : Plane := c+steklovRadialRadius K c i t • steklovSquareDir i t

theorem steklov_radial_radius_pos (K : DiameterAlignedBody) {c : Plane}
    (hc : c ∈ interior K.carrier) (i : Fin 4) (t : ℝ) :
    0 < steklovRadialRadius K c i t :=
  inv_pos.mpr (steklov_gauge_pos K.compact hc (steklov_squareDir_nonzero i t))

theorem steklov_radial_chart_mem (K : DiameterAlignedBody) {c : Plane}
    (hc : c ∈ interior K.carrier) (i : Fin 4) (t : ℝ) :
    steklovRadialChart K c i t ∈ frontier K.carrier :=
  steklov_gauge_radial_mem K.convex K.compact hc (steklov_squareDir_nonzero i t)

theorem steklov_radial_inside (K : DiameterAlignedBody) {c : Plane}
    (hc : c ∈ interior K.carrier) (i : Fin 4) (t s : ℝ)
    (hs : 0≤s) (hs' : s<steklovRadialRadius K c i t) :
    c + s • steklovSquareDir i t ∈ interior K.carrier := by
  apply (steklov_gauge_interior K.convex hc).1
  have hp := steklov_gauge_pos K.compact hc (steklov_squareDir_nonzero i t)
  change s < (steklovGauge K.carrier c (steklovSquareDir i t))⁻¹ at hs'
  have h := (lt_div_iff₀ hp).1 (show s<1/steklovGauge K.carrier c (steklovSquareDir i t) from by simpa only [one_div] using hs')
  unfold steklovGauge
  rw [gauge_smul_of_nonneg hs,smul_eq_mul]
  exact h

#print axioms steklov_squareDir_nonzero
#print axioms steklov_radial_radius_pos
#print axioms steklov_radial_chart_mem
#print axioms steklov_radial_inside
end SharpSteklov
