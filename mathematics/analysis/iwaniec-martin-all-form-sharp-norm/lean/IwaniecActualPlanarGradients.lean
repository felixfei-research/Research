import IwaniecActualPlanarAnnulus

/-! Coordinate formulas for the real planar lower witnesses:
u(x)=g(r)x₁, v(x)=g(r)x₂; X=du and Y=*₂dv. Their actual squared
Euclidean norms give |X+Y|=|r g′| and |X−Y|=|2g+r g′|. -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open MeasureTheory Filter Set Topology Real
open scoped ENNReal RealInnerProductSpace BigOperators Interval
namespace IwaniecMartin

def actualPlanarU (g : ℝ→ℝ) (x : ℝ×ℝ) : ℝ := g (actualPlanarRadius x)*x.1

def actualPlanarV (g : ℝ→ℝ) (x : ℝ×ℝ) : ℝ := g (actualPlanarRadius x)*x.2

def actualPlanarX (g dg : ℝ→ℝ) (x : ℝ×ℝ) : ℝ×ℝ :=
  let r := actualPlanarRadius x
  (g r+dg r*x.1^2/r,dg r*x.1*x.2/r)

def actualPlanarY (g dg : ℝ→ℝ) (x : ℝ×ℝ) : ℝ×ℝ :=
  let r := actualPlanarRadius x
  (-g r-dg r*x.2^2/r,dg r*x.1*x.2/r)

theorem actual_planar_radius_sq (x : ℝ×ℝ) : (actualPlanarRadius x)^2=x.1^2+x.2^2 :=
  Real.sq_sqrt (by positivity)

theorem actual_planar_radius_directional (x h : ℝ×ℝ) (hr : 0<actualPlanarRadius x) :
    HasDerivAt (fun t : ℝ=>actualPlanarRadius (x+t • h))
      ((x.1*h.1+x.2*h.2)/actualPlanarRadius x) 0 := by
  have h1 : HasDerivAt (fun t : ℝ=>x.1+t*h.1) h.1 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const h.1).const_add x.1
  have h2 : HasDerivAt (fun t : ℝ=>x.2+t*h.2) h.2 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const h.2).const_add x.2
  have hs := (h1.pow 2).add (h2.pow 2)
  have hpos : 0<x.1^2+x.2^2 := by rw [←actual_planar_radius_sq]; positivity
  have h' := hs.sqrt (by simpa [Pi.add_apply,Pi.pow_apply] using hpos.ne')
  have he : (2*(x.1+0*h.1)^(2-1)*h.1 + 2*(x.2+0*h.2)^(2-1)*h.2)/
      (2*√((x.1+0*h.1)^2+(x.2+0*h.2)^2))=(x.1*h.1+x.2*h.2)/actualPlanarRadius x := by
    simp only [zero_mul,add_zero,Nat.reduceSub,pow_one,actualPlanarRadius]
    ring
  convert h' using 1
  simpa only [Nat.cast_ofNat,Pi.add_apply,Pi.pow_apply] using he.symm

theorem actual_planar_U_directional (g dg : ℝ→ℝ) (x h : ℝ×ℝ)
    (hr : 0<actualPlanarRadius x) (hg : HasDerivAt g (dg (actualPlanarRadius x)) (actualPlanarRadius x)) :
    HasDerivAt (fun t : ℝ=>actualPlanarU g (x+t • h))
      ((actualPlanarX g dg x).1*h.1+(actualPlanarX g dg x).2*h.2) 0 := by
  have hg' : HasDerivAt g (dg (actualPlanarRadius x)) (actualPlanarRadius (x+(0:ℝ) • h)) := by
    simpa only [zero_smul,add_zero] using hg
  have h1 := hg'.comp 0 (actual_planar_radius_directional x h hr)
  have h2 : HasDerivAt (fun t : ℝ=>x.1+t*h.1) h.1 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const h.1).const_add x.1
  have hh := h1.mul h2
  convert hh using 1
  simp only [actualPlanarX,zero_mul,add_zero,zero_smul,Function.comp_apply]
  ring

theorem actual_planar_V_directional (g dg : ℝ→ℝ) (x h : ℝ×ℝ)
    (hr : 0<actualPlanarRadius x) (hg : HasDerivAt g (dg (actualPlanarRadius x)) (actualPlanarRadius x)) :
    HasDerivAt (fun t : ℝ=>actualPlanarV g (x+t • h))
      ((actualPlanarY g dg x).2*h.1-(actualPlanarY g dg x).1*h.2) 0 := by
  have hg' : HasDerivAt g (dg (actualPlanarRadius x)) (actualPlanarRadius (x+(0:ℝ) • h)) := by
    simpa only [zero_smul,add_zero] using hg
  have h1 := hg'.comp 0 (actual_planar_radius_directional x h hr)
  have h2 : HasDerivAt (fun t : ℝ=>x.2+t*h.2) h.2 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const h.2).const_add x.2
  have hh := h1.mul h2
  convert hh using 1
  simp only [actualPlanarY,zero_mul,add_zero,zero_smul,Function.comp_apply]
  ring

theorem actual_planar_sum_radius (g dg : ℝ→ℝ) (x : ℝ×ℝ) (hr : 0<actualPlanarRadius x) :
    actualPlanarRadius (actualPlanarX g dg x+actualPlanarY g dg x)=
      |actualPlanarRadius x*dg (actualPlanarRadius x)| := by
  let r := actualPlanarRadius x
  have hr2 : r^2=x.1^2+x.2^2 := actual_planar_radius_sq x
  have hr' : r≠0 := hr.ne'
  change √((g r+dg r*x.1^2/r+(-g r-dg r*x.2^2/r))^2+
    (dg r*x.1*x.2/r+dg r*x.1*x.2/r)^2)=|r*dg r|
  rw [←Real.sqrt_sq_eq_abs]
  congr 1
  have hh : (g r+dg r*x.1^2/r+(-g r-dg r*x.2^2/r))^2+
    (dg r*x.1*x.2/r+dg r*x.1*x.2/r)^2=
      (dg r)^2*(x.1^2+x.2^2)^2/r^2 := by ring
  rw [hh,←hr2]
  field_simp [hr']

theorem actual_planar_difference_radius (g dg : ℝ→ℝ) (x : ℝ×ℝ) (hr : 0<actualPlanarRadius x) :
    actualPlanarRadius (actualPlanarX g dg x-actualPlanarY g dg x)=
      |2*g (actualPlanarRadius x)+actualPlanarRadius x*dg (actualPlanarRadius x)| := by
  let r := actualPlanarRadius x
  have hr2 : r^2=x.1^2+x.2^2 := actual_planar_radius_sq x
  have hr' : r≠0 := hr.ne'
  change √((g r+dg r*x.1^2/r-(-g r-dg r*x.2^2/r))^2+
    (dg r*x.1*x.2/r-dg r*x.1*x.2/r)^2)=|2*g r+r*dg r|
  have he : g r+dg r*x.1^2/r-(-g r-dg r*x.2^2/r)=2*g r+r*dg r := by
    calc
      _ = 2*g r+dg r*(x.1^2+x.2^2)/r := by ring
      _ = _ := by rw [←hr2]; field_simp [hr']
  rw [he,sub_self,zero_pow (by norm_num : (2:ℕ)≠0),add_zero,Real.sqrt_sq_eq_abs]

#print axioms IwaniecMartin.actual_planar_radius_directional
#print axioms IwaniecMartin.actual_planar_U_directional
#print axioms IwaniecMartin.actual_planar_V_directional
#print axioms IwaniecMartin.actual_planar_sum_radius
#print axioms IwaniecMartin.actual_planar_difference_radius
end IwaniecMartin
