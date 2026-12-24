import IwaniecActualHodgePotentialUpper
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Literal Euclidean planar radial measure: the exact annulus
integral of r⁻² is 2π log(b/a), by the actual polar change of variables,
with the cut ray removed only on a null set by Mathlib. -/
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open MeasureTheory Filter Set Topology Real
open scoped ENNReal RealInnerProductSpace BigOperators Interval
namespace IwaniecMartin

def actualPlanarRadius (x : ℝ×ℝ) : ℝ := Real.sqrt (x.1^2+x.2^2)

def actualPlanarAnnulus (a b : ℝ) : Set (ℝ×ℝ) := actualPlanarRadius ⁻¹' Ioc a b

theorem actual_planar_radius_continuous : Continuous actualPlanarRadius := by
  unfold actualPlanarRadius
  fun_prop

theorem actual_planar_radius_polar (r θ : ℝ) (hr : 0≤r) :
    actualPlanarRadius (r*Real.cos θ,r*Real.sin θ)=r := by
  unfold actualPlanarRadius
  have hh : (r*Real.cos θ)^2+(r*Real.sin θ)^2=r^2 := by
    calc
      _ = r^2*((Real.cos θ)^2+(Real.sin θ)^2) := by ring
      _ = _ := by rw [Real.cos_sq_add_sin_sq,mul_one]
  rw [hh,Real.sqrt_sq hr]

theorem actual_planar_annulus_radial_integral (a b : ℝ) (ha : 0<a) (hab : a≤b) :
    (∫ x in actualPlanarAnnulus a b,((actualPlanarRadius x)^2)⁻¹)=2*Real.pi*Real.log (b/a) := by
  let f : ℝ×ℝ→ℝ := (actualPlanarAnnulus a b).indicator (fun x=>((actualPlanarRadius x)^2)⁻¹)
  have hm : MeasurableSet (actualPlanarAnnulus a b) := actual_planar_radius_continuous.measurable measurableSet_Ioc
  rw [←integral_indicator hm]
  change (∫ x,f x)=_
  rw [←integral_comp_polarCoord_symm f,polarCoord_target]
  have he : (∫ x in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,x.1 • f (polarCoord.symm x))=
      ∫ x in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,(Ioc a b).indicator (fun r=>r⁻¹) x.1 * (1:ℝ) := by
    apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro x hx
    have hr : 0<x.1 := hx.1
    change x.1 • f (polarCoord.symm x)=(Ioc a b).indicator (fun r=>r⁻¹) x.1*(1:ℝ)
    rw [polarCoord_symm_apply]
    unfold f actualPlanarAnnulus
    by_cases h : x.1∈Ioc a b
    · rw [Set.indicator_of_mem (show (x.1*Real.cos x.2,x.1*Real.sin x.2)∈
         actualPlanarRadius ⁻¹' Ioc a b from by
          change actualPlanarRadius _∈Ioc a b
          rwa [actual_planar_radius_polar _ _ hr.le]),Set.indicator_of_mem h,
        actual_planar_radius_polar _ _ hr.le,smul_eq_mul,mul_one]
      field_simp [hr.ne']
    · rw [Set.indicator_of_notMem (show (x.1*Real.cos x.2,x.1*Real.sin x.2)∉
         actualPlanarRadius ⁻¹' Ioc a b from by
          change actualPlanarRadius _∉Ioc a b
          rwa [actual_planar_radius_polar _ _ hr.le]),Set.indicator_of_notMem h,smul_zero,zero_mul]
  rw [he]
  change (∫ x, (Ioc a b).indicator (fun r=>r⁻¹) x.1*(1:ℝ) ∂((volume:Measure ℝ).prod volume).restrict (_ ×ˢ _))=_
  rw [←Measure.prod_restrict,integral_prod_mul ((Ioc a b).indicator (fun r=>r⁻¹)) (fun _ : ℝ=>(1:ℝ)),integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset (show Ioc a b⊆Ioi 0 from fun _ h=>ha.trans h.1)]
  have h0 : (0:ℝ)∉uIcc a b := by
    rw [uIcc_of_le hab]
    intro h
    linarith only [ha,h.1]
  have hi := integral_inv h0
  rw [intervalIntegral.integral_of_le hab] at hi
  rw [hi,integral_const,measureReal_def,Measure.restrict_apply_univ,Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith [Real.pi_pos]),smul_eq_mul]
  ring

#print axioms IwaniecMartin.actual_planar_radius_polar
#print axioms IwaniecMartin.actual_planar_annulus_radial_integral
end IwaniecMartin
