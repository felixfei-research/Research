import ChasmanActualBoundaryBessel
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Add

namespace ChasmanFreePlate
noncomputable section
open Filter
open scoped BigOperators Topology
set_option maxHeartbeats 1000000

def actualDelta {d:ℕ} (i j:Fin d):ℝ := if i=j then 1 else 0
def actualRadialCoordinate {d:ℕ} (x:Fin d→ℝ) (j:Fin d) (t:ℝ):Fin d→ℝ :=
  fun i=>x i+actualDelta i j*t

def actualRadius {d:ℕ} (x:Fin d→ℝ):ℝ := Real.sqrt (∑ i,(x i)^2)
def actualUnit {d:ℕ} (x:Fin d→ℝ) (i:Fin d):ℝ := x i/actualRadius x

lemma actual_radial_coordinate_zero {d:ℕ} (x:Fin d→ℝ) (j:Fin d) :
    actualRadialCoordinate x j 0=x:=by funext i;simp [actualRadialCoordinate]

lemma actual_unit_radius_norm {d:ℕ} (x:Fin d→ℝ) (hr:0<actualRadius x) :
    ∑ i,(actualUnit x i)^2=1 := by
  have H:actualRadius x^2=∑ i,(x i)^2:=Real.sq_sqrt (Finset.sum_nonneg fun _ _=>sq_nonneg _)
  unfold actualUnit
  simp_rw [div_pow]
  rw [←Finset.sum_div,←H,div_self (pow_ne_zero _ hr.ne')]

lemma actual_coordinate_deriv {d:ℕ} (x:Fin d→ℝ) (i j:Fin d) :
    HasDerivAt (fun t=>actualRadialCoordinate x j t i) (actualDelta i j) 0 := by
  simpa only [actualRadialCoordinate,mul_one] using
    ((hasDerivAt_id (0:ℝ)).const_mul (actualDelta i j)).const_add (x i)

lemma actual_radius_sq_coordinate_deriv {d:ℕ} (x:Fin d→ℝ) (j:Fin d) :
    HasDerivAt (fun t:ℝ=>∑ i,(actualRadialCoordinate x j t i)^2) (2*x j) 0 := by
  have H(i:Fin d):HasDerivAt (fun t=>actualRadialCoordinate x j t i^2)
      (2*x i*actualDelta i j) 0 := by
    simpa [actual_radial_coordinate_zero] using (actual_coordinate_deriv x i j).pow 2
  have Hsum:=HasDerivAt.sum (u:=Finset.univ) (fun i _=>H i)
  have E:(∑ i,2*x i*actualDelta i j)=2*x j:=by
    simp [actualDelta,mul_ite]
  rw [E] at Hsum
  have Hfun:(∑ i:Fin d, fun t:ℝ=>actualRadialCoordinate x j t i^2)=(fun t=>∑ i,actualRadialCoordinate x j t i^2):=by
    funext t
    simp [Finset.sum_apply]
  rw [Hfun] at Hsum
  exact Hsum

theorem actual_radius_coordinate_deriv {d:ℕ} (x:Fin d→ℝ) (j:Fin d)
    (hr:0<actualRadius x) :
    HasDerivAt (fun t=>actualRadius (actualRadialCoordinate x j t)) (actualUnit x j) 0 := by
  have hS:0<∑ i,(x i)^2:=by
    have H:actualRadius x^2=∑ i,(x i)^2:=Real.sq_sqrt (Finset.sum_nonneg fun _ _=>sq_nonneg _)
    rw [←H];positivity
  have H:HasDerivAt (fun y:ℝ=>Real.sqrt y) (1/(2*actualRadius x))
      (∑ i,(actualRadialCoordinate x j 0 i)^2):=by
    rw [actual_radial_coordinate_zero,actualRadius]
    exact Real.hasDerivAt_sqrt hS.ne'
  have h:=H.comp 0 (actual_radius_sq_coordinate_deriv x j)
  convert h using 1
  · unfold actualUnit;field_simp [hr.ne'] <;> ring

theorem actual_unit_coordinate_deriv {d:ℕ} (x:Fin d→ℝ) (i j:Fin d)
    (hr:0<actualRadius x) :
    HasDerivAt (fun t=>actualUnit (actualRadialCoordinate x j t) i)
      ((actualDelta i j-actualUnit x i*actualUnit x j)/actualRadius x) 0 := by
  have H:= (actual_coordinate_deriv x i j).div (actual_radius_coordinate_deriv x j hr)
    (by rw [actual_radial_coordinate_zero];exact hr.ne')
  convert H using 1
  · simp only [actual_radial_coordinate_zero,actualUnit]
    field_simp [hr.ne']
    <;> ring

def actualRadialTrial {d:ℕ} (ρ:ℝ→ℝ) (x:Fin d→ℝ) (i:Fin d):ℝ :=
  ρ (actualRadius x)*actualUnit x i

def actualTrialGradient {d:ℕ} (ρ A:ℝ→ℝ) (x:Fin d→ℝ) (i j:Fin d):ℝ :=
  let B:=ρ (actualRadius x)/actualRadius x
  B*actualDelta i j+(A (actualRadius x)-B)*actualUnit x i*actualUnit x j

def actualTrialQ {d:ℕ} (ρ A:ℝ→ℝ) (x:Fin d→ℝ):ℝ :=
  (ρ (actualRadius x)/actualRadius x-A (actualRadius x))/actualRadius x

def actualTrialHessian {d:ℕ} (ρ A P:ℝ→ℝ) (x:Fin d→ℝ) (i j k:Fin d):ℝ :=
  let e:=actualUnit x
  let q:=actualTrialQ ρ A x
  (P (actualRadius x)+3*q)*e i*e j*e k-
    q*(actualDelta i j*e k+actualDelta i k*e j+actualDelta j k*e i)

/-- Literal derivative of rho(r)x_i/r along the j-th coordinate. -/
theorem actual_trial_first_derivative {d:ℕ} (ρ A:ℝ→ℝ) (x:Fin d→ℝ) (i j:Fin d)
    (hr:0<actualRadius x) (hρ:HasDerivAt ρ (A (actualRadius x)) (actualRadius x)):
    HasDerivAt (fun t=>actualRadialTrial ρ (actualRadialCoordinate x j t) i)
      (actualTrialGradient ρ A x i j) 0 := by
  have hρ' : HasDerivAt ρ (A (actualRadius x)) (actualRadius (actualRadialCoordinate x j 0)):=by
    rw [actual_radial_coordinate_zero];exact hρ
  have H:=(hρ'.comp 0 (actual_radius_coordinate_deriv x j hr)).mul (actual_unit_coordinate_deriv x i j hr)
  convert H using 1
  · simp only [Function.comp_apply,actual_radial_coordinate_zero,actualTrialGradient]
    field_simp [hr.ne']
    <;> ring

lemma actual_trial_B_derivative {d:ℕ} (ρ A:ℝ→ℝ) (x:Fin d→ℝ) (k:Fin d)
    (hr:0<actualRadius x) (hρ:HasDerivAt ρ (A (actualRadius x)) (actualRadius x)):
    HasDerivAt (fun t=>ρ (actualRadius (actualRadialCoordinate x k t))/actualRadius (actualRadialCoordinate x k t))
      (-actualTrialQ ρ A x*actualUnit x k) 0 := by
  have hρ' : HasDerivAt ρ (A (actualRadius x)) (actualRadius (actualRadialCoordinate x k 0)):=by
    rw [actual_radial_coordinate_zero];exact hρ
  have H:=(hρ'.comp 0 (actual_radius_coordinate_deriv x k hr)).div
    (actual_radius_coordinate_deriv x k hr) (by rw [actual_radial_coordinate_zero];exact hr.ne')
  convert H using 1
  · simp only [Function.comp_apply,actual_radial_coordinate_zero,actualTrialQ]
    field_simp [hr.ne']
    <;> ring

/-- Differentiate the actual first-derivative formula along coordinate k;
this is the physical Hessian jet away from the center. -/
theorem actual_trial_second_derivative {d:ℕ} (ρ A P:ℝ→ℝ) (x:Fin d→ℝ) (i j k:Fin d)
    (hr:0<actualRadius x)
    (hρ:HasDerivAt ρ (A (actualRadius x)) (actualRadius x))
    (hA:HasDerivAt A (P (actualRadius x)) (actualRadius x)):
    HasDerivAt (fun t=>actualTrialGradient ρ A (actualRadialCoordinate x k t) i j)
      (actualTrialHessian ρ A P x i j k) 0 := by
  have hA':HasDerivAt A (P (actualRadius x)) (actualRadius (actualRadialCoordinate x k 0)):=by
    rw [actual_radial_coordinate_zero];exact hA
  have hB:=actual_trial_B_derivative ρ A x k hr hρ
  have hAe:=hA'.comp 0 (actual_radius_coordinate_deriv x k hr)
  have hU:= (actual_unit_coordinate_deriv x i k hr).mul (actual_unit_coordinate_deriv x j k hr)
  have H:=(hB.mul_const (actualDelta i j)).add ((hAe.sub hB).mul hU)
  convert H using 1
  · funext t
    simp [actualTrialGradient]
    <;> ring
  · simp only [Pi.mul_apply,Pi.sub_apply,Function.comp_apply,actual_radial_coordinate_zero,actualTrialHessian,actualTrialQ]
    field_simp [hr.ne']
    <;> ring

#print axioms actual_unit_radius_norm
#print axioms actual_radius_coordinate_deriv
#print axioms actual_unit_coordinate_deriv
#print axioms actual_trial_first_derivative
#print axioms actual_trial_second_derivative
end
end ChasmanFreePlate
