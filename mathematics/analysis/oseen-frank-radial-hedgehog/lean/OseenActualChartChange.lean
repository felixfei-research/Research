import OseenActualPhysicalPolar
import Mathlib.MeasureTheory.Function.Jacobian
open Real Set MeasureTheory
noncomputable section
namespace OseenRecovery

def chartMap (x:Vec3) : Vec3 := chart (x 0) (x 1) (x 2)
def chartRow (x:Vec3) (i:Fin 3) : Vec3→L[ℝ]ℝ :=
  (-Real.exp (-(x 0))*eR (x 1) (x 2) i) • ContinuousLinearMap.proj 0 +
    (Real.exp (-(x 0))*eθ (x 1) (x 2) i) • ContinuousLinearMap.proj 1 +
    (Real.exp (-(x 0))*Real.sin (x 1)*eφ (x 2) i) • ContinuousLinearMap.proj 2

def chartDerivative (x:Vec3) : Vec3→L[ℝ]Vec3 := ContinuousLinearMap.pi (chartRow x)

theorem chart_hasFDerivAt (x : Vec3) : HasFDerivAt chartMap (chartDerivative x) x := by
  apply hasFDerivAt_pi.mpr
  intro i
  have h0 : HasFDerivAt (fun y:Vec3=>y 0) (ContinuousLinearMap.proj 0) x :=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3=>ℝ) 0).hasFDerivAt
  have h1 : HasFDerivAt (fun y:Vec3=>y 1) (ContinuousLinearMap.proj 1) x :=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3=>ℝ) 1).hasFDerivAt
  have h2 : HasFDerivAt (fun y:Vec3=>y 2) (ContinuousLinearMap.proj 2) x :=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3=>ℝ) 2).hasFDerivAt
  fin_cases i
  · convert ((h0.neg.exp.mul h1.sin).mul h2.cos) using 1 <;> ext y <;> simp [chartMap,chart,chartRow,eR,eθ,eφ,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply] <;> ring
  · convert ((h0.neg.exp.mul h1.sin).mul h2.sin) using 1 <;> ext y <;> simp [chartMap,chart,chartRow,eR,eθ,eφ,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply] <;> ring
  · convert (h0.neg.exp.mul h1.cos) using 1 <;> ext y <;> simp [chartMap,chart,chartRow,eR,eθ,eφ,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply] <;> ring

theorem chartMatrixEntry (x:Vec3) (i j:Fin 3) :
    (LinearMap.toMatrix (Pi.basisFun ℝ (Fin 3)) (Pi.basisFun ℝ (Fin 3)) (chartDerivative x).toLinearMap) i j =
      (if j=0 then -Real.exp (-(x 0))*eR (x 1) (x 2) i else if j=1 then
        Real.exp (-(x 0))*eθ (x 1) (x 2) i else Real.exp (-(x 0))*Real.sin (x 1)*eφ (x 2) i) := by
  rw [LinearMap.toMatrix_apply]
  simp [Pi.basisFun_apply,chartDerivative,chartRow]
  fin_cases j <;> simp [Pi.single_apply]

theorem chartDerivativeDet (x:Vec3) :
    (chartDerivative x).det=-(Real.exp (-(x 0)))^3*Real.sin (x 1) := by
  unfold ContinuousLinearMap.det
  rw [←LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 3)),Matrix.det_fin_three]
  simp only [chartMatrixEntry]
  simp only [show (1:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide, if_false, if_true, ↓reduceIte]
  have h := chartJacobian (x 0) (x 1) (x 2)
  unfold triple at h
  nlinarith only [h]

def chartDomain : Set Vec3 := {x | 0<x 0 ∧ 0<x 1 ∧ x 1<Real.pi ∧ 0<x 2 ∧ x 2<2*Real.pi}

theorem chartDomain_measurable : MeasurableSet chartDomain := by
  unfold chartDomain
  exact (measurableSet_lt measurable_const (measurable_pi_apply 0)).inter
    ((measurableSet_lt measurable_const (measurable_pi_apply 1)).inter
      ((measurableSet_lt (measurable_pi_apply 1) measurable_const).inter
        ((measurableSet_lt measurable_const (measurable_pi_apply 2)).inter
          (measurableSet_lt (measurable_pi_apply 2) measurable_const))))

theorem chartMapRadius (x:Vec3) : vdot (chartMap x) (chartMap x) = (Real.exp (-(x 0)))^2 := by
  have h := (sphericalFrame (x 1) (x 2)).1
  unfold chartMap chart
  calc
    _ = (Real.exp (-(x 0)))^2*vdot (eR (x 1) (x 2)) (eR (x 1) (x 2)) := by unfold vdot; ring
    _ = _ := by rw [h,mul_one]

theorem cosSin_unique_period (φ ψ:ℝ) (hφ0:0<φ) (hφ1:φ<2*Real.pi)
    (hψ0:0<ψ) (hψ1:ψ<2*Real.pi) (hc:Real.cos φ=Real.cos ψ) (hs:Real.sin φ=Real.sin ψ) : φ=ψ := by
  have h : Real.cos (φ-ψ)=1 := by rw [Real.cos_sub,hc,hs]; nlinarith only [Real.sin_sq_add_cos_sq ψ]
  obtain ⟨n,hn⟩ := (Real.cos_eq_one_iff _).mp h
  have hp : 0<2*Real.pi := by positivity
  have hnlo : (-1:ℝ)<(n:ℝ) := by
    apply (lt_of_mul_lt_mul_right _ hp.le)
    nlinarith only [hn,hφ0,hψ1]
  have hnhi : (n:ℝ)<1 := by
    apply (lt_of_mul_lt_mul_right _ hp.le)
    nlinarith only [hn,hφ1,hψ0]
  have hnlo' : (-1:ℤ)<n := by exact_mod_cast hnlo
  have hnhi' : n<(1:ℤ) := by exact_mod_cast hnhi
  have hn0 : n=0 := by omega
  rw [hn0] at hn; norm_num at hn; linarith

theorem chartMap_injOn : InjOn chartMap chartDomain := by
  intro x hx y hy hxy
  rcases hx with ⟨hx0,hx1,hx2,hx3,hx4⟩
  rcases hy with ⟨hy0,hy1,hy2,hy3,hy4⟩
  have hR := congrArg (fun u=>vdot u u) hxy
  change vdot (chartMap x) (chartMap x)=vdot (chartMap y) (chartMap y) at hR
  rw [chartMapRadius,chartMapRadius] at hR
  have hr : Real.exp (-(x 0))=Real.exp (-(y 0)) := by
    have hpos1:=Real.exp_pos (-(x 0));have hpos2:=Real.exp_pos (-(y 0))
    nlinarith only [hR,hpos1,hpos2]
  have ht : x 0=y 0 := neg_inj.mp (Real.exp_injective hr)
  have hframe : eR (x 1) (x 2)=eR (y 1) (y 2) := by
    funext i
    have h := congrFun hxy i
    simp only [chartMap,chart,ht] at h
    exact (mul_right_inj' (Real.exp_pos (-(y 0))).ne').mp h
  have hcos := congrFun hframe 2
  simp [eR] at hcos
  have hθ : x 1=y 1 := Real.strictAntiOn_cos.injOn ⟨hx1.le,hx2.le⟩ ⟨hy1.le,hy2.le⟩ hcos
  have h1 := congrFun hframe 0
  have h2 := congrFun hframe 1
  simp [eR,hθ] at h1 h2
  have hspos : 0<Real.sin (y 1) := Real.sin_pos_of_pos_of_lt_pi hy1 hy2
  have hc : Real.cos (x 2)=Real.cos (y 2) := h1.resolve_right hspos.ne'
  have hs : Real.sin (x 2)=Real.sin (y 2) := h2.resolve_right hspos.ne'
  have hφ := cosSin_unique_period (x 2) (y 2) hx3 hx4 hy3 hy4 hc hs
  funext i; fin_cases i <;> assumption

-- Exact Haar-volume change of variables on the injective spherical chart.
theorem chartChangeOfVariables (g:Vec3→ℝ) :
    (∫ x in chartMap '' chartDomain,g x)=
      ∫ x in chartDomain,(Real.exp (-(x 0)))^3*Real.sin (x 1)*g (chartMap x) := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume chartDomain_measurable
    (fun x _=>(chart_hasFDerivAt x).hasFDerivWithinAt) chartMap_injOn]
  apply setIntegral_congr_fun chartDomain_measurable
  intro x hx
  rcases hx with ⟨ht,hθ,hθ',hφ,hφ'⟩
  have hsin : 0≤Real.sin (x 1) := (Real.sin_pos_of_pos_of_lt_pi hθ hθ').le
  change |(chartDerivative x).det| • g (chartMap x) = _
  rw [chartDerivativeDet,neg_mul,abs_neg,abs_of_nonneg (mul_nonneg (by positivity) hsin),smul_eq_mul]

#print axioms chart_hasFDerivAt
#print axioms chartDerivativeDet
#print axioms chartMap_injOn
#print axioms chartChangeOfVariables
end OseenRecovery
