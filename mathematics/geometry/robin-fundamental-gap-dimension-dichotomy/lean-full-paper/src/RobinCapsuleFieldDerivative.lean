import RobinCapsuleNormalAE
import RobinCapsuleTransversePolynomial
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal ContDiff BigOperators
namespace RobinFull
set_option maxHeartbeats 2200000
def capCoordinate {n:ℕ} (i:Fin n):Point n→L[ℝ]ℝ:=(ContinuousLinearMap.proj i).comp (PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin n=>ℝ)).toContinuousLinearMap
theorem cap_coordinate_apply {n:ℕ} (i:Fin n) (x:Point n):capCoordinate i x=x i:=rfl
def capRadialSq {n:ℕ} (S:Finset (Fin n)) (ε:ℝ) (x:Point n):ℝ:=∑ j∈S,(x j/ε)^2
def capDrift {n:ℕ} (S:Finset (Fin n)) (ε η:ℝ) (i:Fin n) (x:Point n):ℝ:=
  if i∈S then capsuleLogCoeff S.card η (capRadialSq S ε x)*x i/ε^2 else 0
def capLog {n:ℕ} (S:Finset (Fin n)) (ε η:ℝ) (x:Point n):ℝ:=capsuleLogRadial S.card η (capRadialSq S ε x)
theorem cap_radial_sq_smooth {n:ℕ} (S:Finset (Fin n)) (ε:ℝ):ContDiff ℝ ∞ (capRadialSq S ε):=by
  unfold capRadialSq
  apply ContDiff.sum
  intro j hj
  exact (((capCoordinate j).contDiff).div_const ε).pow 2
theorem cap_log_smooth {n:ℕ} (S:Finset (Fin n)) (ε η:ℝ):ContDiff ℝ ∞ (capLog S ε η):=by
  unfold capLog capsuleLogRadial
  have H:=cap_radial_sq_smooth S ε
  fun_prop
theorem cap_drift_smooth {n:ℕ} (S:Finset (Fin n)) (ε η:ℝ) (i:Fin n):ContDiff ℝ ∞ (capDrift S ε η i):=by
  unfold capDrift
  split_ifs
  · unfold capsuleLogCoeff
    have H:=cap_radial_sq_smooth S ε
    have hI:ContDiff ℝ ∞ (fun x:Point n=>x i):=(capCoordinate i).contDiff
    fun_prop
  · exact contDiff_const
theorem cap_radial_sq_fderiv {n:ℕ} (S:Finset (Fin n)) (ε:ℝ) (x:Point n):
    HasFDerivAt (capRadialSq S ε) (∑ j∈S,(2*x j/ε^2)•capCoordinate j) x := by
  unfold capRadialSq
  apply HasFDerivAt.fun_sum
  intro j hj
  have H:HasFDerivAt (fun z:Point n=>z j/ε) (ε⁻¹ • capCoordinate j) x:=by
    convert ((capCoordinate j).hasFDerivAt (x:=x)).const_mul ε⁻¹ using 1
    funext z
    simp [cap_coordinate_apply,div_eq_mul_inv,mul_comm]
  convert H.pow 2 using 1
  ext y
  simp [cap_coordinate_apply,smul_eq_mul]
  ring
theorem cap_radial_sq_partial {n:ℕ} (S:Finset (Fin n)) (ε:ℝ) (x:Point n) (i:Fin n):
    bulkPartial i (capRadialSq S ε) x=if i∈S then 2*x i/ε^2 else 0 := by
  unfold bulkPartial
  rw [(cap_radial_sq_fderiv S ε x).fderiv,ContinuousLinearMap.sum_apply]
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,cap_coordinate_apply,EuclideanSpace.single_apply,mul_ite,mul_one,mul_zero]
  simp [Finset.sum_ite_eq',eq_comm]
theorem cap_log_partial {n:ℕ} (S:Finset (Fin n)) {ε:ℝ} (hε:ε≠0) (η:ℝ) (x:Point n) (i:Fin n):
    bulkPartial i (capLog S ε η) x=capDrift S ε η i x := by
  have H:=(capsule_log_radial_deriv S.card η (capRadialSq S ε x)).comp_hasFDerivAt x (cap_radial_sq_fderiv S ε x)
  unfold bulkPartial capLog capDrift
  change (fderiv ℝ (capsuleLogRadial S.card η ∘ capRadialSq S ε) x) (EuclideanSpace.single i 1)=_
  rw [H.fderiv,ContinuousLinearMap.smul_apply,smul_eq_mul]
  have H':(∑ j∈S,(2*x j/ε^2) • capCoordinate j) (EuclideanSpace.single i 1)=if i∈S then 2*x i/ε^2 else 0:=by
    have H:=cap_radial_sq_partial S ε x i
    rwa [bulkPartial,(cap_radial_sq_fderiv S ε x).fderiv] at H
  rw [H']
  split_ifs <;> ring
theorem cap_drift_partial {n:ℕ} (S:Finset (Fin n)) {ε:ℝ} (hε:ε≠0) (η:ℝ) (x:Point n) (i:Fin n):
    bulkPartial i (capDrift S ε η i) x=if i∈S then
      capsuleLogCoeff S.card η (capRadialSq S ε x)/ε^2-2*η^2*(x i)^2/((S.card+2)*ε^4) else 0 := by
  classical
  unfold capDrift
  split_ifs with hi
  · have H:=(capsule_log_coeff_deriv S.card η (capRadialSq S ε x)).comp_hasFDerivAt x (cap_radial_sq_fderiv S ε x)
    have H':=(H.mul ((capCoordinate i).hasFDerivAt (x:=x))).const_mul (ε^2)⁻¹
    have Hfun:(fun z:Point n=>capsuleLogCoeff S.card η (capRadialSq S ε z)*z i/ε^2) = (fun z=> (ε^2)⁻¹ * ((capsuleLogCoeff S.card η ∘ capRadialSq S ε)*capCoordinate i) z):=by
      funext z
      simp [cap_coordinate_apply,div_eq_mul_inv,mul_comm]
    unfold bulkPartial
    rw [Hfun,H'.fderiv]
    simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,smul_eq_mul,cap_coordinate_apply,EuclideanSpace.single_apply,if_pos rfl]
    have H'':(∑ j∈S,(2*x j/ε^2) • capCoordinate j) (EuclideanSpace.single i 1)=2*x i/ε^2:=by
      have H:=cap_radial_sq_partial S ε x i
      rwa [bulkPartial,(cap_radial_sq_fderiv S ε x).fderiv,if_pos hi] at H
    rw [H'']
    have hm:(S.card:ℝ)+2≠0:=by positivity
    simp only [Function.comp_apply,if_true]
    field_simp;ring
  · simp [bulkPartial]
#print axioms cap_radial_sq_fderiv
#print axioms cap_radial_sq_partial
#print axioms cap_log_partial
#print axioms cap_drift_partial
end RobinFull
