import IwaniecActualLowerIntegrals

/-! Exact scale invariance of the inner cutoff collar, stronger than
the bounded-error estimate: the original exponent p(α−1)=−2 cancels
the two-dimensional radial Jacobian exactly. The outer collar is
independent of the inner cutoff once 2ε≤1. -/
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open MeasureTheory Filter Set Topology Real
open scoped ENNReal RealInnerProductSpace BigOperators Interval
namespace IwaniecMartin

def actualLowerInnerProfile (p s : ℝ) : ℝ :=
  Real.smoothTransition (s-1)*s^(actualLowerAlpha p-1)
def actualLowerInnerProfileD (p s : ℝ) : ℝ :=
  deriv Real.smoothTransition (s-1)*s^(actualLowerAlpha p-1)+
    Real.smoothTransition (s-1)*((actualLowerAlpha p-1)*s^(actualLowerAlpha p-2))

def actualLowerInnerPlus (p s : ℝ) : ℝ := |s*actualLowerInnerProfileD p s|^p
def actualLowerInnerMinus (p s : ℝ) : ℝ := |2*actualLowerInnerProfile p s+s*actualLowerInnerProfileD p s|^p

theorem actual_lower_inner_scale (ε p s : ℝ) (hε : 0<ε) (hε2 : 2*ε≤1)
    (hs : s∈Icc (1:ℝ) 2) :
    actualLowerG ε p (ε*s)=ε^(actualLowerAlpha p-1)*actualLowerInnerProfile p s ∧
    (ε*s)*actualLowerDG ε p (ε*s)=ε^(actualLowerAlpha p-1)*(s*actualLowerInnerProfileD p s) := by
  have hs0 : 0<s := zero_lt_one.trans_le hs.1
  have hR : ε*s≤1 := (mul_le_mul_of_nonneg_left hs.2 hε.le).trans (by linarith only [hε2])
  obtain ⟨ho,hod⟩ := actual_lower_outer_one (ε*s) hR
  have he : (ε*s-ε)/ε=s-1 := by field_simp [hε.ne']
  have hi : actualLowerInner ε (ε*s)=Real.smoothTransition (s-1) := by unfold actualLowerInner; rw [he]
  have hid : actualLowerInnerD ε (ε*s)=deriv Real.smoothTransition (s-1)/ε := by unfold actualLowerInnerD; rw [he]
  constructor
  · rw [actualLowerG,hi,ho,mul_one,Real.mul_rpow hε.le hs0.le]
    unfold actualLowerInnerProfile
    ring
  · rw [actualLowerDG,hi,hid,ho,hod]
    simp only [mul_one,mul_zero,add_zero,Real.mul_rpow hε.le hs0.le]
    unfold actualLowerInnerProfileD
    have hpow : ε^(actualLowerAlpha p-2)=ε^(actualLowerAlpha p-1)/ε := by
      rw [show actualLowerAlpha p-2=(actualLowerAlpha p-1)-1 by ring,Real.rpow_sub_one hε.ne']
    rw [hpow]
    field_simp [hε.ne'] <;> ring

theorem actual_lower_inner_power_scale (ε p s : ℝ) (hε : 0<ε) (hε2 : 2*ε≤1) (hp : 2<p)
    (hs : s∈Icc (1:ℝ) 2) :
    actualLowerSumPower ε p (ε*s)=(ε^2)⁻¹*actualLowerInnerPlus p s ∧
    actualLowerDiffPower ε p (ε*s)=(ε^2)⁻¹*actualLowerInnerMinus p s := by
  obtain ⟨hg,hd⟩ := actual_lower_inner_scale ε p s hε hε2 hs
  let α := actualLowerAlpha p
  have hExp : (ε^(α-1))^p=(ε^2)⁻¹ := by
    rw [←Real.rpow_mul hε.le]
    have he : (α-1)*p= -2 := by unfold α actualLowerAlpha; field_simp [show p≠0 by linarith]; ring
    rw [he,Real.rpow_neg hε.le,Real.rpow_two]
  constructor
  · rw [actualLowerSumPower,hd,abs_mul,abs_of_nonneg (Real.rpow_nonneg hε.le _),
      Real.mul_rpow (Real.rpow_nonneg hε.le _) (abs_nonneg _),hExp]
    rfl
  · rw [actualLowerDiffPower,hg,hd]
    change |2*(ε^(α-1)*actualLowerInnerProfile p s)+ε^(α-1)*(s*actualLowerInnerProfileD p s)|^p=_
    rw [show 2*(ε^(α-1)*actualLowerInnerProfile p s)+ε^(α-1)*(s*actualLowerInnerProfileD p s)=
      ε^(α-1)*(2*actualLowerInnerProfile p s+s*actualLowerInnerProfileD p s) by ring,
      abs_mul,abs_of_nonneg (Real.rpow_nonneg hε.le _),Real.mul_rpow (Real.rpow_nonneg hε.le _) (abs_nonneg _),hExp]
    rfl

theorem actual_lower_inner_collar_integrals (ε p : ℝ) (hε : 0<ε) (hε2 : 2*ε≤1) (hp : 2<p) :
    ((∫ r in ε..2*ε,r*actualLowerSumPower ε p r)=∫ s in (1:ℝ)..2,s*actualLowerInnerPlus p s) ∧
    ((∫ r in ε..2*ε,r*actualLowerDiffPower ε p r)=∫ s in (1:ℝ)..2,s*actualLowerInnerMinus p s) := by
  have helper (f g : ℝ→ℝ) (h : ∀ s∈Icc (1:ℝ) 2,f (ε*s)=(ε^2)⁻¹*g s) :
      (∫ r in ε..2*ε,r*f r)=∫ s in (1:ℝ)..2,s*g s := by
    have hScale := intervalIntegral.integral_comp_mul_left (a:=(1:ℝ)) (b:=2) (c:=ε)
      (fun r=>r*f r) hε.ne'
    rw [mul_one,mul_comm ε 2,smul_eq_mul] at hScale
    have he : (∫ s in (1:ℝ)..2,ε*s*f (ε*s))=∫ s in (1:ℝ)..2,ε⁻¹*(s*g s) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le (by norm_num : (1:ℝ)≤2)] at hs
      change ε*s*f (ε*s)=ε⁻¹*(s*g s)
      rw [h s hs]
      field_simp [hε.ne']
    rw [he,intervalIntegral.integral_const_mul] at hScale
    exact (mul_left_cancel₀ (inv_ne_zero hε.ne') hScale).symm
  exact ⟨helper _ _ (fun s hs=>(actual_lower_inner_power_scale ε p s hε hε2 hp hs).1),
    helper _ _ (fun s hs=>(actual_lower_inner_power_scale ε p s hε hε2 hp hs).2)⟩

def actualLowerOuterProfile (p r : ℝ) : ℝ := actualLowerOuter r*r^(actualLowerAlpha p-1)
def actualLowerOuterProfileD (p r : ℝ) : ℝ :=
  actualLowerOuterD r*r^(actualLowerAlpha p-1)+actualLowerOuter r*((actualLowerAlpha p-1)*r^(actualLowerAlpha p-2))

theorem actual_lower_outer_collar_integrals (ε p : ℝ) (hε : 0<ε) (hε2 : 2*ε≤1) :
    ((∫ r in (1:ℝ)..2,r*actualLowerSumPower ε p r)=
      ∫ r in (1:ℝ)..2,r*|r*actualLowerOuterProfileD p r|^p) ∧
    ((∫ r in (1:ℝ)..2,r*actualLowerDiffPower ε p r)=
      ∫ r in (1:ℝ)..2,r*|2*actualLowerOuterProfile p r+r*actualLowerOuterProfileD p r|^p) := by
  have h (r : ℝ) (hr : r∈uIcc (1:ℝ) 2) :
      actualLowerG ε p r=actualLowerOuterProfile p r ∧ actualLowerDG ε p r=actualLowerOuterProfileD p r := by
    rw [uIcc_of_le (by norm_num : (1:ℝ)≤2)] at hr
    obtain ⟨hi,hid⟩ := actual_lower_inner_one ε r hε (hε2.trans hr.1)
    simp [actualLowerG,actualLowerDG,hi,hid,actualLowerOuterProfile,actualLowerOuterProfileD]
  constructor
  · apply intervalIntegral.integral_congr
    intro r hr
    change r*actualLowerSumPower ε p r=r*|r*actualLowerOuterProfileD p r|^p
    rw [actualLowerSumPower,(h r hr).2]
  · apply intervalIntegral.integral_congr
    intro r hr
    change r*actualLowerDiffPower ε p r=r*|2*actualLowerOuterProfile p r+r*actualLowerOuterProfileD p r|^p
    rw [actualLowerDiffPower,(h r hr).1,(h r hr).2]

#print axioms IwaniecMartin.actual_lower_inner_scale
#print axioms IwaniecMartin.actual_lower_inner_power_scale
#print axioms IwaniecMartin.actual_lower_inner_collar_integrals
#print axioms IwaniecMartin.actual_lower_outer_collar_integrals
end IwaniecMartin
