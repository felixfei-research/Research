import TFIMFullGap
namespace SignedTFIM
open Filter
open scoped Topology

noncomputable def squeezingRatio (η w : ℝ) :=
  (Real.sqrt η-Real.sqrt (η-w))/(Real.sqrt η+Real.sqrt (η-w))

theorem squeezingRatio_identities (η w : ℝ) (hη : 0 < η) (hw : 0 < w) (h : w < η) :
    let r := squeezingRatio η w
    let κ := Real.sqrt (η*(η-w))
    0 < r ∧ r < 1 ∧
      w/2*(r+r⁻¹) = 2*η-w ∧
      w*r = 2*η-w-2*κ := by
  let a := Real.sqrt η
  let b := Real.sqrt (η-w)
  let r := squeezingRatio η w
  let κ := Real.sqrt (η*(η-w))
  have ha : 0 < a := Real.sqrt_pos.2 hη
  have hb : 0 < b := Real.sqrt_pos.2 (sub_pos.mpr h)
  have hba : b < a := Real.sqrt_lt_sqrt (sub_nonneg.mpr h.le) (by linarith)
  have hA : a^2=η := Real.sq_sqrt hη.le
  have hB : b^2=η-w := Real.sq_sqrt (sub_nonneg.mpr h.le)
  have hab : (a+b)*(a-b)=w := by nlinarith
  have hplus : 0 < a+b := by linarith
  have hminus : 0 < a-b := sub_pos.mpr hba
  have hr : r=(a-b)/(a+b) := rfl
  have hκ : κ=a*b := Real.sqrt_mul hη.le (η-w)
  change 0 < r ∧ r<1 ∧ _ ∧ _
  refine ⟨by rw [hr]; exact div_pos hminus hplus, by rw [hr]; exact (div_lt_one hplus).2 (by linarith),?_⟩
  constructor
  · change w/2*(r+r⁻¹)=2*η-w
    rw [hr,inv_div]
    have eqA : w*((a-b)/(a+b))=(a-b)^2 := by
      rw [← hab]
      field_simp [hplus.ne']
    have eqB : w*((a+b)/(a-b))=(a+b)^2 := by
      rw [← hab]
      field_simp [hminus.ne']
    linarith [eqA,eqB,show (a-b)^2+(a+b)^2 = 2*(a^2+b^2) by ring]
  · change w*r = 2*η-w-2*κ
    rw [hr,hκ]
    conv_lhs => rw [← hab]
    have hEq : (a+b)*(a-b)*((a-b)/(a+b)) = (a-b)^2 := by field_simp [hplus.ne']
    rw [hEq]
    nlinarith

noncomputable def squeezedTrial (r : ℝ) (p : Bool) : ℕ → ℝ
  | 0 => 1
  | n+1 => r * Real.sqrt ((2*(n:ℝ)+(if p then 1 else 0)+1)*
        (2*(n:ℝ)+(if p then 1 else 0)+2))/(2*((n:ℝ)+1)) * squeezedTrial r p n

theorem squeezedTrial_positive (r : ℝ) (hr : 0 < r) (p : Bool) (k : ℕ) :
    0 < squeezedTrial r p k := by
  induction k with
  | zero => norm_num [squeezedTrial]
  | succ k hk =>
    rw [squeezedTrial]
    cases p <;> positivity

theorem squeezedTrial_sq_growth (r : ℝ) (p : Bool) (k : ℕ) :
    (squeezedTrial r p k)^2 ≤ (2*(k:ℝ)+1)*(r^2)^k := by
  induction k with
  | zero => norm_num [squeezedTrial]
  | succ k ih =>
    have h : 0 < ((k:ℝ)+1) := by positivity
    rw [squeezedTrial,mul_pow,div_pow,mul_pow,Real.sq_sqrt (by cases p <;> positivity),Nat.cast_succ,pow_succ]
    let A := (2*(k:ℝ)+(if p then 1 else 0)+1)*(2*(k:ℝ)+(if p then 1 else 0)+2)
    have hA : 0 ≤ A := by unfold A; cases p <;> positivity
    change (r^2*A)/(2*((k:ℝ)+1))^2 * (squeezedTrial r p k)^2 ≤ _
    calc
      _ ≤ (r^2*A)/(2*((k:ℝ)+1))^2 * ((2*(k:ℝ)+1)*(r^2)^k) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ _ := by
        have hh : A*(2*(k:ℝ)+1) ≤ (2*((k:ℝ)+1))^2*(2*((k:ℝ)+1)+1) := by
          unfold A
          cases p <;> simp <;> nlinarith [sq_nonneg (k:ℝ)]
        have hD : 0 < (2*((k:ℝ)+1))^2 := by positivity
        have hm : (A*(2*(k:ℝ)+1))/(2*((k:ℝ)+1))^2 ≤ 2*((k:ℝ)+1)+1 :=
          (div_le_iff₀ hD).2 (by simpa only [mul_comm] using hh)
        have hM := mul_le_mul_of_nonneg_right hm ((mul_nonneg (sq_nonneg r) (pow_nonneg (sq_nonneg r) k)))
        convert hM using 1 <;> ring

#print axioms squeezingRatio_identities
#print axioms squeezedTrial_sq_growth

def parityOffset (p : Bool) : ℝ := if p then 1 else 0

noncomputable def fockParityOff (w : ℝ) (p : Bool) (k : ℕ) : ℝ :=
  -(w/2)*Real.sqrt ((2*(k:ℝ)+parityOffset p+1)*(2*(k:ℝ)+parityOffset p+2))

noncomputable def fockParityDiag (η w : ℝ) (p : Bool) (k : ℕ) : ℝ :=
  (2*η-w)*(2*(k:ℝ)+parityOffset p)-w/2

theorem fockParityOff_forward (w r : ℝ) (p : Bool) (k : ℕ) :
    fockParityOff w p k*squeezedTrial r p (k+1) =
      -(w/2)*r*(2*(k:ℝ)+1+2*parityOffset p)*squeezedTrial r p k := by
  let A := (2*(k:ℝ)+parityOffset p+1)*(2*(k:ℝ)+parityOffset p+2)
  have hA : 0 ≤ A := by unfold A parityOffset; cases p <;> positivity
  have hEq : A = (2*((k:ℝ)+1))*(2*(k:ℝ)+1+2*parityOffset p) := by
    unfold A parityOffset
    cases p <;> dsimp <;> ring
  have hk : (2*((k:ℝ)+1)) ≠ 0 := by positivity
  rw [squeezedTrial]
  change -(w/2)*Real.sqrt A*(r*Real.sqrt A/(2*((k:ℝ)+1))*squeezedTrial r p k) = _
  calc
    _ = -(w/2)*r*((Real.sqrt A)^2/(2*((k:ℝ)+1)))*squeezedTrial r p k := by ring
    _ = _ := by rw [Real.sq_sqrt hA,hEq,mul_comm (2*((k:ℝ)+1)),mul_div_cancel_right₀ _ hk]

theorem fockParityOff_reverse (w r : ℝ) (hr : r ≠ 0) (p : Bool) (k : ℕ) :
    fockParityOff w p k*squeezedTrial r p k =
      -(w/2)*r⁻¹*(2*((k:ℝ)+1))*squeezedTrial r p (k+1) := by
  let A := (2*(k:ℝ)+parityOffset p+1)*(2*(k:ℝ)+parityOffset p+2)
  rw [squeezedTrial]
  change -(w/2)*Real.sqrt A*squeezedTrial r p k =
    -(w/2)*r⁻¹*(2*((k:ℝ)+1))*(r*Real.sqrt A/(2*((k:ℝ)+1))*squeezedTrial r p k)
  field_simp [hr,show (k:ℝ)+1 ≠ 0 by positivity]

theorem fockParity_exact_recurrence
    (η w : ℝ) (hη : 0 < η) (hw : 0 < w) (hwη : w < η)
    (p : Bool) (k : ℕ) :
    let r := squeezingRatio η w
    let u := squeezedTrial r p
    let e := (2*parityOffset p+1)*Real.sqrt (η*(η-w))-η
    fockParityDiag η w p k * u k + fockParityOff w p k * u (k+1) +
      (if k=0 then 0 else fockParityOff w p (k-1) * u (k-1)) = e * u k := by
  let r := squeezingRatio η w
  let κ := Real.sqrt (η*(η-w))
  let u := squeezedTrial r p
  let e := (2*parityOffset p+1)*κ-η
  obtain ⟨hr,hr1,hBalance,hDiff⟩ := squeezingRatio_identities η w hη hw hwη
  change 0 < r at hr
  change w/2*(r+r⁻¹)=2*η-w at hBalance
  change w*r=2*η-w-2*κ at hDiff
  have hPrev :
      (if k=0 then 0 else fockParityOff w p (k-1) * u (k-1)) =
        -(w/2)*r⁻¹*(2*(k:ℝ))*u k := by
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_ne_zero,if_false,Nat.add_one_sub_one,Nat.cast_succ]
      exact fockParityOff_reverse w r hr.ne' p k
  change fockParityDiag η w p k*u k+fockParityOff w p k*u (k+1)+_ = _
  rw [hPrev]
  change fockParityDiag η w p k*u k+fockParityOff w p k*squeezedTrial r p (k+1)+_ = e*u k
  rw [fockParityOff_forward]
  change (((2*η-w)*(2*(k:ℝ)+parityOffset p)-w/2)*u k) +
      (-(w/2)*r*(2*(k:ℝ)+1+2*parityOffset p)*u k) +
      (-(w/2)*r⁻¹*(2*(k:ℝ))*u k) = e*u k
  have hCoef :
      (2*η-w)*(2*(k:ℝ)+parityOffset p)-w/2 -
        w/2*r*(2*(k:ℝ)+1+2*parityOffset p) - w/2*r⁻¹*(2*(k:ℝ)) = e := by
    unfold e
    linear_combination (-(2*(k:ℝ)))*hBalance + (-(parityOffset p+1/2))*hDiff
  rw [← hCoef]
  ring

#print axioms fockParity_exact_recurrence

noncomputable def truncatedParityEnergy (η w : ℝ) (p : Bool) (u : ℕ → ℝ) (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (K+1),
    (fockParityDiag η w p k * u k +
      (if k=K then 0 else fockParityOff w p k * u (k+1)) +
      (if k=0 then 0 else fockParityOff w p (k-1) * u (k-1))) * u k

theorem truncatedParityEnergy_exact
    (η w : ℝ) (hη : 0 < η) (hw : 0 < w) (hwη : w < η) (p : Bool) (K : ℕ) :
    let u := squeezedTrial (squeezingRatio η w) p
    let e := (2*parityOffset p+1)*Real.sqrt (η*(η-w))-η
    truncatedParityEnergy η w p u K =
      e * (∑ k ∈ Finset.range (K+1), (u k)^2) - fockParityOff w p K * u (K+1) * u K := by
  dsimp only
  let u := squeezedTrial (squeezingRatio η w) p
  let e := (2*parityOffset p+1)*Real.sqrt (η*(η-w))-η
  change truncatedParityEnergy η w p u K = e*(∑ k ∈ Finset.range (K+1), (u k)^2)-_
  unfold truncatedParityEnergy
  have he (k : ℕ) :
      (fockParityDiag η w p k * u k +
      (if k=K then 0 else fockParityOff w p k * u (k+1)) +
      (if k=0 then 0 else fockParityOff w p (k-1) * u (k-1))) * u k =
      e*(u k)^2 - (if k=K then fockParityOff w p K * u (K+1) * u K else 0) := by
    have hr := fockParity_exact_recurrence η w hη hw hwη p k
    change fockParityDiag η w p k*u k + fockParityOff w p k*u (k+1) +
      (if k=0 then 0 else fockParityOff w p (k-1)*u (k-1)) = e*u k at hr
    by_cases hk : k = K
    · subst k
      simp only [if_true]
      linear_combination u K * hr
    · simp only [if_neg hk,sub_zero]
      linear_combination u k * hr
  simp_rw [he]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp [u]
#print axioms truncatedParityEnergy_exact
end SignedTFIM
