import FA1FRingSemigroup
open scoped BigOperators
noncomputable section
namespace FA1FLine

private lemma ring_factorial_error (M : ℕ) {s : ℝ} (hs : 0≤s) (hsM : s≤denseSeedTime*M) :
    s^M/(M.factorial:ℝ)≤Real.exp (-(1/4:ℝ)*M) := by
  have hm : (0:ℝ)≤M := Nat.cast_nonneg _
  have H := Real.pow_div_factorial_le_exp (2*s) (show 0≤2*s by positivity) M
  rw [mul_pow,mul_div_assoc] at H
  have H2 : s^M/(M.factorial:ℝ)≤Real.exp (2*s)/(2:ℝ)^M :=
    (le_div_iff₀ (show 0<(2:ℝ)^M by positivity)).mpr ((mul_comm _ _).le.trans H)
  apply H2.trans
  rw [show (2:ℝ)^M=Real.exp ((M:ℝ)*Real.log 2) by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)],←Real.exp_sub]
  apply Real.exp_le_exp.mpr
  have HL := Real.log_le_sub_one_of_pos (show 0<(2:ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at HL
  have Hlt : (1/2:ℝ)≤Real.log 2 := by norm_num at HL ⊢; linarith only [HL]
  have HK := mul_le_mul_of_nonneg_left Hlt hm
  have Hs := hsM.trans (mul_le_mul_of_nonneg_right denseSeedTime_le hm)
  linarith only [HK,Hs]

private lemma healthyBall_cylinder_error {R : ℝ} (hR : 0≤R) (M : ℕ) (HR : R≤M)
    (j : ℤ) {s : ℝ} (hs : 0≤s) (hsR : s≤denseSeedTime*R) :
    (2*‖healthyObs (ballSites j ⌊R⌋₊)‖)*((ballSites j ⌊R⌋₊).card:ℝ)*
      (2*s^M/(M.factorial:ℝ)) ≤ 68*Real.exp (-(1/8:ℝ)*R) := by
  have HM : (0:ℝ)≤M := Nat.cast_nonneg _
  have Hcard : ((ballSites j ⌊R⌋₊).card:ℝ)≤2*(M:ℝ)+1 := by
    have hf : ⌊R⌋₊≤M := Nat.floor_le_of_le (by exact_mod_cast HR)
    have E : (ballSites j ⌊R⌋₊).card=2*⌊R⌋₊+1 := by
      unfold ballSites
      rw [Int.card_Icc]
      omega
    exact_mod_cast (show (ballSites j ⌊R⌋₊).card≤2*M+1 by omega)
  have W := ring_factorial_error M hs (hsR.trans (mul_le_mul_of_nonneg_left HR denseSeedTime_pos.le))
  have Z : 2*s^M/(M.factorial:ℝ)≤2*Real.exp (-(1/4:ℝ)*M) := by
    rw [mul_div_assoc]
    linarith only [W]
  have P₁ : (2*‖healthyObs (ballSites j ⌊R⌋₊)‖)*((ballSites j ⌊R⌋₊).card:ℝ)
      ≤2*(2*(M:ℝ)+1) := by
    apply mul_le_mul _ Hcard (by positivity) (by norm_num)
    linarith only [healthyObs_norm_le (ballSites j ⌊R⌋₊)]
  have Z' := mul_le_mul P₁ Z (by positivity) (show 0≤2*(2*(M:ℝ)+1) by positivity)
  have T : 2*(2*(M:ℝ)+1)*(2*Real.exp (-(1/4:ℝ)*M))≤68*Real.exp (-(1/8:ℝ)*R) := by
    have J := Real.add_one_le_exp ((M:ℝ)/8)
    have H : (2*(M:ℝ)+1)≤17*Real.exp ((M:ℝ)/8) := by linarith only [J,HM]
    calc
      _ ≤ 68*(Real.exp ((M:ℝ)/8)*Real.exp (-(1/4:ℝ)*M)) := by
        have X := mul_le_mul_of_nonneg_right H (Real.exp_nonneg (-(1/4:ℝ)*M))
        linarith only [X]
      _ ≤ _ := by
        rw [←Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [HR])) (by norm_num)
  exact Z'.trans T

def cyclicHealthyBall {m l : ℤ} (hm : 0<m) (q t : ℝ) (x : CyclicLayout m l)
    (j : ℤ) (r : ℕ) : ℝ := cyclicP m l q t (healthyObs (ballSites j r)) (cyclicLift m l hm x)

theorem actual_ring_healthy_cylinder_to_line (M : ℕ) (hM : 0<M) {l j : ℤ} {q s R : ℝ}
    (hq : 0≤q) (hQ : q≤1) (hs : 0≤s) (hR : 0≤R) (HR : R≤M) (hsR : s≤denseSeedTime*R)
    (x : CyclicLayout (4*(M:ℤ)) l) :
    let hm : 0<4*(M:ℤ) := by exact_mod_cast (show 0<4*M by positivity)
    |cyclicHealthyBall hm q s x j ⌊R⌋₊ -
      actualLineHealthyBall q s (cyclicLift (4*(M:ℤ)) l hm x) j ⌊R⌋₊| ≤
       68*Real.exp (-(1/8:ℝ)*R) := by
  dsimp only
  have hm : 0<4*(M:ℤ) := by exact_mod_cast (show 0<4*M by positivity)
  let L : ℤ := j-2*(M:ℤ)
  let y : CyclicLayout (4*(M:ℤ)) L := fun a=>x ((cyclicRebase hm l L).symm a)
  have Hy : cyclicLift (4*(M:ℤ)) L hm y=cyclicLift (4*(M:ℤ)) l hm x := cyclicLift_rebase hm x
  let K := ballSites j ⌊R⌋₊
  have HF : ⌊R⌋₊≤M := Nat.floor_le_of_le (by exact_mod_cast HR)
  have HK (k : ℤ) (hk : k∈K) : j-(M:ℤ)≤k ∧ k≤j+(M:ℤ) := by
    have V := (mem_ballSites j k _).mp hk
    omega
  have H := actual_ring_line_comparison (origin:=L) hm hq hQ hs y
    (cyclicLift (4*(M:ℤ)) l hm x) (healthyObs K) K (healthyObs_depends K) M
    (fun k hk=>by obtain ⟨u,v⟩ := HK k hk; dsimp [L]; omega)
    (fun k hk=>by obtain ⟨u,v⟩ := HK k hk; dsimp [L]; omega)
    (fun i hi k _ _=>congrFun Hy k)
  rw [←actual_cyclic_P_apply hm,Hy,←cyclicP_rebase (l:=l) (L:=L) hm] at H
  exact H.trans (healthyBall_cylinder_error hR M HR j hs hsR)

#print axioms actual_ring_healthy_cylinder_to_line
end FA1FLine
