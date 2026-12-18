import IRWKilled
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
open Set MeasureTheory
open scoped ENNReal
namespace IRWHarmonic

noncomputable def radius (z : State) : ℝ :=
  (1+z.1^2+z.2^6)^(1/6:ℝ)

def ball (R : ℝ) : Set State := {z | radius z≤R}

@[fun_prop] theorem radius_measurable : Measurable radius := by unfold radius; fun_prop

theorem ball_measurable (R : ℝ) : MeasurableSet (ball R) :=
  measurableSet_le radius_measurable measurable_const

theorem radius_one (z : State) : 1≤radius z := by
  unfold radius
  simpa using (Real.rpow_le_rpow (by norm_num : (0:ℝ)≤1)
    (by nlinarith [sq_nonneg z.1,show 0≤z.2^6 by positivity] : (1:ℝ)≤1+z.1^2+z.2^6) (by norm_num : 0≤(1/6:ℝ)))

theorem radius_le_linear (z : State) : radius z≤1+|z.1|+|z.2| := by
  let A := 1+|z.1|
  let b := |z.2|
  have hA : 1≤A := by unfold A; linarith [abs_nonneg z.1]
  have hb : 0≤b := abs_nonneg _
  have hA0 : 0≤A := by linarith
  have hq : 1+z.1^2≤A^2 := by unfold A; nlinarith [abs_nonneg z.1,sq_abs z.1]
  have hA2 : A^2≤A^6 := pow_le_pow_right₀ hA (by norm_num)
  have hp : A^6+b^6≤(A+b)^6 := by
    have h1 := mul_nonneg (pow_nonneg hA0 5) hb
    have h2 := mul_nonneg (pow_nonneg hA0 4) (pow_nonneg hb 2)
    have h3 := mul_nonneg (pow_nonneg hA0 3) (pow_nonneg hb 3)
    have h4 := mul_nonneg (pow_nonneg hA0 2) (pow_nonneg hb 4)
    have h5 := mul_nonneg hA0 (pow_nonneg hb 5)
    linear_combination 6*h1 + 15*h2 + 20*h3 + 15*h4 + 6*h5
  have hb6 : b^6=z.2^6 := (Even.pow_abs (by decide : Even (6:ℕ)) _)
  have hR : 1+z.1^2+z.2^6≤(A+b)^6 := by rw [←hb6]; linarith
  have H := Real.rpow_le_rpow (by positivity : (0:ℝ)≤1+z.1^2+z.2^6)
    hR (by norm_num : 0≤(1/6:ℝ))
  unfold radius
  exact H.trans_eq (by rw [←Real.rpow_natCast (A+b) 6,←Real.rpow_mul (by positivity)]
                       norm_num [A,b])

theorem radius_velocity_le (z : State) : |z.2|≤radius z := by
  have hb6 : |z.2|^6=z.2^6 := (Even.pow_abs (by decide : Even (6:ℕ)) _)
  have H : |z.2|^6≤1+z.1^2+z.2^6 := by rw [hb6]; nlinarith [sq_nonneg z.1]
  unfold radius
  have hh := Real.rpow_le_rpow (by positivity : 0≤|z.2|^6) H (by norm_num : 0≤(1/6:ℝ))
  rw [←Real.rpow_natCast |z.2| 6,←Real.rpow_mul (abs_nonneg z.2)] at hh
  norm_num at hh
  exact hh

noncomputable def rootRadius (z : State) : ℝ := (radius z)^(1/2:ℝ)

theorem root_radius_measurable : Measurable rootRadius := by unfold rootRadius; fun_prop

theorem root_radius_ge_one (z : State) : 1≤rootRadius z := by
  simpa only [rootRadius,Real.one_rpow] using Real.rpow_le_rpow (by norm_num : (0:ℝ)≤1)
    (radius_one z) (by norm_num : 0≤(1/2:ℝ))

theorem root_radius_le_linear (z : State) : rootRadius z ≤1+|z.1|+|z.2| := by
  refine (Real.rpow_le_rpow_of_exponent_le (radius_one z) (by norm_num : (1/2:ℝ)≤1)).trans ?_
  simpa using radius_le_linear z

theorem root_flight_le (z : State) (x : ℝ) :
    rootRadius (flight z x)≤1+|z.1|+2*|z.2|+2*|x| := by
  refine (root_radius_le_linear _).trans ?_
  unfold flight
  have h₁ := (abs_add_le (z.1+z.2) x).trans (add_le_add_right (abs_add_le z.1 z.2) _)
  have h₂ := abs_add_le z.2 x
  simp only at h₁ h₂ ⊢
  linarith

theorem dyadic_cover (z : State) (m : ℕ) (hz : z∉ball (2^m)) :
    ∃ i : ℕ,(2:ℝ)^(m+i)<radius z ∧ radius z≤(2:ℝ)^(m+i+1) := by
  have hz0 : (2:ℝ)^m<radius z := lt_of_not_ge hz
  obtain ⟨n,hn⟩ := exists_nat_gt (radius z)
  have hN : ∃ n : ℕ, radius z≤(2:ℝ)^n := by
    have hN' (k : ℕ) : k≤(2:ℕ)^k := by
      induction k with
      | zero => norm_num
      | succ k ih =>
        have Hp : 0<(2:ℕ)^k := by positivity
        rw [pow_succ]
        omega
    have h : (n:ℝ)≤(2:ℝ)^n := by exact_mod_cast hN' n
    exact ⟨n,hn.le.trans h⟩
  let k := Nat.find hN
  have hk : radius z≤(2:ℝ)^k := Nat.find_spec hN
  have hkm : m<k := by
    by_contra! hle
    exact (not_le_of_gt hz0) (hk.trans (pow_le_pow_right₀ (by norm_num) hle))
  let i := k-(m+1)
  have heq : k=m+i+1 := by dsimp [i]; omega
  refine ⟨i,?_,heq ▸ hk⟩
  exact lt_of_not_ge (Nat.find_min hN (by omega : m+i<k))

end IRWHarmonic
