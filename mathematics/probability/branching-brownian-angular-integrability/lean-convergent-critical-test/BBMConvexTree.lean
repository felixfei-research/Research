import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
open Set
open scoped NNReal
namespace BBMConvergent

noncomputable def increment (p x y : ℝ) := (x+y)^p-x^p-y^p

theorem increment_nonneg {p x y : ℝ} (hp : 1≤p) (hx : 0≤x) (hy : 0≤y) :
    0 ≤ increment p x y := by
  unfold increment
  by_cases hz : x+y=0
  · have hx0 : x=0 := by linarith
    have hy0 : y=0 := by linarith
    simp [hz,hx0,hy0,show p≠0 by linarith]
  have hp0 : 0≤p-1 := by linarith
  have hA := Real.rpow_le_rpow hx (le_add_of_nonneg_right hy) hp0
  have hB := Real.rpow_le_rpow hy (le_add_of_nonneg_left hx) hp0
  have hxpow : x^p=x*x^(p-1) := by
    by_cases hzero : x=0
    · simp [hzero,show p≠0 by linarith]
    · conv_lhs => rw [show p=1+(p-1) by ring,Real.rpow_add (lt_of_le_of_ne hx (Ne.symm hzero)),Real.rpow_one]
  have hypow : y^p=y*y^(p-1) := by
    by_cases hzero : y=0
    · simp [hzero,show p≠0 by linarith]
    · conv_lhs => rw [show p=1+(p-1) by ring,Real.rpow_add (lt_of_le_of_ne hy (Ne.symm hzero)),Real.rpow_one]
  have hzpow : (x+y)^p=(x+y)*(x+y)^(p-1) := by
    conv_lhs => rw [show p=1+(p-1) by ring,Real.rpow_add (lt_of_le_of_ne (add_nonneg hx hy) (Ne.symm hz)),Real.rpow_one]
  rw [hxpow,hypow,hzpow]
  nlinarith only [mul_le_mul_of_nonneg_left hA hx,mul_le_mul_of_nonneg_left hB hy]

theorem increment_uniform_upper {p x y : ℝ} (hp : 1≤p) (hp2 : p≤2)
    (hx : 0≤x) (hy : 0≤y) :
    increment p x y ≤ 4*(x^(p-1)*y+y^(p-1)*x) := by
  have main (X Y : ℝ) (hX : 0≤X) (hY : 0≤Y) (hYX : Y≤X) :
      increment p X Y ≤ 4*X^(p-1)*Y := by
    by_cases hZ : Y=0
    · subst Y; simp [increment,show p≠0 by linarith]
    have hY0 : 0<Y := lt_of_le_of_ne hY (Ne.symm hZ)
    have hX0 : 0<X := hY0.trans_le hYX
    have hh : X<X+Y := lt_add_of_pos_right _ hY0
    have hC : ContinuousOn (fun t : ℝ=> t^p) (Icc X (X+Y)) := continuousOn_id.rpow_const (fun _ _ => Or.inr (by linarith))
    have hd : DifferentiableOn ℝ (fun t : ℝ => t^p) (Ioo X (X+Y)) :=
      fun z hz => (Real.hasDerivAt_rpow_const (p := p) (Or.inl (hX0.trans hz.1).ne')).differentiableAt.differentiableWithinAt
    obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope (f := fun t : ℝ=> t^p) hh hC hd
    have hD : deriv (fun t : ℝ=> t^p) z = p*z^(p-1) :=
      (Real.hasDerivAt_rpow_const (p := p) (Or.inl (hX0.trans hz.1).ne')).deriv
    rw [hD,show X+Y-X=Y by ring] at he
    have he' := (eq_div_iff hY0.ne').1 he
    have hR : z^(p-1)≤2*X^(p-1) := by
      have hz0 : 0≤z := (hX0.trans hz.1).le
      have hB : z≤2*X := by linarith [hz.2]
      have hE := Real.rpow_le_rpow hz0 hB (show 0≤p-1 by linarith)
      rw [Real.mul_rpow (by norm_num) hX] at hE
      have hP : (2:ℝ)^(p-1)≤2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (show p-1≤1 by linarith)
      exact hE.trans (mul_le_mul_of_nonneg_right hP (Real.rpow_nonneg hX _))
    have hA := mul_le_mul (show p≤2 from hp2) hR (Real.rpow_nonneg (hX0.trans hz.1).le _) (by norm_num)
    unfold increment
    nlinarith only [he',mul_le_mul_of_nonneg_right hA hY,Real.rpow_nonneg hY p]
  rcases le_total y x with h | h
  · have hs := main x y hx hy h
    nlinarith only [hs,mul_nonneg (Real.rpow_nonneg hy (p-1)) hx]
  · have hs := main y x hy hx h
    have hI : increment p x y=increment p y x := by unfold increment; rw [add_comm x y]; ring
    rw [hI]
    nlinarith only [hs,mul_nonneg (Real.rpow_nonneg hx (p-1)) hy]

inductive KilledTree where
  | leaf (weight : ℝ≥0)
  | branch (left right : KilledTree)

noncomputable def KilledTree.mass : KilledTree→ℝ
  | .leaf w => w
  | .branch left right => left.mass+right.mass
theorem KilledTree.mass_nonneg (T : KilledTree) : 0≤T.mass := by
  induction T with
  | leaf => exact NNReal.coe_nonneg _
  | branch l r hl hr => exact add_nonneg hl hr

noncomputable def KilledTree.leafPower (p : ℝ) : KilledTree→ℝ
  | .leaf w => (w:ℝ)^p
  | .branch left right => left.leafPower p+right.leafPower p

noncomputable def KilledTree.branchPowerIncrement (p : ℝ) : KilledTree→ℝ
  | .leaf _ => 0
  | .branch left right => left.branchPowerIncrement p+right.branchPowerIncrement p+
      increment p left.mass right.mass

theorem KilledTree.actual_power_split (T : KilledTree) (p : ℝ) :
    T.mass^p=T.leafPower p+T.branchPowerIncrement p := by
  induction T with
  | leaf => simp [KilledTree.mass,KilledTree.leafPower,KilledTree.branchPowerIncrement]
  | branch l r hl hr =>
    simp only [KilledTree.mass,KilledTree.leafPower,KilledTree.branchPowerIncrement,increment]
    linarith only [hl,hr]
end BBMConvergent
