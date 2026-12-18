import CapEuler
open Filter Real
open scoped Topology
noncomputable section
namespace SphericalCap

theorem inverseSquare_telescope (x : ℝ) (hx : 2 ≤ x) :
    1/x^3 ≤ 1/x^2 - 1/(x+1)^2 := by
  have hp : 0 < x := by linarith
  have hp' : 0 < x+1 := by linarith
  field_simp [hp.ne', hp'.ne']
  nlinarith [mul_nonneg (show 0 ≤ x-2 by linarith) (show 0 ≤ x*(x+1) by positivity)]

theorem gammaRemainder_step (b x : ℝ) (hb : 0 ≤ b) (hb1 : b < 1) (hx : 2 ≤ x) :
    |(gammaLogCorrection b (x+1) - (b*(b+1)/2)/(x+1)) -
      (gammaLogCorrection b x - (b*(b+1)/2)/x)| ≤
      5*(1/x^2 - 1/(x+1)^2) := by
  have hp : 0 < x := by linarith
  have hp' : 0 < x+1 := by linarith
  have ht : 0 ≤ 1/x := by positivity
  have ht' : 1/x ≤ 1/2 := (div_le_div_iff₀ hp (by norm_num : (0:ℝ)<2)).2 (by simpa using hx)
  have hc : 0 ≤ b*(b+1)/2 := by positivity
  have hc1 : b*(b+1)/2 ≤ 1 := by
    nlinarith [mul_nonneg hb (show 0 ≤ 1-b by linarith)]
  have h₁ := gammaLogCorrection_step_error b (1/x) hb hb1.le ht ht'
  let A := log (1-b*(1/x)) + b*log (1+1/x) + b*(b+1)/2*(1/x)^2
  let D := (b*(b+1)/2) * (1/x^2/(x+1))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hD' : D ≤ 1/x^3 := by
    dsimp [D]
    refine (mul_le_of_le_one_left (by positivity) hc1).trans ?_
    calc
      1 / x^2 / (x+1) ≤ 1 / x^2 / x :=
        div_le_div_of_nonneg_left (by positivity) hp (by linarith)
      _ = 1/x^3 := by ring
  have hEq : log (1-b/x) + b * log (1+1/x) -
      (b*(b+1)/2)/(x+1) + (b*(b+1)/2)/x = A - D := by
    dsimp [A,D]
    rw [show b*(1/x) = b/x by ring]
    field_simp [hp.ne', hp'.ne']
    ring
  rw [show (gammaLogCorrection b (x+1) - (b*(b+1)/2)/(x+1)) -
    (gammaLogCorrection b x - (b*(b+1)/2)/x) =
      gammaLogCorrection b (x+1) - gammaLogCorrection b x -
      (b*(b+1)/2)/(x+1) + (b*(b+1)/2)/x by ring,
    gammaLogCorrection_step b x hp (by linarith), hEq]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg hD]
  have hn := inverseSquare_telescope x hx
  have h₁' : |A| ≤ 4*(1/x)^3 := h₁
  rw [show (1/x)^3 = 1/x^3 by ring] at h₁'
  linarith

def shiftedGammaResidual (b : ℝ) (n : ℕ) : ℝ :=
  gammaLogCorrection b (n+2) - (b*(b+1)/2)/((n:ℝ)+2)

theorem shiftedGammaResidual_bound (b : ℝ) (hb : 0 ≤ b) (hb1 : b < 1) (n : ℕ) :
    |shiftedGammaResidual b n| ≤ 5/((n:ℝ)+2)^2 := by
  let E := shiftedGammaResidual b
  let V (k : ℕ) : ℝ := 5/((k:ℝ)+2)^2
  have hk : ∀ k, |E (k+1)-E k| ≤ V k-V (k+1) := by
    intro k
    have h := gammaRemainder_step b ((k:ℝ)+2) hb hb1 (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
    dsimp [E, V, shiftedGammaResidual]
    rw [Nat.cast_succ, show (k:ℝ)+1+2 = (k:ℝ)+2+1 by ring]
    convert h using 1
    ring
  have he1 : Monotone (fun k => E k - V k) := by
    apply monotone_nat_of_le_succ
    intro k
    have h := (abs_le.mp (hk k)).1
    linarith
  have he2 : Monotone (fun k => -E k - V k) := by
    apply monotone_nat_of_le_succ
    intro k
    have h := (abs_le.mp (hk k)).2
    linarith
  have hn : Tendsto (fun n : ℕ => (n:ℝ) + 2) atTop atTop :=
    (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have hEt : Tendsto E atTop (𝓝 0) := by
    have hh := (gammaLogCorrection_tendsto_zero b hb1).comp (tendsto_add_atTop_nat 1)
    have hh' : Tendsto (fun n : ℕ => gammaLogCorrection b ((n:ℝ)+2)) atTop (𝓝 0) := by
      convert hh using 1
      ext n
      simp [Function.comp_def, Nat.cast_add]
      ring_nf
    simpa [E, shiftedGammaResidual] using hh'.sub (tendsto_const_nhds.div_atTop hn :
      Tendsto (fun n : ℕ => (b*(b+1)/2)/((n:ℝ)+2)) atTop (𝓝 0))
  have hVt : Tendsto V atTop (𝓝 0) := tendsto_const_nhds.div_atTop (by simpa [pow_two] using hn.atTop_mul_atTop₀ hn)
  have h1 : E n - V n ≤ 0 := ge_of_tendsto (by simpa using hEt.sub hVt)
    ((eventually_ge_atTop n).mono fun _ hk => he1 hk)
  have h2 : -E n - V n ≤ 0 := ge_of_tendsto (by simpa using hEt.neg.sub hVt)
    ((eventually_ge_atTop n).mono fun _ hk => he2 hk)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

#print axioms gammaRemainder_step
#print axioms shiftedGammaResidual_bound
end SphericalCap
