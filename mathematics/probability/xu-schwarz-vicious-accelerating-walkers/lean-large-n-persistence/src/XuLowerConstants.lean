import XuEscapeSplit
import Mathlib.Analysis.Complex.Exponential
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal BigOperators
namespace XuLargeN

noncomputable def densityFloor : ℝ := Real.sqrt (2*Real.pi*Real.exp (-3)/3)
noncomputable def meshConstant : ℝ := max 1 (6*Real.exp 7/densityFloor)
noncomputable def lowerGrid (n : ℕ) : ℝ := meshConstant/Real.sqrt n
noncomputable def lowerBoxRadius (n : ℕ) : ℝ := Real.sqrt (Real.sqrt n)

theorem densityFloor_pos : 0 < densityFloor := by
  unfold densityFloor
  apply Real.sqrt_pos.mpr
  exact div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) (Real.exp_pos _)) (by norm_num)

theorem meshConstant_one : 1 ≤ meshConstant := le_max_left _ _
theorem meshConstant_pos : 0 < meshConstant := zero_lt_one.trans_le meshConstant_one

theorem meshConstant_density : 6*Real.exp 7 ≤ meshConstant*densityFloor := by
  have h : 6*Real.exp 7/densityFloor ≤ meshConstant := le_max_right _ _
  exact (div_le_iff₀ densityFloor_pos).mp h

theorem factorial_gaussian_rate {n l : ℕ} (hn : 0 < n) (hl : 0 < l)
    (hl' : (n:ℝ) ≤ 3*(l:ℝ)) {v : ℝ≥0}
    (hv : Real.exp (-3)*(lowerGrid n)^3/3 ≤ (v:ℝ)) :
    orderingRate n l (lowerBoxRadius n) v ≤ ENNReal.ofReal (Real.exp (-(n:ℝ))) := by
  let h : ℝ := Real.sqrt n
  let r : ℝ := lowerBoxRadius n
  let d : ℝ := lowerGrid n
  let K := meshConstant
  have hnp : (0:ℝ) < n := by exact_mod_cast hn
  have hh : 0 < h := Real.sqrt_pos.2 hnp
  have hr : 0 < r := Real.sqrt_pos.2 hh
  have hd : 0 < d := div_pos meshConstant_pos hh
  have hNh : h^2 = n := Real.sq_sqrt hnp.le
  have hRh : r^2 = h := Real.sq_sqrt hh.le
  have hDh : d*h = K := div_mul_cancel₀ _ hh.ne'
  let Z := Real.sqrt (2*Real.pi*v)
  have hZ : densityFloor*(d*Real.sqrt d) ≤ Z := by
    change Real.sqrt (2*Real.pi*Real.exp (-3)/3)*(d*Real.sqrt d) ≤ Real.sqrt (2*Real.pi*v)
    -- square comparison avoids choosing a convention for fractional powers
    apply nonneg_le_nonneg_of_sq_le_sq (Real.sqrt_nonneg _)
    have hp : 0 ≤ 2*Real.pi := mul_nonneg (by norm_num) Real.pi_pos.le
    rw [← pow_two, ← pow_two, Real.sq_sqrt (mul_nonneg hp (NNReal.zero_le_coe)),
      mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg hp (Real.exp_nonneg _)) (by norm_num)),
      mul_pow, Real.sq_sqrt hd.le]
    calc
      _ = 2*Real.pi*(Real.exp (-3)*d^3/3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hv (by positivity)
  have hZd : 0 < Z := (mul_pos densityFloor_pos (mul_pos hd (Real.sqrt_pos.2 hd))).trans_le hZ
  have hsdr : 1 ≤ Real.sqrt d*r := by
    have hs : (Real.sqrt d*r)^2 = K := by
      rw [mul_pow,Real.sq_sqrt hd.le,hRh,hDh]
    have hn0 : 0 ≤ Real.sqrt d*r := mul_nonneg (Real.sqrt_nonneg _) hr.le
    by_contra! hbad
    nlinarith [meshConstant_one, mul_nonneg hn0 (sub_nonneg.mpr hbad.le)]
  have hprod : Z*(n:ℝ) ≥ densityFloor*K*r := by
    have h₁ := mul_le_mul_of_nonneg_right hZ hnp.le
    have h₂ := mul_le_mul_of_nonneg_left hsdr (mul_nonneg (mul_nonneg densityFloor_pos.le
      meshConstant_pos.le) hr.le)
    have he : densityFloor*(d*Real.sqrt d)*(n:ℝ) =
        (densityFloor*K*r)*(Real.sqrt d*r) := by rw [← hNh, ← hDh, ← hRh]; ring
    rw [he] at h₁
    linarith
  have hB : Z⁻¹*(2*r) ≤ (l:ℝ)*Real.exp (-7) := by
    rw [← div_eq_inv_mul]
    apply (div_le_iff₀ hZd).2
    have hE : Real.exp (-7)*Real.exp 7 = 1 := by rw [← Real.exp_add]; norm_num
    have h₁ := mul_le_mul_of_nonneg_right hprod (Real.exp_nonneg (-7))
    have h₂ := mul_le_mul_of_nonneg_right meshConstant_density
      (mul_nonneg hr.le (Real.exp_nonneg (-7)))
    have h₃ := mul_le_mul_of_nonneg_right hl' (mul_nonneg (Real.exp_nonneg (-7)) hZd.le)
    have he : 6*Real.exp 7*(r*Real.exp (-7)) = 6*r := by
      calc
        _ = 6*r*(Real.exp (-7)*Real.exp 7) := by ring
        _ = _ := by rw [hE,mul_one]
    rw [he] at h₂
    nlinarith
  let B : ℝ := Z⁻¹*(2*r)
  have hBp : 0 ≤ B := by dsimp [B]; positivity
  have hfact : (0:ℝ) < l.factorial := by exact_mod_cast Nat.factorial_pos l
  have hstirling := Real.pow_div_factorial_le_exp (l:ℝ) (show 0 ≤ (l:ℝ) by positivity) l
  have hdecay : B^l/(l.factorial:ℝ) ≤ Real.exp (-6*(l:ℝ)) := by
    have h1 := pow_le_pow_left₀ hBp hB l
    apply (div_le_div_of_nonneg_right h1 hfact.le).trans
    rw [mul_pow, ← Real.exp_nat_mul]
    have he : ((l:ℝ)^l * Real.exp ((l:ℝ)*(-7)))/(l.factorial:ℝ) =
        ((l:ℝ)^l/(l.factorial:ℝ))*Real.exp ((l:ℝ)*(-7)) := by ring
    rw [he]
    apply (mul_le_mul_of_nonneg_right hstirling (Real.exp_nonneg _)).trans_eq
    rw [← Real.exp_add]
    congr 1; ring
  have htwo : (2:ℝ)^n ≤ Real.exp n := by
    have h := Real.add_one_le_exp 1
    simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (by linarith : (2:ℝ) ≤ Real.exp 1) n
  have hlast : (2:ℝ)^n*(B^l/(l.factorial:ℝ)) ≤ Real.exp (-(n:ℝ)) := by
    refine (mul_le_mul htwo hdecay (by positivity) (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  unfold orderingRate
  change (2:ℝ≥0∞)^n*((ENNReal.ofReal Z⁻¹*ENNReal.ofReal (2*r))^l /
    (l.factorial : ℝ≥0∞)) ≤ _
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ Z⁻¹), ← ENNReal.ofReal_pow hBp,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos hfact]
  have htwoE : (2:ℝ≥0∞)^n = ENNReal.ofReal ((2:ℝ)^n) := by
    rw [ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2)]; norm_num
  rw [htwoE, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hlast


theorem paired_grid_numeric_bound {n m : ℕ} (hn : 4 ≤ n) (heven : Even m)
    (hR : 64 ≤ (lowerBoxRadius n)^2) {v : ℝ≥0}
    (hv : Real.exp (-3)*(lowerGrid n)^3/3 ≤ (v:ℝ)) :
    ENNReal.ofReal (Real.exp ((lowerGrid n/12)*m*n -
        (lowerGrid n/24)*((m:ℝ)*n*(lowerBoxRadius n)^2/16))) +
        (2:ℝ≥0∞)^m*(orderingRate n (n/2) (lowerBoxRadius n) v)^(m/2)
      ≤ ENNReal.ofReal (2*Real.exp (-(m:ℝ)*n/768)) := by
  have hnp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnn := hnp.le
  have hδn : lowerGrid n * (lowerBoxRadius n)^2 = meshConstant := by
    unfold lowerGrid lowerBoxRadius
    rw [Real.sq_sqrt (Real.sqrt_nonneg _),div_mul_cancel₀ _ (Real.sqrt_pos.2 hnp).ne']
  have hδ : 0 ≤ lowerGrid n := div_nonneg meshConstant_pos.le (Real.sqrt_nonneg _)
  have hm : (0:ℝ) ≤ m := by positivity
  have hA :
      (lowerGrid n/12)*m*n - (lowerGrid n/24)*((m:ℝ)*n*(lowerBoxRadius n)^2/16)
        ≤ -(m:ℝ)*n/768 := by
    have hprod := mul_le_mul_of_nonneg_left hR (mul_nonneg (mul_nonneg hδ hm) hnn)
    have hK := mul_le_mul_of_nonneg_right meshConstant_one (mul_nonneg hm hnn)
    have he : lowerGrid n*(m:ℝ)*n*(lowerBoxRadius n)^2 = meshConstant*((m:ℝ)*n) := by
      rw [← hδn]; ring
    rw [he] at hprod
    nlinarith
  have hl' : (n:ℝ) ≤ 3*((n/2:ℕ):ℝ) := by exact_mod_cast (show n ≤ 3*(n/2) by omega)
  have hq := factorial_gaussian_rate (show 0 < n by omega) (show 0 < n/2 by omega) hl' hv
  have hB : (2:ℝ≥0∞)^m*(orderingRate n (n/2) (lowerBoxRadius n) v)^(m/2)
      ≤ ENNReal.ofReal (Real.exp (-(m:ℝ)*n/768)) := by
    have h := mul_le_mul_left' (pow_le_pow_left' hq (m/2)) ((2:ℝ≥0∞)^m)
    apply h.trans
    have he : (2:ℝ≥0∞)^m = ENNReal.ofReal ((2:ℝ)^m) := by
      rw [ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2)]; norm_num
    rw [he,← ENNReal.ofReal_pow (Real.exp_nonneg _),← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have htwo : (2:ℝ)^m ≤ Real.exp m := by
      have h := Real.add_one_le_exp 1
      simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
        (by linarith : (2:ℝ) ≤ Real.exp 1) m
    refine (mul_le_mul_of_nonneg_right htwo (by positivity)).trans ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have heq : (m:ℝ) = 2*((m/2:ℕ):ℝ) := by
      rcases heven with ⟨k,hk⟩
      exact_mod_cast (show m = 2*(m/2) by omega)
    have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
    rw [heq]
    nlinarith [mul_nonneg (show (0:ℝ) ≤ ((m/2:ℕ):ℝ) by positivity) (sub_nonneg.mpr hn')]
  rw [two_mul, ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
  exact add_le_add (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hA)) hB

end XuLargeN
