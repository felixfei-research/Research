import GWCoverScaling

open scoped BigOperators ENNReal NNReal
open Finset SimpleGraph GWFringe MeasureTheory Set
noncomputable section
namespace GWCover
attribute [local instance] Classical.propDecidable

theorem continuousCover_nonneg {n : ℕ} (x : Word n) (s : ℝ) :
    0≤continuousCover x s := by unfold continuousCover; positivity

theorem continuousCover_le_size {n : ℕ} (x : Word n) (s : ℝ) :
    continuousCover x s≤((n+1:ℕ):ℝ) := by
  unfold continuousCover
  exact_mod_cast wordCoverNumber_le_size x ⌊s * Real.sqrt (n+1:ℕ)⌋₊

theorem continuousCover_antitone {n : ℕ} (x : Word n) : Antitone (continuousCover x) := by
  intro s t h
  unfold continuousCover
  exact_mod_cast wordCoverNumber_antitone x (Nat.floor_mono
    (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg ((n+1:ℕ):ℝ))))

theorem entropyIntegrand_integrable {n : ℕ} (x : Word n) (a b : ℝ) :
    IntervalIntegrable (entropyIntegrand (continuousCover x)) volume a b := by
  let C : ℝ := Real.sqrt (Real.log (1+((n+1:ℕ):ℝ)))
  have hc : IntervalIntegrable (fun _=>C) volume a b := intervalIntegrable_const
  have hM : Measurable (entropyIntegrand (continuousCover x)) :=
    Real.continuous_sqrt.measurable.comp (Real.measurable_log.comp
      (measurable_const.add ((continuousCover_antitone x).measurable.comp (measurable_id.pow_const 2))))
  apply hc.mono_fun' hM.aestronglyMeasurable
  filter_upwards [] with u
  unfold entropyIntegrand C
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (Real.log_le_log (by have := continuousCover_nonneg x (u^2); linarith)
    (by have := continuousCover_le_size x (u^2); linarith))

def coverBudgetE {n : ℕ} (x : Word n) : ℝ≥0∞ :=
  ∑' j : ℕ, (1/32:ℝ≥0∞)^j * ENNReal.ofReal (continuousCover x ((1/4:ℝ)^j))

def coverBudget {n : ℕ} (x : Word n) : ℝ := (coverBudgetE x).toReal

theorem coverBudget_lt_top {n : ℕ} (x : Word n) : coverBudgetE x < ⊤ := by
  have he (j : ℕ) : (1/32:ℝ≥0∞)^j * ENNReal.ofReal (continuousCover x ((1/4:ℝ)^j))
      ≤ ((n+1:ℕ):ℝ≥0∞)*(1/32:ℝ≥0∞)^j := by
    rw [mul_comm ((n+1:ℕ):ℝ≥0∞),←ENNReal.ofReal_natCast]
    exact mul_le_mul_left' (ENNReal.ofReal_le_ofReal (continuousCover_le_size x _)) _
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum he) ?_
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]
  apply ENNReal.mul_lt_top (by simp)
  exact ENNReal.inv_lt_top.mpr (by norm_num)

theorem actual_cover_budget_dominates {n : ℕ} (x : Word n) (j : ℕ) :
    continuousCover x ((1/4:ℝ)^j)≤(32:ℝ)^j*coverBudget x := by
  have h := ENNReal.le_tsum (f := fun j : ℕ=>
    (1/32:ℝ≥0∞)^j * ENNReal.ofReal (continuousCover x ((1/4:ℝ)^j))) j
  have hle := ENNReal.toReal_mono (coverBudget_lt_top x).ne h
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_div,ENNReal.toReal_one,
    ENNReal.toReal_ofNat,ENNReal.toReal_ofReal (continuousCover_nonneg x _)] at hle
  change (1/32:ℝ)^j*continuousCover x ((1/4:ℝ)^j)≤coverBudget x at hle
  have hp : 0<(32:ℝ)^j := by positivity
  have he : (32:ℝ)^j*((1/32:ℝ)^j*continuousCover x ((1/4:ℝ)^j)) =
      continuousCover x ((1/4:ℝ)^j) := by rw [←mul_assoc,←mul_pow]; norm_num
  rw [←he]
  exact mul_le_mul_of_nonneg_left hle hp.le

theorem actual_cover_budget_mean {n : ℕ} (p : ℕ→ℝ≥0∞)
    (hp : ∑' j,p j=1) (hn : totalMass (n:=n) p≠0)
    (K : ℝ) (hK : 0≤K)
    (hTall : ∀ r : ℕ, 1≤r → r*r≤n+1 →
      (∫⁻ x, ((wordTall x r).card:ℝ≥0∞) ∂treeLaw (n:=n) p) ≤ ENNReal.ofReal (K*(n+1:ℕ)/r)) :
    (∫⁻ x : Word n, ENNReal.ofReal (coverBudget x) ∂treeLaw p) ≤
      ENNReal.ofReal (17+32*K)*2 := by
  simp_rw [coverBudget,ENNReal.ofReal_toReal (coverBudget_lt_top _).ne]
  unfold coverBudgetE
  rw [lintegral_tsum (fun j=>(measurable_of_countable _).aemeasurable)]
  let C := ENNReal.ofReal (17+32*K)
  have he (j : ℕ) :
      (∫⁻ x : Word n, (1/32:ℝ≥0∞)^j * ENNReal.ofReal (continuousCover x ((1/4:ℝ)^j))
        ∂treeLaw p)≤ C*(1/2:ℝ≥0∞)^j := by
    rw [lintegral_const_mul'' _ (measurable_of_countable _).aemeasurable]
    calc
      _ ≤ (1/32:ℝ≥0∞)^j*(C*16^j) :=
        mul_le_mul_left' (actual_cover_scale_bound p hp hn K hK hTall j) _
      _ = C*((1/32:ℝ≥0∞)^j*16^j) := by ac_rfl
      _ = _ := by
        rw [←mul_pow]
        have h0 := congrArg (fun t : ℝ≥0 => (t : ℝ≥0∞)) (by norm_num : (1/32:ℝ≥0)*16=1/2)
        have hh : (1/32:ℝ≥0∞)*16=1/2 := by
          simpa [ENNReal.coe_div (by norm_num : (32:ℝ≥0)≠0),
            ENNReal.coe_div (by norm_num : (2:ℝ≥0)≠0)] using h0
        rw [hh]
  refine (ENNReal.tsum_le_tsum he).trans_eq ?_
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]
  norm_num [C]

#print axioms actual_cover_budget_mean
end GWCover
