import CriticalRange.ActualOccupationFactorialTail
import CriticalRange.LiteralGaugeAnalysis
import Mathlib.Data.Nat.Find
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Actual rational truncated occupation maximal density and the sparse
all-radii bridge. The fixed cutoff controls a slightly larger rational
ball of radius less than twice the requested real radius. This avoids
assuming continuity of ball masses. The intervals between successive
exp(-exp n) cutoffs cover every sufficiently small real radius; their
logarithmic budget becomes the literal critical gauge. -/

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace CriticalRange
noncomputable section

def criticalSparseRadius (n : ℕ) : ℝ := Real.exp (-Real.exp ((n:ℝ)+2))

theorem critical_sparse_radius_pos (n : ℕ) : 0<criticalSparseRadius n := Real.exp_pos _

theorem critical_sparse_radius_tendsto_zero :
    Tendsto criticalSparseRadius atTop (𝓝 0) := by
  have hT : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop
  have hE := Real.tendsto_exp_atTop.comp hT
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hE)

/-- A finite-index argument gives a window for every sufficiently small
positive real radius; the radii between sampled cutoffs are not ignored. -/
theorem critical_sparse_window_exists (N : ℕ) {r : ℝ}
    (hr : 0<r) (hu : r ≤ criticalSparseRadius N) :
    ∃ n ≥ N, criticalSparseRadius (n+1) ≤ r ∧ r ≤ criticalSparseRadius n := by
  obtain ⟨j,hj⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.1 critical_sparse_radius_tendsto_zero).2 r hr)
  have hex : ∃ k : ℕ, criticalSparseRadius (N+k+1) ≤ r :=
    ⟨j,(hj (N+j+1) (by omega)).le⟩
  let k := Nat.find hex
  refine ⟨N+k,by omega,Nat.find_spec hex,?_⟩
  cases hk : k with
  | zero => simpa only [hk,Nat.add_zero] using hu
  | succ l =>
      have hlt : l < Nat.find hex := by change l<k; rw [hk]; exact Nat.lt_succ_self _
      have hnot : ¬ criticalSparseRadius (N+l+1) ≤ r := Nat.find_min hex hlt
      simpa only [hk,Nat.succ_eq_add_one,Nat.add_assoc] using (lt_of_not_ge hnot).le

theorem critical_sparse_window_logs (n : ℕ) {r : ℝ}
    (hr : 0<r) (hu : r≤criticalSparseRadius n) :
    0<Real.log (1/r) ∧
    1+Real.exp ((n:ℝ)+3) ≤ 2*Real.exp 1*Real.log (1/r) ∧
    Real.log ((n:ℝ)+2) ≤ Real.log (Real.log (Real.log (1/r))) := by
  have h := Real.log_le_log hr hu
  change Real.log r ≤ Real.log (Real.exp (-Real.exp ((n:ℝ)+2))) at h
  rw [Real.log_exp] at h
  have h₀ : Real.exp ((n:ℝ)+2) ≤ Real.log (1/r) := by
    rw [one_div,Real.log_inv]
    linarith only [h]
  have hL : 0<Real.log (1/r) := (Real.exp_pos _).trans_le h₀
  have hi := Real.log_le_log (Real.exp_pos ((n:ℝ)+2)) h₀
  rw [Real.log_exp] at hi
  have hshift : Real.exp ((n:ℝ)+3) = Real.exp 1*Real.exp ((n:ℝ)+2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hOne : 1 ≤ Real.exp ((n:ℝ)+3) := Real.one_le_exp (by positivity)
  refine ⟨hL,?_,Real.log_le_log (by positivity : 0<(n:ℝ)+2) hi⟩
  calc
    _ ≤ Real.exp ((n:ℝ)+3) + Real.exp ((n:ℝ)+3) := add_le_add_right hOne _
    _ = 2*Real.exp 1*Real.exp ((n:ℝ)+2) := by rw [hshift]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₀ (by positivity)

variable {Ω T X : Type*} [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace X]
variable [PseudoEMetricSpace X] [BorelSpace X] [SecondCountableTopology X]

def actualOccupationRationalCutoff (ν : Measure T) (x : Ω × T → X)
    (d : ℕ) (ε : ℝ) (p : Ω × X) : ℝ≥0∞ :=
  ⨆ (q : ℚ) (_ : ε < (q:ℝ)),
    occupationOf ν x p.1 (EMetric.ball p.2 (ENNReal.ofReal (q:ℝ))) /
      ENNReal.ofReal ((q:ℝ)^d)

theorem actual_occupation_rational_cutoff_measurable (ν : Measure T) [SFinite ν]
    (x : Ω × T → X) (hx : Measurable x) (d : ℕ) (ε : ℝ) :
    Measurable (actualOccupationRationalCutoff ν x d ε) := by
  unfold actualOccupationRationalCutoff
  exact Measurable.iSup (fun q => Measurable.iSup (fun _ =>
    (measurable_occupation_ball ν hx (ENNReal.ofReal (q:ℝ))).div measurable_const))

theorem actual_rational_cutoff_controls_real_ball (ν : Measure T)
    (x : Ω × T → X) (d : ℕ) (ε r : ℝ) (p : Ω × X) (hr : 0<r) (hε : ε≤r) :
    occupationOf ν x p.1 (EMetric.ball p.2 (ENNReal.ofReal r)) ≤
      ENNReal.ofReal ((2*r)^d) * actualOccupationRationalCutoff ν x d ε p := by
  obtain ⟨q,hqr,hq2⟩ := exists_rat_btwn (by linarith : r<2*r)
  have hq : (0:ℝ)<q := hr.trans hqr
  have hεq : ε < (q:ℝ) := hε.trans_lt hqr
  let a : ℝ≥0∞ := ENNReal.ofReal ((q:ℝ)^d)
  have ha : a≠0 := (ENNReal.ofReal_pos.mpr (pow_pos hq _)).ne'
  have ht : a≠∞ := ENNReal.ofReal_ne_top
  have hM : occupationOf ν x p.1 (EMetric.ball p.2 (ENNReal.ofReal (q:ℝ))) / a ≤
      actualOccupationRationalCutoff ν x d ε p :=
    le_iSup_of_le q (le_iSup_of_le hεq le_rfl)
  calc
    _ ≤ occupationOf ν x p.1 (EMetric.ball p.2 (ENNReal.ofReal (q:ℝ))) :=
      measure_mono (EMetric.ball_subset_ball (ENNReal.ofReal_le_ofReal hqr.le))
    _ ≤ a*actualOccupationRationalCutoff ν x d ε p := (ENNReal.div_le_iff' ha ht).1 hM
    _ ≤ _ := mul_le_mul_right'
      (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hq.le hq2.le _)) _

def criticalSparseMomentBudget (C : ℝ) (n : ℕ) : ℝ :=
  C*(1+Real.exp ((n:ℝ)+3))

def criticalSparseDensityConstant (d : ℕ) (C : ℝ) : ℝ :=
  (2:ℝ)^d*(16*C*Real.exp 1/Real.log 2)

theorem critical_sparse_density_constant_pos (d : ℕ) {C : ℝ} (hC : 0<C) :
    0<criticalSparseDensityConstant d C := by
  have hlog : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  unfold criticalSparseDensityConstant
  positivity

/-- The paper's exact log and triple-log gauge is recovered at every
radius in an admitted sparse window, with a uniform deterministic
constant and genuinely measured occupation balls. -/
theorem actual_occupation_bound_in_sparse_window (ν : Measure T)
    (x : Ω × T → X) (d : ℕ) (C r : ℝ) (p : Ω × X) (n : ℕ)
    (hC : 0<C) (hr : 0<r) (hl : criticalSparseRadius (n+1)≤r)
    (hu : r≤criticalSparseRadius n)
    (hM : actualOccupationRationalCutoff ν x d (criticalSparseRadius (n+1)) p ≤
      ENNReal.ofReal (4*criticalSparseMomentBudget C n*criticalTailMomentIndex n)) :
    occupationOf ν x p.1 (EMetric.ball p.2 (ENNReal.ofReal r)) ≤
      ENNReal.ofReal (criticalSparseDensityConstant d C)*criticalDiameterGauge d (ENNReal.ofReal r) := by
  let L := Real.log (1/r)
  let G := Real.log (Real.log L)
  obtain ⟨hL,hA,hG⟩ := critical_sparse_window_logs n hr hu
  have hlog : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hG0 : 0 ≤ G :=
    (Real.log_nonneg (by linarith : 1≤(n:ℝ)+2)).trans hG
  have hm : (criticalTailMomentIndex n:ℝ) ≤ 2*G/Real.log 2 :=
    (critical_tail_moment_index_log_bound n).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hG (by norm_num)) hlog.le)
  have hA' : criticalSparseMomentBudget C n ≤ C*(2*Real.exp 1*L) :=
    mul_le_mul_of_nonneg_left hA hC.le
  have hBudget : 4*criticalSparseMomentBudget C n*criticalTailMomentIndex n ≤
      (16*C*Real.exp 1/Real.log 2)*L*G := by
    calc
      _ ≤ (4*(C*(2*Real.exp 1*L)))*(2*G/Real.log 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hA' (by norm_num)) hm
          (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  have hg : 0 ≤ criticalGaugeReal d r := by
    unfold criticalGaugeReal
    change 0 ≤ r^d*L*G
    exact mul_nonneg (mul_nonneg (pow_nonneg hr.le _) hL.le) hG0
  have hK : 0<criticalSparseDensityConstant d C :=
    critical_sparse_density_constant_pos d hC
  calc
    _ ≤ ENNReal.ofReal ((2*r)^d) *
        actualOccupationRationalCutoff ν x d (criticalSparseRadius (n+1)) p :=
      actual_rational_cutoff_controls_real_ball ν x d _ r p hr hl
    _ ≤ ENNReal.ofReal ((2*r)^d) *
        ENNReal.ofReal (4*criticalSparseMomentBudget C n*criticalTailMomentIndex n) :=
      mul_le_mul_left' hM _
    _ ≤ ENNReal.ofReal ((2*r)^d) *
        ENNReal.ofReal ((16*C*Real.exp 1/Real.log 2)*L*G) :=
      mul_le_mul_left' (ENNReal.ofReal_le_ofReal hBudget) _
    _ = _ := by
      rw [criticalDiameterGauge,ENNReal.toReal_ofReal hr.le,
        ← ENNReal.ofReal_mul (by positivity : 0≤(2*r)^d),
        ← ENNReal.ofReal_mul hK.le]
      congr 1
      unfold criticalSparseDensityConstant criticalGaugeReal
      change (2*r)^d*((16*C*Real.exp 1/Real.log 2)*L*G) =
        ((2:ℝ)^d*(16*C*Real.exp 1/Real.log 2))*(r^d*L*G)
      rw [mul_pow]
      ring

/-- The moment bridge now controls every smaller real ball on the actual
occupation-a.e. event, not just a subsequence of radii. -/
theorem actual_occupation_factorial_to_all_small_real_balls
    (P : Measure Ω) (ν : Measure T) [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    (x : Ω × T → X) (hx : Measurable x) (d : ℕ) (C : ℝ) (hC : 0<C)
    (hMoment : ∀ n m : ℕ, 0<m →
        (∫⁻ p, (actualOccupationRationalCutoff ν x d (criticalSparseRadius (n+1)) p)^m
          ∂occupationJointLaw P ν x) ≤
            (m.factorial:ℝ≥0∞)*(ENNReal.ofReal (criticalSparseMomentBudget C n))^m) :
    ∀ᵐ ω ∂P, ∀ᵐ y ∂occupationOf ν x ω, ∃ R : ℝ, 0<R ∧
      ∀ r : ℝ, 0<r → r<R → occupationOf ν x ω (EMetric.ball y (ENNReal.ofReal r)) ≤
        ENNReal.ofReal (criticalSparseDensityConstant d C)*criticalDiameterGauge d (ENNReal.ofReal r) := by
  have h := actual_occupation_factorial_moments_imply_eventual_cutoff P ν x hx
    (criticalSparseMomentBudget C) (fun n => by unfold criticalSparseMomentBudget; positivity)
    (fun n => actualOccupationRationalCutoff ν x d (criticalSparseRadius (n+1)))
    (fun n => actual_occupation_rational_cutoff_measurable ν x hx d _) hMoment
  filter_upwards [h] with ω hω
  filter_upwards [hω] with y hy
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hy
  refine ⟨criticalSparseRadius N,critical_sparse_radius_pos N,?_⟩
  intro r hr hru
  obtain ⟨n,hn,hl,hu⟩ := critical_sparse_window_exists N hr hru.le
  exact actual_occupation_bound_in_sparse_window ν x d C r (ω,y) n hC hr hl hu (hN n hn)

end
end CriticalRange
