import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
An operator-theoretic core for the real-L² periodic Benjamin–Ono zero-dispersion
argument. A common scalar weak limit for single propagators does not itself
give a limit for products. The rank-one shift Duhamel identity does: one moves
the first backward shift to a fixed test or removes it under an oriented
integral. Both branches leave a strictly shorter word of shifts.

The spectral weak-limit identification, derivation of the Duhamel identity
for the unbounded operators, and final identification with the PDE profile
are not assumptions discharged in this module.
-/

open Filter MeasureTheory
open scoped Topology Interval

noncomputable section

namespace BOFiniteWordWeakLimit

/-- On analytic polynomial basis columns the Toeplitz/backward-shift
commutator is zero except at the vacuum column, which has the negative sign. -/
theorem toeplitz_backward_shift_columns (c : ℤ → ℂ) (k n : ℕ) :
    ((if n = 0 then 0 else c ((k : ℤ) - ((n - 1 : ℕ) : ℤ))) -
      c (((k + 1 : ℕ) : ℤ) - (n : ℤ))) =
      if n = 0 then -c ((k : ℤ) + 1) else 0 := by
  by_cases hn : n = 0
  · subst n
    simp
  · have h : (k : ℤ) - ((n - 1 : ℕ) : ℤ) =
        ((k + 1 : ℕ) : ℤ) - (n : ℤ) := by omega
    simp only [if_neg hn, h, sub_self]

section Words

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

local notation "Test" => E →L[ℂ] ℂ
local notation "Op" => E →L[ℂ] E

/-- The families in the application satisfy these bounds with unitary propagators,
unit-modulus scalar phases, and the convergent vacuum correction. -/
structure Regulator (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (gStar : E) where
  U : ℕ → ℝ → E →L[ℂ] E
  phase : ℕ → ℝ → ℂ
  g : ℕ → E
  gBound : ℝ
  propNorm : ∀ n t, ‖U n t‖ ≤ 1
  propGroup : ∀ n t s x, U n t (U n s x) = U n (t + s) x
  propContinuous : ∀ n x, Continuous (fun t => U n t x)
  phaseNorm : ∀ n t, ‖phase n t‖ ≤ 1
  phaseContinuous : ∀ n, Continuous (phase n)
  phaseLimit : ∀ t, Tendsto (fun n => phase n t) atTop (𝓝 1)
  gNorm : ∀ n, ‖g n‖ ≤ gBound
  gLimit : Tendsto g atTop (𝓝 gStar)

def ScalarWeakLimit {gStar : E} (R : Regulator E gStar)
    (W : ℝ → E → Test → ℂ) : Prop :=
  ∀ t x f, Tendsto (fun n => f (R.U n t x)) atTop (𝓝 (W t x f))

/-- The exact scalar rank-one Duhamel identity. A complex-linear test is
used so the formula never depends on an inner-product argument convention. -/
def ScalarRankOneDuhamel {gStar : E} (R : Regulator E gStar) (B : Op) (vacuum : Test) : Prop :=
  ∀ (n : ℕ) (t : ℝ) (x : E) (f : Test),
    f (R.U n t (B x)) =
      R.phase n t * (f.comp B) (R.U n t x) +
        Complex.I * (∫ s in (0 : ℝ)..t,
          R.phase n (t - s) * vacuum (R.U n (t - s) x) * f (R.U n s (R.g n)))

/-- U(t) B U(s₁) ... B U(sᵣ) applied to x. -/
def wordVector (U : ℝ → Op) (B : Op) (x : E) : List ℝ → ℝ → E
  | [], t => U t x
  | s :: rest, t => U t (B (wordVector U B x rest s))

private theorem apply_contraction (B : Op) (hB : ‖B‖ ≤ 1) (x : E) : ‖B x‖ ≤ ‖x‖ :=
  (B.le_opNorm x).trans (by simpa only [one_mul] using
    mul_le_mul_of_nonneg_right hB (norm_nonneg x))

private theorem wordVector_bound {gStar : E} (R : Regulator E gStar) (B : Op)
    (hB : ‖B‖ ≤ 1) (n : ℕ) (x : E) (times : List ℝ) :
    ∀ t, ‖wordVector (R.U n) B x times t‖ ≤ ‖x‖ := by
  induction times with
  | nil =>
    intro t
    exact apply_contraction (R.U n t) (R.propNorm n t) x
  | cons s rest ih =>
    intro t
    let y := wordVector (R.U n) B x rest s
    exact (apply_contraction (R.U n t) (R.propNorm n t) (B y)).trans
      ((apply_contraction B hB y).trans (ih s))

private theorem wordVector_time_continuous {gStar : E} (R : Regulator E gStar)
    (B : Op) (n : ℕ) (x : E) (times : List ℝ) :
    Continuous (wordVector (R.U n) B x times) := by
  cases times with
  | nil => exact R.propContinuous n x
  | cons s rest => exact R.propContinuous n (B (wordVector (R.U n) B x rest s))

private theorem absorb_prop {gStar : E} (R : Regulator E gStar) (B : Op)
    (n : ℕ) (x : E) (times : List ℝ) (t s : ℝ) :
    R.U n t (wordVector (R.U n) B x times s) = wordVector (R.U n) B x times (t + s) := by
  cases times with
  | nil => exact R.propGroup n t s x
  | cons a rest => exact R.propGroup n t s (B (wordVector (R.U n) B x rest a))

private theorem moving_vacuum_limit {gStar : E} (R : Regulator E gStar)
    {W : ℝ → E → Test → ℂ} (hW : ScalarWeakLimit R W) (s : ℝ) (f : Test) :
    Tendsto (fun n => f (R.U n s (R.g n))) atTop (𝓝 (W s gStar f)) := by
  have hconst : Tendsto (fun _ : ℕ => gStar) atTop (𝓝 gStar) := tendsto_const_nhds
  have hdiff : Tendsto (fun n => R.g n - gStar) atTop (𝓝 (0 : E)) := by
    simpa only [sub_self] using R.gLimit.sub hconst
  have hscale : Tendsto (fun n => ‖f‖ * ‖R.g n - gStar‖) atTop (𝓝 (0 : ℝ)) := by
    have hfc : Tendsto (fun _ : ℕ => ‖f‖) atTop (𝓝 ‖f‖) := tendsto_const_nhds
    simpa only [norm_zero, mul_zero] using hfc.mul hdiff.norm
  have hsmall :
      Tendsto (fun n => f (R.U n s (R.g n)) - f (R.U n s gStar)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' ?_ hscale
    refine Filter.Eventually.of_forall fun n => ?_
    rw [← map_sub, ← map_sub]
    exact (f.le_opNorm _).trans <|
      mul_le_mul_of_nonneg_left (apply_contraction (R.U n s) (R.propNorm n s) _) (norm_nonneg f)
  have hsum : Tendsto (fun n =>
      (f (R.U n s (R.g n)) - f (R.U n s gStar)) + f (R.U n s gStar))
      atTop (𝓝 (W s gStar f)) := by
    simpa only [zero_add] using hsmall.add (hW s gStar f)
  exact hsum.congr' (Filter.Eventually.of_forall fun _ => sub_add_cancel _ _)

/-- A single regulator-independent limit functional computed by decreasing
the number of shifts. No weak operator is multiplied by another weak limit. -/
def wordLimit (W : ℝ → E → Test → ℂ) (B : Op) (vacuum : Test) (gStar x : E) :
    List ℝ → ℝ → Test → ℂ
  | [], t, f => W t x f
  | a :: rest, t, f =>
    wordLimit W B vacuum gStar x rest (t + a) (f.comp B) +
      Complex.I * (∫ s in (0 : ℝ)..t,
        wordLimit W B vacuum gStar x rest (t - s + a) vacuum * W s gStar f)

def wordIntegrand {gStar : E} (R : Regulator E gStar) (B : Op) (vacuum f : Test)
    (x : E) (rest : List ℝ) (a t : ℝ) (n : ℕ) (s : ℝ) : ℂ :=
  R.phase n (t - s) * vacuum (wordVector (R.U n) B x rest (t - s + a)) *
    f (R.U n s (R.g n))

private theorem wordIntegrand_continuous {gStar : E} (R : Regulator E gStar)
    (B : Op) (vacuum f : Test) (x : E) (rest : List ℝ) (a t : ℝ) (n : ℕ) :
    Continuous (wordIntegrand R B vacuum f x rest a t n) := by
  have hminus : Continuous (fun s : ℝ => t - s) := continuous_const.sub continuous_id
  have harg : Continuous (fun s : ℝ => t - s + a) := hminus.add continuous_const
  exact (((R.phaseContinuous n).comp hminus).mul
    (vacuum.continuous.comp ((wordVector_time_continuous R B n x rest).comp harg))).mul
      (f.continuous.comp (R.propContinuous n (R.g n)))

private theorem wordIntegrand_bound {gStar : E} (R : Regulator E gStar)
    (B : Op) (hB : ‖B‖ ≤ 1) (vacuum f : Test) (x : E) (rest : List ℝ)
    (a t : ℝ) (n : ℕ) (s : ℝ) :
    ‖wordIntegrand R B vacuum f x rest a t n s‖ ≤
      (‖vacuum‖ * ‖x‖) * (‖f‖ * R.gBound) := by
  let u := vacuum (wordVector (R.U n) B x rest (t - s + a))
  let v := f (R.U n s (R.g n))
  have hu : ‖u‖ ≤ ‖vacuum‖ * ‖x‖ :=
    (vacuum.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (wordVector_bound R B hB n x rest (t - s + a)) (norm_nonneg vacuum))
  have hv : ‖v‖ ≤ ‖f‖ * R.gBound :=
    (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((apply_contraction (R.U n s) (R.propNorm n s) _).trans (R.gNorm n)) (norm_nonneg f))
  change ‖R.phase n (t - s) * u * v‖ ≤ _
  rw [norm_mul, norm_mul]
  calc
    _ ≤ (1 * ‖u‖) * ‖v‖ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (R.phaseNorm n (t - s)) (norm_nonneg u)) (norm_nonneg v)
    _ ≤ (1 * (‖vacuum‖ * ‖x‖)) * ‖v‖ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu zero_le_one) (norm_nonneg v)
    _ ≤ (1 * (‖vacuum‖ * ‖x‖)) * (‖f‖ * R.gBound) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ = _ := by simp only [one_mul]

private theorem first_shift_recursion {gStar : E} (R : Regulator E gStar)
    (B : Op) (vacuum : Test) (hD : ScalarRankOneDuhamel R B vacuum)
    (rest : List ℝ) (a t : ℝ) (x : E) (f : Test) (n : ℕ) :
    f (wordVector (R.U n) B x (a :: rest) t) =
      R.phase n t * (f.comp B) (wordVector (R.U n) B x rest (t + a)) +
        Complex.I * (∫ s in (0 : ℝ)..t, wordIntegrand R B vacuum f x rest a t n s) := by
  change f (R.U n t (B (wordVector (R.U n) B x rest a))) = _
  rw [hD n t (wordVector (R.U n) B x rest a) f]
  simp only [wordIntegrand, absorb_prop]

/-- Every alternating shift/propagator word has the common recursively determined
scalar weak limit. The induction passes to the limit under genuinely oriented
interval integrals, so t is not required to be nonnegative. -/
theorem finite_weak_word_of_rank_one_duhamel
    {gStar : E} (R : Regulator E gStar) (B : Op) (hB : ‖B‖ ≤ 1) (vacuum : Test)
    (W : ℝ → E → Test → ℂ) (hW : ScalarWeakLimit R W)
    (hD : ScalarRankOneDuhamel R B vacuum) (x : E) (times : List ℝ) :
    ∀ t f, Tendsto (fun n => f (wordVector (R.U n) B x times t)) atTop
      (𝓝 (wordLimit W B vacuum gStar x times t f)) := by
  induction times with
  | nil =>
    intro t f
    exact hW t x f
  | cons a rest ih =>
    intro t f
    let F : ℕ → ℝ → ℂ := wordIntegrand R B vacuum f x rest a t
    let G : ℝ → ℂ := fun s =>
      wordLimit W B vacuum gStar x rest (t - s + a) vacuum * W s gStar f
    have hlim (s : ℝ) : Tendsto (fun n => F n s) atTop (𝓝 (G s)) := by
      dsimp [F, G, wordIntegrand]
      simpa only [one_mul] using
        ((R.phaseLimit (t - s)).mul (ih (t - s + a) vacuum)).mul (moving_vacuum_limit R hW s f)
    have hI : Tendsto (fun n => ∫ s in (0 : ℝ)..t, F n s) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, G s)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (μ := volume) (a := 0) (b := t)
        (fun _ : ℝ => (‖vacuum‖ * ‖x‖) * (‖f‖ * R.gBound)) ?_ ?_ ?_ ?_
      · exact Filter.Eventually.of_forall fun n =>
          (wordIntegrand_continuous R B vacuum f x rest a t n).aestronglyMeasurable
      · exact Filter.Eventually.of_forall fun n => Filter.Eventually.of_forall fun s _ =>
          wordIntegrand_bound R B hB vacuum f x rest a t n s
      · exact intervalIntegrable_const
      · exact Filter.Eventually.of_forall fun s _ => hlim s
    have hci : Tendsto (fun _ : ℕ => Complex.I) atTop (𝓝 Complex.I) := tendsto_const_nhds
    have hsum :
        Tendsto (fun n => R.phase n t * (f.comp B) (wordVector (R.U n) B x rest (t + a)) +
          Complex.I * (∫ s in (0 : ℝ)..t, F n s)) atTop
          (𝓝 (wordLimit W B vacuum gStar x (a :: rest) t f)) := by
      simpa only [one_mul, wordLimit, G] using
        ((R.phaseLimit t).mul (ih (t + a) (f.comp B))).add (hci.mul hI)
    have heq : (fun n => f (wordVector (R.U n) B x (a :: rest) t)) =
        fun n => R.phase n t * (f.comp B) (wordVector (R.U n) B x rest (t + a)) +
          Complex.I * (∫ s in (0 : ℝ)..t, F n s) :=
      funext (first_shift_recursion R B vacuum hD rest a t x f)
    rw [heq]
    exact hsum

private theorem wordVector_sub (U : ℝ → Op) (B : Op) (x y : E) (ts : List ℝ) :
    ∀ t, wordVector U B (x - y) ts t = wordVector U B x ts t - wordVector U B y ts t := by
  induction ts with
  | nil =>
    intro t
    exact map_sub (U t) x y
  | cons s rest ih =>
    intro t
    simp only [wordVector, ih s, map_sub]

/-- The initial Hardy vector may converge in norm rather than stay fixed,
as happens for genuine bounded-symbol truncations. -/
theorem finite_weak_word_with_strongly_varying_input
    {gStar : E} (R : Regulator E gStar) (B : Op) (hB : ‖B‖ ≤ 1) (vacuum : Test)
    (W : ℝ → E → Test → ℂ) (hW : ScalarWeakLimit R W)
    (hD : ScalarRankOneDuhamel R B vacuum) (x : ℕ → E) (xStar : E)
    (hx : Tendsto x atTop (𝓝 xStar)) (times : List ℝ) (t : ℝ) (f : Test) :
    Tendsto (fun n => f (wordVector (R.U n) B (x n) times t)) atTop
      (𝓝 (wordLimit W B vacuum gStar xStar times t f)) := by
  have hc : Tendsto (fun _ : ℕ => xStar) atTop (𝓝 xStar) := tendsto_const_nhds
  have hx' : Tendsto (fun n => x n - xStar) atTop (𝓝 (0 : E)) := by
    simpa only [sub_self] using hx.sub hc
  have hf' : Tendsto (fun _ : ℕ => ‖f‖) atTop (𝓝 ‖f‖) := tendsto_const_nhds
  have hscale : Tendsto (fun n => ‖f‖ * ‖x n - xStar‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [norm_zero, mul_zero] using hf'.mul hx'.norm
  let p : ℕ → ℂ := fun n => f (wordVector (R.U n) B (x n) times t)
  let q : ℕ → ℂ := fun n => f (wordVector (R.U n) B xStar times t)
  have hsmall : Tendsto (fun n => p n - q n) atTop (𝓝 0) := by
    apply squeeze_zero_norm' ?_ hscale
    refine Filter.Eventually.of_forall fun n => ?_
    dsimp only [p, q]
    rw [← map_sub, ← wordVector_sub]
    exact (f.le_opNorm _).trans <| mul_le_mul_of_nonneg_left
      (wordVector_bound R B hB n (x n - xStar) times t) (norm_nonneg f)
  have hq : Tendsto q atTop (𝓝 (wordLimit W B vacuum gStar xStar times t f)) :=
    finite_weak_word_of_rank_one_duhamel R B hB vacuum W hW hD xStar times t f
  have hsum : Tendsto (fun n => p n - q n + q n) atTop
      (𝓝 (wordLimit W B vacuum gStar xStar times t f)) := by
    simpa only [zero_add] using hsmall.add hq
  exact hsum.congr' (Filter.Eventually.of_forall fun _ => sub_add_cancel _ _)

/-- In particular two regulator families, with the same one-propagator weak
limit and the same limiting rank-one correction, produce the same weak word. -/
theorem two_regulators_same_weak_word
    {gStar : E} (R₁ R₂ : Regulator E gStar) (B : Op) (hB : ‖B‖ ≤ 1) (vacuum : Test)
    (W : ℝ → E → Test → ℂ) (hW₁ : ScalarWeakLimit R₁ W) (hW₂ : ScalarWeakLimit R₂ W)
    (hD₁ : ScalarRankOneDuhamel R₁ B vacuum) (hD₂ : ScalarRankOneDuhamel R₂ B vacuum)
    (x₁ x₂ : ℕ → E) (xStar : E)
    (hx₁ : Tendsto x₁ atTop (𝓝 xStar)) (hx₂ : Tendsto x₂ atTop (𝓝 xStar))
    (times : List ℝ) (t : ℝ) (f : Test) :
    ∃ limit : ℂ,
      Tendsto (fun n => f (wordVector (R₁.U n) B (x₁ n) times t)) atTop (𝓝 limit) ∧
      Tendsto (fun n => f (wordVector (R₂.U n) B (x₂ n) times t)) atTop (𝓝 limit) :=
  ⟨wordLimit W B vacuum gStar xStar times t f,
    finite_weak_word_with_strongly_varying_input R₁ B hB vacuum W hW₁ hD₁ x₁ xStar hx₁ times t f,
    finite_weak_word_with_strongly_varying_input R₂ B hB vacuum W hW₂ hD₂ x₂ xStar hx₂ times t f⟩

/-- The physical positive-mode formula uses an iteration of U(t) followed by B. -/
def repeatedPropagatorShift (U : ℝ → Op) (B : Op) (t : ℝ) (x : E) : ℕ → E
  | 0 => x
  | m + 1 => U t (B (repeatedPropagatorShift U B t x m))

private theorem repeat_shift_word (U : ℝ → Op) (B : Op) (t : ℝ) (x : E)
    (h0 : U 0 x = x) (m : ℕ) :
    repeatedPropagatorShift U B t x (m + 1) =
      wordVector U B x (List.replicate m t ++ [0]) t := by
  induction m with
  | zero => simp only [List.replicate_zero, List.nil_append, repeatedPropagatorShift, wordVector, h0]
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append]
    exact congrArg (fun y => U t (B y)) ih

/-- Common limits for the repeated shift words in the nonzero Fourier modes.
The vanishing regulator phase may be present in the first family only. -/
theorem two_regulators_same_positive_mode_word
    {gStar : E} (R₁ R₂ : Regulator E gStar) (B : Op) (hB : ‖B‖ ≤ 1) (vacuum : Test)
    (W : ℝ → E → Test → ℂ) (hW₁ : ScalarWeakLimit R₁ W) (hW₂ : ScalarWeakLimit R₂ W)
    (hD₁ : ScalarRankOneDuhamel R₁ B vacuum) (hD₂ : ScalarRankOneDuhamel R₂ B vacuum)
    (h0₁ : ∀ n x, R₁.U n 0 x = x) (h0₂ : ∀ n x, R₂.U n 0 x = x)
    (x₁ x₂ : ℕ → E) (xStar : E) (hx₁ : Tendsto x₁ atTop (𝓝 xStar))
    (hx₂ : Tendsto x₂ atTop (𝓝 xStar)) (m : ℕ) (t : ℝ) (f : Test)
    (phase : ℕ → ℂ) (hphase : Tendsto phase atTop (𝓝 1)) :
    ∃ lim : ℂ,
      Tendsto (fun n => phase n * f (repeatedPropagatorShift (R₁.U n) B t (x₁ n) (m + 1)))
        atTop (𝓝 lim) ∧
      Tendsto (fun n => f (repeatedPropagatorShift (R₂.U n) B t (x₂ n) (m + 1)))
        atTop (𝓝 lim) := by
  obtain ⟨lim, h₁, h₂⟩ := two_regulators_same_weak_word R₁ R₂ B hB vacuum W hW₁ hW₂
    hD₁ hD₂ x₁ x₂ xStar hx₁ hx₂ (List.replicate m t ++ [0]) t f
  refine ⟨lim, ?_, ?_⟩
  · have hr : ∀ n, repeatedPropagatorShift (R₁.U n) B t (x₁ n) (m + 1) =
        wordVector (R₁.U n) B (x₁ n) (List.replicate m t ++ [0]) t :=
      fun n => repeat_shift_word (R₁.U n) B t (x₁ n) (h0₁ n (x₁ n)) m
    simpa only [one_mul, hr] using hphase.mul h₁
  · have hr : ∀ n, repeatedPropagatorShift (R₂.U n) B t (x₂ n) (m + 1) =
        wordVector (R₂.U n) B (x₂ n) (List.replicate m t ++ [0]) t :=
      fun n => repeat_shift_word (R₂.U n) B t (x₂ n) (h0₂ n (x₂ n)) m
    simpa only [hr] using h₂

end Words
end BOFiniteWordWeakLimit

#print axioms BOFiniteWordWeakLimit.toeplitz_backward_shift_columns
#print axioms BOFiniteWordWeakLimit.finite_weak_word_of_rank_one_duhamel
#print axioms BOFiniteWordWeakLimit.finite_weak_word_with_strongly_varying_input
#print axioms BOFiniteWordWeakLimit.two_regulators_same_weak_word
#print axioms BOFiniteWordWeakLimit.two_regulators_same_positive_mode_word
