import BoseActualCyclicPressure
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Matrix Matrix.Norms.Operator Topology
noncomputable section
namespace BoseTransfer
open Classical

abbrev ComplexBondParam := ℂ × ℂ × ℂ
abbrev CMat (Q : ℕ) := Matrix (SiteConfig Q) (SiteConfig Q) ℂ

def occupationPairs (n : ℕ) : ℝ := (n : ℝ) * ((n : ℝ)-1) / 2

def complexSiteFactor (Q : ℕ) (z : ComplexBondParam) (t : ℝ) : CMat Q :=
  Matrix.diagonal fun i => Complex.exp (-(t:ℂ) *
    (z.1 * occupationPairs i.val - z.2.1 * (i.val : ℂ)))

def complexWeightedLadder (Q : ℕ) (z : ComplexBondParam) (up : Bool) : CMat Q :=
  fun i j => z.2.2 * (ladder Q up i j : ℂ)

def complexHistoryWord (Q : ℕ) (z : ComplexBondParam) (t : ℝ) : List Event → CMat Q
  | [] => complexSiteFactor Q z (1-t)
  | e::es => complexHistoryWord Q z e.time es * complexWeightedLadder Q z e.up *
      complexSiteFactor Q z (e.time-t)

def complexCutoffHistoryKernel (Q : ℕ) (z : ComplexBondParam) (a b : BondHistory) : ℂ :=
  if Function.Injective (joinTimes a b) then
    (complexHistoryWord Q z 0 (joinEventsOn a b (Tuple.sort (joinTimes a b)))).trace else 0

def physicalComplexParameter (β U μ J : ℝ) : ComplexBondParam :=
  ((β*U : ℝ), (β*μ : ℝ), (Real.sqrt (β*J) : ℝ))

lemma occupationPairs_nonneg (n : ℕ) : 0 ≤ occupationPairs n := by
  cases n
  · simp [occupationPairs]
  · unfold occupationPairs
    rw [Nat.cast_succ,add_sub_cancel_right]
    positivity

lemma physical_site_quadratic (U μ : ℝ) (n : ℕ) :
    site U μ n = U * occupationPairs n - μ * n := by
  unfold site occupationPairs
  ring

theorem complex_factor_envelope (Q : ℕ) (z : ComplexBondParam)
    {A B t : ℝ} (ha : A ≤ z.1.re) (hb : z.2.1.re ≤ B) (ht : 0 ≤ t)
    (i j : SiteConfig Q) : ‖complexSiteFactor Q z t i j‖ ≤ factor Q 1 A B t i j := by
  by_cases h : i = j
  · subst j
    simp only [complexSiteFactor,factor,Matrix.diagonal_apply_eq,Complex.norm_exp,Complex.mul_re,
      Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,neg_zero,zero_mul,
      sub_zero,one_mul,neg_mul,Complex.natCast_re,Complex.natCast_im]
    rw [physical_site_quadratic]
    apply Real.exp_le_exp.mpr
    have h1 := mul_le_mul_of_nonneg_right ha (occupationPairs_nonneg i.val)
    have h2 := mul_le_mul_of_nonneg_right hb (show 0 ≤ (i.val : ℝ) by positivity)
    simpa only [mul_zero, sub_zero, neg_mul] using
      mul_le_mul_of_nonpos_left (sub_le_sub h1 h2) (neg_nonpos.mpr ht)
  · simp [complexSiteFactor,factor,Matrix.diagonal_apply_ne _ h]

theorem complex_ladder_envelope (Q : ℕ) (z : ComplexBondParam)
    {C : ℝ} (hc : ‖z.2.2‖ ≤ Real.sqrt C) (up : Bool) (i j : SiteConfig Q) :
    ‖complexWeightedLadder Q z up i j‖ ≤ (Real.sqrt ((1:ℝ)*C) • ladder Q up) i j := by
  rw [complexWeightedLadder,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (ladder_nonneg Q up i j),Matrix.smul_apply,smul_eq_mul,one_mul]
  exact mul_le_mul_of_nonneg_right hc (ladder_nonneg Q up i j)

theorem complex_matrix_mul_envelope {Q : ℕ} (X Y : CMat Q) (X' Y' : Mat (SiteConfig Q))
    (hX : ∀ i j, ‖X i j‖ ≤ X' i j) (hY : ∀ i j, ‖Y i j‖ ≤ Y' i j) :
    ∀ i j, ‖(X*Y) i j‖ ≤ (X'*Y') i j := by
  intro i j
  simp only [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul]
  exact mul_le_mul (hX i k) (hY k j) (norm_nonneg _) ((norm_nonneg _).trans (hX i k))

theorem complex_word_envelope (Q : ℕ) (z : ComplexBondParam)
    (A B C t : ℝ) (ha : A ≤ z.1.re) (hb : z.2.1.re ≤ B) (hc : ‖z.2.2‖ ≤ Real.sqrt C)
    (es : List Event) (horder : es.Pairwise chronologicalEvent)
    (hlo : ∀ e ∈ es, t ≤ e.time) (hhi : ∀ e ∈ es, e.time ≤ 1) (ht : t ≤ 1) :
    ∀ i j, ‖complexHistoryWord Q z t es i j‖ ≤ word Q 1 A B C t es i j := by
  induction es generalizing t with
  | nil => exact complex_factor_envelope Q z ha hb (sub_nonneg.mpr ht)
  | cons e es ih =>
    rw [complexHistoryWord,word]
    have he : e.time ≤ 1 := hhi e (List.mem_cons_self)
    have htail : ∀ f ∈ es, e.time ≤ f.time := fun f hf =>
      ((List.pairwise_cons.mp horder).1 f hf).le
    exact complex_matrix_mul_envelope _ _ _ _
      (complex_matrix_mul_envelope _ _ _ _
        (ih e.time (List.pairwise_cons.mp horder).2 htail
          (fun f hf => hhi f (List.mem_cons_of_mem _ hf)) he)
        (complex_ladder_envelope Q z hc e.up))
      (complex_factor_envelope Q z ha hb (sub_nonneg.mpr (hlo e List.mem_cons_self)))

theorem complex_pathKernel_envelope (Q : ℕ) (z : ComplexBondParam)
    (A B C : ℝ) (ha : A ≤ z.1.re) (hb : z.2.1.re ≤ B) (hc : ‖z.2.2‖ ≤ Real.sqrt C)
    (es : List Event) (hs : ordered es) :
    ‖(complexHistoryWord Q z 0 es).trace‖ ≤ pathKernel Q 1 A B C es := by
  unfold pathKernel Matrix.trace
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact complex_word_envelope Q z A B C 0 ha hb hc es hs.1
    (fun e he => (hs.2 e he).1.le) (fun e he => (hs.2 e he).2.le) zero_le_one i i

#print axioms complex_pathKernel_envelope
end BoseTransfer
