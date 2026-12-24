/-
Quantitative weak response at the fixed- and joint-field secant scales.
The external sheet envelope is the normalized original transport bound.
-/
import JelliumActualGroundTrialSlopes
import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Algebra.Order.Field

open Set Filter MeasureTheory
open scoped Topology

noncomputable section
namespace JelliumGroundResponse

/-- The input amplitude a is nonnegative, so a*sqrt(a) is a^(3/2). -/
def sheetEnvelope (R C a : ℝ) : ℝ := C*(a/R+a*Real.sqrt a/Real.sqrt R)
def fourthRoot (a : ℝ) : ℝ := Real.sqrt (Real.sqrt a)

theorem fourthRoot_sq (a : ℝ) : fourthRoot a ^ 2 = Real.sqrt a :=
  Real.sq_sqrt (Real.sqrt_nonneg a)

theorem fourthRoot_four {a : ℝ} (ha : 0 ≤ a) : fourthRoot a ^ 4 = a := by
  calc
    _ = (fourthRoot a ^ 2)^2 := by ring
    _ = a := by rw [fourthRoot_sq,Real.sq_sqrt ha]

theorem fourthRoot_ge_one {a : ℝ} (ha : 1 ≤ a) : 1 ≤ fourthRoot a := by
  simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (Real.sqrt_le_sqrt ha)

theorem sheetEnvelope_mono {R C a b : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (ha : 0 ≤ a) (hab : a ≤ b) : sheetEnvelope R C a ≤ sheetEnvelope R C b := by
  have hS : a * Real.sqrt a ≤ b * Real.sqrt b :=
    mul_le_mul hab (Real.sqrt_le_sqrt hab) (Real.sqrt_nonneg a) (ha.trans hab)
  unfold sheetEnvelope
  exact mul_le_mul_of_nonneg_left
    (add_le_add (div_le_div_of_nonneg_right hab hR.le)
      (div_le_div_of_nonneg_right hS (Real.sqrt_nonneg R))) hC

private theorem sq_le_four_of_one_le {z : ℝ} (hz : 1 ≤ z) : z^2 ≤ z^4 := by
  have h1 : 0 ≤ (z-1)*(z+1) := mul_nonneg (sub_nonneg.2 hz) (by linarith)
  have h2 : 0 ≤ z^2-1 := by nlinarith only [h1]
  nlinarith only [mul_nonneg (sq_nonneg z) h2]

private theorem fourthRoot_sq_le_base {a : ℝ} (ha : 1 ≤ a) :
    fourthRoot a^2 ≤ a := by
  have h := sq_le_four_of_one_le (fourthRoot_ge_one ha)
  simpa only [fourthRoot_four (zero_le_one.trans ha)] using h

private theorem sheet_envelope_fixed_scale {R C A : ℝ} (hR : 1 ≤ R)
    (hC : 0 ≤ C) (hA : 0 ≤ A) :
    sheetEnvelope R C A ≤ (C*A*(1+Real.sqrt A))/(fourthRoot R)^2 := by
  have hz : 0 < fourthRoot R := zero_lt_one.trans_le (fourthRoot_ge_one hR)
  have hp : A/R ≤ A/(fourthRoot R)^2 :=
    div_le_div_of_nonneg_left hA (pow_pos hz 2) (fourthRoot_sq_le_base hR)
  unfold sheetEnvelope
  rw [← fourthRoot_sq R]
  exact (mul_le_mul_of_nonneg_left (add_le_add_right hp _) hC).trans_eq (by ring)

private theorem sheet_envelope_joint_scale {R C a : ℝ} (hR : 0 < R)
    (hC : 0 ≤ C) (ha : 0 < a) (hM : 1 ≤ R*a) :
    sheetEnvelope R C (2*a) ≤
      (2*C*a^2*(1+Real.sqrt 2))/(fourthRoot (R*a))^2 := by
  let z := fourthRoot (R*a)
  have hz : 0 < z := zero_lt_one.trans_le (fourthRoot_ge_one hM)
  have hZ4 : z^4 = R*a := fourthRoot_four (mul_nonneg hR.le ha.le)
  have hZ2 : z^2 = Real.sqrt R * Real.sqrt a := by
    rw [show z^2 = Real.sqrt (R*a) from fourthRoot_sq (R*a),Real.sqrt_mul hR.le]
  have hRa : (2*a)/R = 2*a^2/z^4 := by
    rw [hZ4]
    field_simp [hR.ne',ha.ne'] <;> ring
  have hRatio : Real.sqrt (2*a)/Real.sqrt R = a*Real.sqrt 2/z^2 := by
    apply (div_eq_div_iff (Real.sqrt_pos.2 hR).ne' (pow_ne_zero 2 hz.ne')).2
    rw [hZ2,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    calc
      _ = (Real.sqrt a)^2 * Real.sqrt 2 * Real.sqrt R := by ring
      _ = _ := by rw [Real.sq_sqrt ha.le]
  have hRs : (2*a)*Real.sqrt (2*a)/Real.sqrt R = 2*a^2*Real.sqrt 2/z^2 := by
    rw [mul_div_assoc,hRatio]
    ring
  have hPow : z^2 ≤ z^4 :=
    sq_le_four_of_one_le (fourthRoot_ge_one hM)
  have h1 : 2*a^2/z^4 ≤ 2*a^2/z^2 :=
    div_le_div_of_nonneg_left (by positivity) (pow_pos hz 2) hPow
  change C*((2*a)/R+(2*a)*Real.sqrt (2*a)/Real.sqrt R) ≤ _
  rw [hRa,hRs]
  exact (mul_le_mul_of_nonneg_left (add_le_add_right h1 _) hC).trans_eq (by
    change C*(2*a^2/z^2+2*a^2*Real.sqrt 2/z^2) = 2*C*a^2*(1+Real.sqrt 2)/z^2
    ring)

/-- Fixed-field response for every minimizing state with the R^(-1/4) rate. -/
theorem actual_fixed_field_weak_screening {U : Type*} (q : U → ℝ)
    (n : U → Measure Space) (R : ℝ) (hR : 1 ≤ R)
    (F G : Space → ℝ) (b : Measure Space) (A B : Space → Space)
    (t T C : ℝ) (ht : |t| ≤ T) (hC : 0 ≤ C) (u : U)
    (hg : fieldForm q n (scaleProfile R F) (scaleProfile R G) t 0 u =
      groundInf q n (scaleProfile R F) (scaleProfile R G) t 0)
    (hB : ∀ s, |s| ≤ 1 →
      BddBelow (range (fieldForm q n (scaleProfile R F) (scaleProfile R G) t s)))
    (hE : ∀ s, |s| ≤ 1 →
      |centered q n R F G b t s-conductorQuadratic A B t s| ≤ sheetEnvelope R C (|t| + |s|)) :
    |weakResponse R G (n u) b-conductorSlope A B t| ≤
      (|conductorCurvature B| + 2*C*(T+1)*(1+Real.sqrt (T+1)))/fourthRoot R := by
  let z := fourthRoot R
  let h := 1/z
  let D := C*(T+1)*(1+Real.sqrt (T+1))
  have hT : 0 ≤ T := (abs_nonneg _).trans ht
  have hz1 : 1 ≤ z := fourthRoot_ge_one hR
  have hz : 0 < z := zero_lt_one.trans_le hz1
  have hh : 0 < h := div_pos zero_lt_one hz
  have hh1 : h ≤ 1 := (div_le_iff₀ hz).2 (by simpa only [one_mul] using hz1)
  have hAll (s : ℝ) (hs : |s| ≤ 1) :
      |centered q n R F G b t s-conductorQuadratic A B t s| ≤ D/z^2 :=
    (hE s hs).trans ((sheetEnvelope_mono (zero_lt_one.trans_le hR) hC
      (add_nonneg (abs_nonneg _) (abs_nonneg _)) (add_le_add ht hs)).trans
      (sheet_envelope_fixed_scale hR hC (by linarith : 0 ≤ T+1)))
  have hP : |h| ≤ 1 := by rwa [abs_of_pos hh]
  have hM : |-h| ≤ 1 := by rwa [abs_neg,abs_of_pos hh]
  refine (actual_two_sided_ground_response q n R (zero_lt_one.trans_le hR)
    F G b A B t h (D/z^2) (D/z^2) hh u hg
    (hB h hP) (hB (-h) hM) (hAll 0 (by simp)) (hAll h hP) (hAll (-h) hM)).trans_eq ?_
  change (1/z)* |conductorCurvature B| + (D/z^2+D/z^2)/(1/z) =
    (|conductorCurvature B| + 2*C*(T+1)*(1+Real.sqrt (T+1)))/z
  dsimp only [D]
  field_simp [hz.ne'] <;> ring

/-- After dividing by |t|, the variable-field error is controlled by
(R |t|)^(-1/4) at the original proportional secant scale. -/
theorem actual_joint_field_weak_screening {U : Type*} (q : U → ℝ)
    (n : U → Measure Space) (R : ℝ) (hR : 0 < R)
    (F G : Space → ℝ) (b : Measure Space) (A B : Space → Space)
    (t C : ℝ) (ht : 0 < |t|) (hM : 1 ≤ R* |t|) (hC : 0 ≤ C) (u : U)
    (hg : fieldForm q n (scaleProfile R F) (scaleProfile R G) t 0 u =
      groundInf q n (scaleProfile R F) (scaleProfile R G) t 0)
    (hB : ∀ s, |s| ≤ |t| →
      BddBelow (range (fieldForm q n (scaleProfile R F) (scaleProfile R G) t s)))
    (hE : ∀ s, |s| ≤ |t| →
      |centered q n R F G b t s-conductorQuadratic A B t s| ≤ sheetEnvelope R C (|t| + |s|)) :
    |weakResponse R G (n u) b-conductorSlope A B t| ≤
      |t| * (|conductorCurvature B| + 4*C*(1+Real.sqrt 2))/fourthRoot (R* |t|) := by
  let a := |t|
  let z := fourthRoot (R*a)
  let h := a/z
  let D := 2*C*(1+Real.sqrt 2)
  have hz1 : 1 ≤ z := fourthRoot_ge_one hM
  have hz : 0 < z := zero_lt_one.trans_le hz1
  have hh : 0 < h := div_pos ht hz
  have hha : h ≤ a := (div_le_iff₀ hz).2 (by
    have he := mul_le_mul_of_nonneg_left hz1 (abs_nonneg t)
    simpa only [mul_one] using he)
  have hAll (s : ℝ) (hs : |s| ≤ a) :
      |centered q n R F G b t s-conductorQuadratic A B t s| ≤ D*a^2/z^2 := by
    refine (hE s hs).trans ((sheetEnvelope_mono hR hC
      (add_nonneg (abs_nonneg _) (abs_nonneg _)) (show a+ |s| ≤ 2*a by linarith)).trans ?_)
    exact (sheet_envelope_joint_scale hR hC ht hM).trans_eq (by
      change 2*C*a^2*(1+Real.sqrt 2)/z^2 = D*a^2/z^2
      dsimp only [D]
      ring)
  have hP : |h| ≤ a := by rwa [abs_of_pos hh]
  have hN : |-h| ≤ a := by rwa [abs_neg,abs_of_pos hh]
  refine (actual_two_sided_ground_response q n R hR F G b A B t h
    (D*a^2/z^2) (D*a^2/z^2) hh u hg (hB h hP) (hB (-h) hN)
    (hAll 0 (by simpa only [abs_zero] using ht.le)) (hAll h hP) (hAll (-h) hN)).trans_eq ?_
  change (a/z)* |conductorCurvature B| + (D*a^2/z^2+D*a^2/z^2)/(a/z) =
    a*(|conductorCurvature B| + 4*C*(1+Real.sqrt 2))/z
  dsimp only [D]
  field_simp [hz.ne',ht.ne'] <;> ring

end JelliumGroundResponse

#print axioms JelliumGroundResponse.actual_fixed_field_weak_screening
#print axioms JelliumGroundResponse.actual_joint_field_weak_screening
