import BaurKummerCoefficients
import Mathlib.Analysis.Calculus.SmoothSeries
noncomputable section
open Real Set Filter
open scoped Topology
namespace BaurAnnulus
set_option maxHeartbeats 800000

def baurSeries (c : ℕ→ℝ) (x : ℝ) : ℝ := ∑' k : ℕ,c k*x^k
def baurSeriesDiff (c : ℕ→ℝ) (k : ℕ) : ℝ := ((k:ℝ)+1)*c (k+1)
def BaurFactorialBound (c : ℕ→ℝ) : Prop := ∀ k, |c k|≤(Nat.factorial k:ℝ)⁻¹

theorem baur_factorial_bound_diff {c : ℕ→ℝ} (hc : BaurFactorialBound c) :
    BaurFactorialBound (baurSeriesDiff c) := by
  intro k
  unfold baurSeriesDiff
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤(k:ℝ)+1)]
  calc
    ((k:ℝ)+1)*|c (k+1)|≤((k:ℝ)+1)*(Nat.factorial (k+1):ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left (hc _) (by positivity)
    _ = _ := by
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
      field_simp

theorem baur_series_term_bound {c : ℕ→ℝ} (hc : BaurFactorialBound c)
    {x R : ℝ} (hR : 0≤R) (hx : |x|≤R) (k : ℕ) :
    ‖c k*x^k‖≤R^k/(Nat.factorial k:ℝ) := by
  rw [Real.norm_eq_abs,abs_mul,abs_pow,div_eq_mul_inv,mul_comm (R^k)]
  exact mul_le_mul (hc k) (pow_le_pow_left₀ (abs_nonneg _) hx _) (by positivity) (by positivity)

theorem baur_series_summable {c : ℕ→ℝ} (hc : BaurFactorialBound c) (x : ℝ) :
    Summable (fun k : ℕ=>c k*x^k) :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial |x|)
    (baur_series_term_bound hc (abs_nonneg _) le_rfl)

theorem baur_series_hasDerivAt {c : ℕ→ℝ} (hc : BaurFactorialBound c) (x : ℝ) :
    HasDerivAt (baurSeries c) (baurSeries (baurSeriesDiff c) x) x := by
  let R := |x|+1
  have hR : 0<R := by dsimp [R]; positivity
  have hx : x∈Ioo (-R) R := by
    have H : |x|<R := by dsimp [R]; linarith
    exact abs_lt.mp H
  have h0 : (0:ℝ)∈Ioo (-R) R := by constructor <;> linarith
  let f (k : ℕ) (y : ℝ) := c (k+1)*y^(k+1)
  let f' (k : ℕ) (y : ℝ) := baurSeriesDiff c k*y^k
  have hd (k : ℕ) (y : ℝ) (_ : y∈Ioo (-R) R) : HasDerivAt (f k) (f' k y) y := by
    have H := ((hasDerivAt_id y).pow (k+1)).const_mul (c (k+1))
    simpa [f,f',baurSeriesDiff,Nat.cast_add, mul_left_comm,mul_assoc,mul_comm] using H
  have hD := baur_factorial_bound_diff hc
  have H : HasDerivAt (fun y=>∑' k,f k y) (∑' k,f' k x) x := by
    apply hasDerivAt_tsum_of_isPreconnected (Real.summable_pow_div_factorial R) isOpen_Ioo
      (convex_Ioo (-R) R).isPreconnected hd ?_ h0 ?_ hx
    · intro k y hy
      have hy' : |y|≤R := (abs_lt.mpr hy).le
      exact baur_series_term_bound hD hR.le hy' k
    · have E : (fun k=>f k 0) = (fun _ : ℕ=>(0:ℝ)) := by
        funext k; simp [f,zero_pow (Nat.succ_ne_zero k)]
      rw [E]
      exact summable_zero
  have E (y : ℝ) : baurSeries c y = c 0+(∑' k,f k y) := by
    unfold baurSeries
    simpa [f] using (baur_series_summable hc y).tsum_eq_zero_add
  have Hd := H.const_add (c 0)
  simpa only [← E,baurSeries,f'] using Hd

theorem baur_series_continuous {c : ℕ→ℝ} (hc : BaurFactorialBound c) :
    Continuous (baurSeries c) := continuous_iff_continuousAt.mpr fun x=>(baur_series_hasDerivAt hc x).continuousAt

#print axioms baur_factorial_bound_diff
#print axioms baur_series_summable
#print axioms baur_series_hasDerivAt
end BaurAnnulus
