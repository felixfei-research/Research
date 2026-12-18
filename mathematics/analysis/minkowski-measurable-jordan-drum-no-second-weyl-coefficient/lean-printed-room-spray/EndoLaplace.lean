import EndoSpectrum
import EndoHeat
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace EndoSpray

def positiveRow (a t : ℝ) := ∑' i : ℕ, Real.exp (-t*(a*(i+1))^2)
def laplaceTerm (t e v : ℝ) := (Ici e).indicator (fun x => Real.exp (-t*x)) v

theorem summable_posRow {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    Summable fun i : ℕ => Real.exp (-t*(a*(i+1))^2) := by
  have H := summable_gauss_int (q:=t*a^2) (by positivity)
  refine (H.comp_injective (show Function.Injective (fun n : ℕ => (n:ℤ)+1) from by intro a b h; change (a:ℤ)+1=(b:ℤ)+1 at h; omega)).congr ?_
  intro n
  change Real.exp (-(t*a^2)*((↑((n:ℤ)+1)):ℝ)^2) = _
  push_cast
  congr 1
  ring

theorem posRow_pos {a t : ℝ} (ha : 0 < a) (ht : 0 < t) : 0 < positiveRow a t := by
  apply lt_of_lt_of_le (Real.exp_pos (-t*(a*((0:ℕ)+1))^2))
  exact (summable_posRow ha ht).le_tsum 0 (fun _ _ => (Real.exp_pos _).le)

theorem positiveRow_rowHeat {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    rowHeat t x = 1+2*positiveRow (Real.pi/x) t := by
  unfold rowHeat
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat
    (by intro n; simp [directHeat]) (summable_rowHeat t x ht hx)]
  have he :
      (∑' n : ℕ+, directHeat (Real.pi^2*t*((n:ℕ):ℝ)^2) x) =
      ∑' n : ℕ, directHeat (Real.pi^2*t*((n+1:ℕ):ℝ)^2) x := by
    exact ((Equiv.pnatEquivNat.symm.tsum_eq
      (fun n : ℕ+ => directHeat (Real.pi^2*t*((n:ℕ):ℝ)^2) x))).symm
  have HH : (∑' n : ℕ, directHeat (Real.pi^2*t*((n+1:ℕ):ℝ)^2) x) =
      positiveRow (Real.pi/x) t := by
    unfold positiveRow
    congr 1
    funext n
    unfold directHeat
    push_cast
    congr 1
    ring
  change directHeat (Real.pi^2*t*((0:ℤ):ℝ)^2) x +
    (2:ℕ) • (∑' n : ℕ+, directHeat (Real.pi^2*t*((n:ℕ):ℝ)^2) x) = _
  rw [he,HH]
  simp [directHeat,two_nsmul,two_mul]


theorem laplaceTerm_int {t e : ℝ} (ht : 0 < t) :
    Integrable (laplaceTerm t e) ∧ (∫ v, laplaceTerm t e v) = Real.exp (-t*e)/t := by
  have hI := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ht) e
  constructor
  · exact (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hI).integrable_indicator measurableSet_Ici
  · simp only [laplaceTerm]
    rw [integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,
      integral_exp_mul_Ioi (neg_lt_zero.mpr ht)]
    ring

theorem rect_laplace {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    (∫ v, (rectCount a b v : ℝ)*Real.exp (-t*v)) =
      positiveRow a t * positiveRow b t / t := by
  have hs₁ := summable_posRow ha ht
  have hs₂ := summable_posRow hb ht
  have hs₃ := hs₁.mul_of_nonneg hs₂ (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  have hN (w : ℕ × ℕ) : (∫ v, ‖laplaceTerm t (rectEigen a b w) v‖) =
      Real.exp (-t*(a*(w.1+1))^2) * Real.exp (-t*(b*(w.2+1))^2) / t := by
    have hh (v : ℝ) : 0 ≤ laplaceTerm t (rectEigen a b w) v :=
      Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
    simp_rw [Real.norm_of_nonneg (hh _)]
    rw [(laplaceTerm_int ht).2,← Real.exp_add,rectEigen]
    ring_nf
  have hit := integral_tsum_of_summable_integral_norm
    (fun w : ℕ × ℕ => (laplaceTerm_int (e:=rectEigen a b w) ht).1)
    (by simp_rw [hN,div_eq_mul_inv]; exact hs₃.mul_right _)
  have he (v : ℝ) : (∑' w, laplaceTerm t (rectEigen a b w) v) =
      (rectCount a b v : ℝ)*Real.exp (-t*v) := by
    rw [rectCount_tsum ha hb,← tsum_mul_right]
    congr 1
    ext w
    simp [laplaceTerm,Set.indicator_apply]
  simp_rw [he] at hit
  rw [← hit]
  simp_rw [(laplaceTerm_int ht).2,rectEigen,mul_add, Real.exp_add,div_eq_mul_inv,tsum_mul_right]
  congr 1
  simp_rw [← mul_add]
  rw [hs₃.tsum_prod]
  simp_rw [tsum_mul_left,tsum_mul_right,positiveRow]

#print axioms rect_laplace
