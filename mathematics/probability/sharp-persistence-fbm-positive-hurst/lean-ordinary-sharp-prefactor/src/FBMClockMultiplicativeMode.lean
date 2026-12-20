import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Semiring

/-!
The arbitrary real-time positive eigenmode scalar is forced to be
exponential by the actual contractive killed semigroup. A floor mesh
proves the additive logarithm statement without assuming a strongly
continuous semigroup at zero.
-/

noncomputable section
open Set Filter
open scoped Topology

namespace PositiveHurstFBM

theorem nonnegative_additive_clock_linear (F : ℝ → ℝ) {a : ℝ} (ha : 0 < a)
    (hNonneg : ∀ t ≥ 0, 0 ≤ F t)
    (hAdd : ∀ s t, 0 ≤ s → 0 ≤ t → F (s+t) = F s+F t) {t : ℝ} (ht : 0 ≤ t) :
    F t = t*(F a/a) := by
  have hF0 : F 0 = 0 := by
    have h := hAdd 0 0 le_rfl le_rfl
    linarith [show F ((0 : ℝ)+0) = F 0 by rw [zero_add]]
  have hFN (n : ℕ) (x : ℝ) (hx : 0 ≤ x) : F ((n : ℝ)*x) = (n : ℝ)*F x := by
    induction n with
    | zero => simp [hF0]
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,hAdd _ _ (mul_nonneg (Nat.cast_nonneg _) hx) hx,ih,add_mul,one_mul]
  have hMono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : F x ≤ F y := by
    have he : x+(y-x)=y := by ring
    have hz := hAdd x (y-x) hx (sub_nonneg.mpr hxy)
    rw [he] at hz
    exact (le_add_of_nonneg_right (hNonneg _ (sub_nonneg.mpr hxy))).trans_eq hz.symm
  let q := F a/a
  have hq : 0 ≤ q := div_nonneg (hNonneg _ ha.le) ha.le
  have hErr (n : ℕ) : |F t-t*q| ≤ F a/((n : ℝ)+1) := by
    let b : ℝ := (n : ℝ)+1
    have hb : 0 < b := by dsimp [b]; positivity
    let d := a/b
    have hd : 0 < d := div_pos ha hb
    let N := ⌊t/d⌋₊
    let L := (N : ℝ)*d
    let U := ((N+1 : ℕ) : ℝ)*d
    have hL0 : 0 ≤ L := mul_nonneg (Nat.cast_nonneg _) hd.le
    have hLd : L ≤ t := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg ht hd.le))
    have hUd : t ≤ U := by
      apply le_of_lt
      apply (div_lt_iff₀ hd).mp
      simpa only [U,N,Nat.cast_succ] using Nat.lt_floor_add_one (t/d)
    have hDF : F d = F a/b := by
      apply (eq_div_iff hb.ne').mpr
      have he : b*d = a := by dsimp [d]; field_simp
      have h := hFN (n+1) d hd.le
      have hB : ((n+1 : ℕ) : ℝ) = b := by simp [b]
      rw [hB,he] at h
      rw [mul_comm]
      exact h.symm
    have hDQ : F d = d*q := by
      rw [hDF]
      dsimp [d,q]
      field_simp
      <;> ring
    have hLF : F L = L*q := by
      change F ((N : ℝ)*d) = ((N : ℝ)*d)*q
      rw [hFN _ _ hd.le,hDQ,mul_assoc]
    have hUF : F U = U*q := by
      change F (((N+1 : ℕ) : ℝ)*d) = (((N+1 : ℕ) : ℝ)*d)*q
      rw [hFN _ _ hd.le,hDQ,mul_assoc]
    have hFl := hMono hL0 hLd
    have hFu := hMono ht hUd
    rw [hLF] at hFl
    rw [hUF] at hFu
    have hTl := mul_le_mul_of_nonneg_right hLd hq
    have hTu := mul_le_mul_of_nonneg_right hUd hq
    have hGap : U*q-L*q = F a/b := by
      rw [← hDF,hDQ]
      dsimp [U,L]
      rw [Nat.cast_succ]
      ring
    change |F t-t*q| ≤ F a/b
    apply abs_le.mpr
    constructor <;> linarith
  have hLim : Tendsto (fun n : ℕ ↦ F a/((n : ℝ)+1)) atTop (𝓝 0) := by
    have hDen : Tendsto (fun n : ℕ ↦ ((n : ℝ)+1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
      simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat
    have hConst : Tendsto (fun _ : ℕ ↦ F a) atTop (𝓝 (F a)) := tendsto_const_nhds
    have hProd : Tendsto (fun n : ℕ ↦ F a*((n : ℝ)+1)⁻¹) atTop (𝓝 (F a*0)) :=
      hConst.mul hDen
    simpa only [div_eq_mul_inv,mul_zero] using hProd
  have hAbs : |F t-t*q| ≤ 0 := ge_of_tendsto' (x := (atTop : Filter ℕ)) hLim hErr
  exact sub_eq_zero.mp (abs_eq_zero.mp (hAbs.antisymm (abs_nonneg _)))

theorem positive_contracting_multiplicative_clock_exp (c : ℝ → ℝ)
    {a : ℝ} (ha : 0 < a)
    (hPos : ∀ t ≥ 0, 0 < c t) (hUpper : ∀ t ≥ 0, c t ≤ 1)
    (hMul : ∀ s t, 0 ≤ s → 0 ≤ t → c (s+t) = c s*c t) :
    let θ := -Real.log (c a)/a
    0 ≤ θ ∧ ∀ t ≥ 0, c t = Real.exp (-θ*t) := by
  let F (t : ℝ) := -Real.log (c t)
  let θ := F a/a
  have hN (t : ℝ) (ht : 0 ≤ t) : 0 ≤ F t := neg_nonneg.mpr
    (Real.log_nonpos (hPos t ht).le (hUpper t ht))
  have hA (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) : F (s+t) = F s+F t := by
    unfold F
    rw [hMul s t hs ht,Real.log_mul (hPos s hs).ne' (hPos t ht).ne',neg_add]
  refine ⟨div_nonneg (hN a ha.le) ha.le,?_⟩
  intro t ht
  have hF := nonnegative_additive_clock_linear F ha hN hA ht
  calc
    c t = Real.exp (Real.log (c t)) := (Real.exp_log (hPos t ht)).symm
    _ = Real.exp (-θ*t) := by
      congr 1
      have hLog : Real.log (c t) = -F t := by simp only [F,neg_neg]
      rw [hLog,hF]
      change -(t*θ) = -θ*t
      ring

#print axioms nonnegative_additive_clock_linear
#print axioms positive_contracting_multiplicative_clock_exp

end PositiveHurstFBM
