import TricomiDiff
import Mathlib.Tactic

open Real Set Filter MeasureTheory
open scoped ContDiff Topology
noncomputable section
namespace XuSchwarz

def falling (c : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => falling c n * (c-n)

theorem powerExtension_deriv_pos (c : ℝ) (n : ℕ) {s : ℝ} (hs : 0<s) :
    iteratedDeriv n (powerExtension c) s = falling c n * (1+s)^(c-n) := by
  induction n generalizing s with
  | zero => simp [iteratedDeriv_zero,falling,powerExtension_eq_pos c hs.le]
  | succ n IH =>
    rw [iteratedDeriv_succ]
    have hE : (fun x : ℝ => falling c n * (1+x)^(c-n)) =ᶠ[𝓝 s]
        iteratedDeriv n (powerExtension c) := by
      filter_upwards [Ioi_mem_nhds hs] with x hx using (IH hx).symm
    have hD := (((hasDerivAt_id s).const_add 1).rpow_const (p := c-n)
      (Or.inl (by change 1+s ≠ 0; linarith))).const_mul (falling c n)
    rw [((hD.congr_of_eventuallyEq hE.symm).deriv)]
    push_cast
    simp only [id_eq, mul_one, falling]
    rw [show c-(↑n+1) = c-↑n-1 by ring]
    ring

theorem powerExtension_deriv_neg (c : ℝ) (n : ℕ) {s : ℝ} (hs : s < -1/2) :
    iteratedDeriv (n+1) (powerExtension c) s = 0 := by
  induction n generalizing s with
  | zero =>
    rw [iteratedDeriv_succ,iteratedDeriv_zero]
    exact ((hasDerivAt_const s (1:ℝ)).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds hs] with x hx using powerExtension_eq_neg c hx.le)).deriv
  | succ n IH =>
    rw [iteratedDeriv_succ]
    exact ((hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds hs] with x hx using IH hx)).deriv

theorem powerExtension_deriv_bound {c : ℝ} (hc : c ≤ 1) (n : ℕ) :
    ∃ C : ℝ, ∀ s, |iteratedDeriv (n+1) (powerExtension c) s| ≤ C := by
  have hD := (powerExtension_contDiff c).continuous_iteratedDeriv (n+1) (by exact_mod_cast (show ((n+1:ℕ):ℕ∞) ≤ ⊤ from le_top))
  let f := fun s => |iteratedDeriv (n+1) (powerExtension c) s|
  have hnon : (Icc (-1/2:ℝ) 0).Nonempty := ⟨0,by constructor <;> norm_num⟩
  obtain ⟨p,hp,H⟩ := isCompact_Icc.exists_isMaxOn hnon hD.abs.continuousOn
  refine ⟨max (f p) |falling c (n+1)|,fun s => ?_⟩
  rcases lt_trichotomy s (-1/2) with hs|hs|hs
  · rw [powerExtension_deriv_neg c n hs,abs_zero]
    exact (abs_nonneg _).trans (le_max_right _ _)
  · exact (H (show s ∈ Icc (-1/2:ℝ) 0 from ⟨hs.ge,by rw [hs]; norm_num⟩)).trans (le_max_left _ _)
  · by_cases hh : s ≤ 0
    · exact (H (show s ∈ Icc (-1/2:ℝ) 0 from ⟨hs.le,hh⟩)).trans (le_max_left _ _)
    · have hpos := lt_of_not_ge hh
      rw [powerExtension_deriv_pos c (n+1) hpos,abs_mul,abs_of_nonneg (rpow_nonneg (by linarith) _)]
      have hpw : (1+s)^(c-(↑(n+1):ℝ)) ≤ 1 := by
        apply rpow_le_one_of_one_le_of_nonpos (by linarith)
        push_cast
        have hn : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
        linarith
      exact (mul_le_of_le_one_right (abs_nonneg _) hpw).trans (le_max_right _ _)

#print axioms powerExtension_deriv_bound
end XuSchwarz
