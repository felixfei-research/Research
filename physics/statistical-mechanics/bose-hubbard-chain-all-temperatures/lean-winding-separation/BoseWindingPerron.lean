import BoseWindingScalar
import BoseWindingTrace

open scoped Topology Matrix
open Filter Set WindingTilt
namespace BoseWinding

theorem perron_compare {N Z : ℕ → ℝ} {r s q C c d : ℝ}
    (hr : 0<r) (hs : 0<s) (hq : 0<q) (hC : 0<C) (hc : 0<c) (hd : 0<d)
    (hn : Tendsto (fun n => N n/r^n) atTop (𝓝 c))
    (hz : Tendsto (fun n => Z n/s^n) atTop (𝓝 d))
    (hb : ∀ᶠ n in atTop, N n ≤ C*q^n*Z n) : r≤q*s := by
  by_contra! h
  have ht : 1 < r/(q*s) := (lt_div_iff₀ (mul_pos hq hs)).2 (by simpa using h)
  have ev := tendsto_pow_atTop_atTop_of_one_lt ht
  have eh : ∀ᶠ n : ℕ in atTop, (2*C*(d+1)/c) < (r/(q*s))^n := ev.eventually_gt_atTop _
  have en : ∀ᶠ n : ℕ in atTop, c/2 < N n /r^n := hn.eventually_const_lt (by linarith)
  have ez : ∀ᶠ n : ℕ in atTop, Z n/s^n < d+1 := hz.eventually_lt_const (by linarith)
  obtain ⟨n,hn',hz',hb',he'⟩ := (en.and (ez.and (hb.and eh))).exists
  have hlow := (lt_div_iff₀ (pow_pos hr n)).1 hn'
  have hu := (div_lt_iff₀ (pow_pos hs n)).1 hz'
  have hh := lt_of_le_of_lt hb' (mul_lt_mul_of_pos_left hu (mul_pos hC (pow_pos hq n)))
  have hboth : c/2*r^n < C*(d+1)*(q*s)^n := by
    convert hlow.trans hh using 1
    rw [mul_pow]; ring
  rw [div_pow] at he'
  have hp := (lt_div_iff₀ (pow_pos (mul_pos hq hs) n)).1 he'
  have hp' := mul_lt_mul_of_pos_left hp (show 0<c/2 by positivity)
  have hre : c/2 * (2*C*(d+1)/c * (q*s)^n) = C*(d+1)*(q*s)^n := by
    field_simp
  rw [hre] at hp'
  exact lt_asymm hboth hp'

end BoseWinding
