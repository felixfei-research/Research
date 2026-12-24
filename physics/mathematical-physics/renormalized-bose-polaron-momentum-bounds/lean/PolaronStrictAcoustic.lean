import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace BosePolaronActual

/-- The exact odd-Weyl trial expectation, with its uniform linear and
quadratic coefficients, gives the improved parabola. -/
theorem strict_weyl_parabola (p E E0 B C b C0 : ℝ)
    (hp : 0 ≤ p) (hb : 0 < b) (hC0 : 0 < C0)
    (hB : b ≤ B) (hC : C ≤ C0) (hmin : E0 ≤ E)
    (htrial : ∀ t : ℝ, E ≤ E0 + p^2/2 - t*p*B + t^2*C) :
    let d := min (1/4) (b^2/(4*C0))
    0 < d ∧ d ≤ 1/4 ∧ 0 ≤ E-E0 ∧ E-E0 ≤ (1/2-d)*p^2 := by
  dsimp
  have hdpos : 0 < b^2/(4*C0) := div_pos (sq_pos_of_pos hb) (by positivity)
  refine ⟨lt_min (by norm_num) hdpos, min_le_left _ _, sub_nonneg.mpr hmin, ?_⟩
  let t := p*b/(2*C0)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have h1 := mul_le_mul_of_nonneg_left hB (mul_nonneg ht hp)
  have h2 := mul_le_mul_of_nonneg_left hC (sq_nonneg t)
  have h3 := htrial t
  have h4 : -t*p*b+t^2*C0 = -(b^2/(4*C0))*p^2 := by
    dsimp [t]
    field_simp
    <;> ring
  have h5 := mul_le_mul_of_nonneg_right (min_le_right (1/4:ℝ) (b^2/(4*C0))) (sq_nonneg p)
  nlinarith

/-- At a positive radius, the support line for the actual convex
F(p)=p²/2−U(p) imposes the two-sided slope bounds. -/
theorem acoustic_support_slack (F : ℝ → ℝ) (d p a : ℝ)
    (hd : 0 < d) (hd4 : d ≤ 1/4) (hp : 0 ≤ p)
    (h0 : F 0 = 0) (hlower : d*p^2 ≤ F p)
    (hupper : ∀ x : ℝ, F x ≤ x^2/2)
    (hsupp : ∀ x : ℝ, F p + a*(x-p) ≤ F x) :
    d*p ≤ a ∧ |p-a| ≤ (1-d)*p := by
  have hz := hsupp 0
  rw [h0] at hz
  have hl : d*p ≤ a := by
    rcases hp.eq_or_lt with h | h
    · have htest := hsupp a
      have htest2 := hupper a
      have hp0 : p = 0 := h.symm
      subst p
      rw [h0] at htest
      have ha0 : a = 0 := by nlinarith
      simp [ha0]
    · by_contra hn
      have hlt : a < d*p := lt_of_not_ge hn
      have hm := mul_lt_mul_of_pos_right hlt h
      nlinarith
  have ha := hsupp a
  have ht := hupper a
  have hs : (p-a)^2 ≤ (1-2*d)*p^2 := by nlinarith
  have hsq : (1-2*d)*p^2 ≤ ((1-d)*p)^2 := by
    have hh : 0 ≤ (d*p)^2 := sq_nonneg _
    nlinarith
  have hnon : 0 ≤ (1-d)*p := mul_nonneg (by linarith) hp
  constructor
  · exact hl
  · have habs : |p-a|^2 = (p-a)^2 := sq_abs _
    nlinarith [abs_nonneg (p-a)]

/-- A true support at each radius gives a quadratic-remainder
difference bound for the actual energy. -/
theorem radial_step (F : ℝ → ℝ) (d p q a b : ℝ)
    (hd : 0 < d) (hd4 : d ≤ 1/4)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p ≤ q)
    (h0 : F 0 = 0) (hlo : ∀ x : ℝ, d*x^2 ≤ F x)
    (hup : ∀ x : ℝ, F x ≤ x^2/2)
    (ha : ∀ x, F p + a*(x-p) ≤ F x)
    (hb : ∀ x, F q + b*(x-q) ≤ F x) :
    let U := fun x : ℝ => x^2/2-F x
    |U q-U p| ≤ (1-d)*q*(q-p)+(q-p)^2/2 := by
  dsimp
  have hp1 := (acoustic_support_slack F d p a hd hd4 hp h0 (hlo p) hup ha).2
  have hq1 := (acoustic_support_slack F d q b hd hd4 hq h0 (hlo q) hup hb).2
  have hp2 := (abs_le.mp hp1).2
  have hq2 := (abs_le.mp hq1).1
  have hp3 := mul_le_mul_of_nonneg_right hp2 (sub_nonneg.mpr hpq)
  have hq3 := mul_le_mul_of_nonneg_right (show b-q ≤ (1-d)*q by linarith) (sub_nonneg.mpr hpq)
  have he := mul_le_mul_of_nonneg_right (show (1-d)*p ≤ (1-d)*q by exact mul_le_mul_of_nonneg_left hpq (by linarith)) (sub_nonneg.mpr hpq)
  have hpa := ha q
  have hqb := hb p
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg (q-p)]

#print axioms BosePolaronActual.strict_weyl_parabola
#print axioms BosePolaronActual.acoustic_support_slack
#print axioms BosePolaronActual.radial_step

/-- Eliminating the accumulated quadratic remainder by arbitrarily fine
radial partitions proves the manuscript's exact uniform acoustic slack. -/
theorem exact_radial_acoustic_slack (F : ℝ → ℝ) (d p q : ℝ)
    (hd : 0 < d) (hd4 : d ≤ 1/4)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p ≤ q)
    (h0 : F 0 = 0) (hlo : ∀ x : ℝ, d*x^2 ≤ F x)
    (hup : ∀ x : ℝ, F x ≤ x^2/2)
    (hs : ∀ x ≥ 0, ∃ a : ℝ, ∀ y, F x + a*(y-x) ≤ F y) :
    |(q^2/2-F q)-(p^2/2-F p)| ≤ (1-d)*q*(q-p) := by
  let U := fun x : ℝ => x^2/2-F x
  let K := (1-d)*q
  change |U q-U p| ≤ K*(q-p)
  have hpart (n : ℕ) (hn : 0 < n) :
      |U q-U p| ≤ K*(q-p)+(q-p)^2/(2*(n:ℝ)) := by
    have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
    let h := (q-p)/(n:ℝ)
    have hh : 0 ≤ h := div_nonneg (sub_nonneg.mpr hpq) hnR.le
    have hent : (n:ℝ)*h = q-p := by dsimp [h]; field_simp
    have hstep : ∀ i : ℕ, i ≤ n →
        |U (p+(i:ℝ)*h)-U p| ≤ (i:ℝ)*(K*h+h^2/2) := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        intro hi
        have hi' : i ≤ n := by omega
        have h0' : 0 ≤ p+(i:ℝ)*h := by positivity
        have h1' : 0 ≤ p+((i+1:ℕ):ℝ)*h := by positivity
        have hinc : p+(i:ℝ)*h ≤ p+((i+1:ℕ):ℝ)*h := by push_cast; linarith
        have hrad : p+((i+1:ℕ):ℝ)*h ≤ q := by
          have hm := mul_le_mul_of_nonneg_right (show ((i+1:ℕ):ℝ) ≤ (n:ℝ) by exact_mod_cast hi) hh
          linarith
        obtain ⟨a,ha⟩ := hs _ h0'
        obtain ⟨b,hb⟩ := hs _ h1'
        have hlocal := radial_step F d (p+(i:ℝ)*h) (p+((i+1:ℕ):ℝ)*h) a b hd hd4 h0' h1' hinc h0 hlo hup ha hb
        change |U (p+((i+1:ℕ):ℝ)*h)-U (p+(i:ℝ)*h)| ≤
          (1-d)*(p+((i+1:ℕ):ℝ)*h)*((p+((i+1:ℕ):ℝ)*h)-(p+(i:ℝ)*h))+
          ((p+((i+1:ℕ):ℝ)*h)-(p+(i:ℝ)*h))^2/2 at hlocal
        have heq : (p+((i+1:ℕ):ℝ)*h)-(p+(i:ℝ)*h) = h := by
          push_cast; ring
        rw [heq] at hlocal
        have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrad (show 0 ≤ 1-d by linarith)) hh
        have htri := abs_add_le (U (p+((i+1:ℕ):ℝ)*h)-U (p+(i:ℝ)*h)) (U (p+(i:ℝ)*h)-U p)
        have hcancel : U (p+((i+1:ℕ):ℝ)*h)-U (p+(i:ℝ)*h) + (U (p+(i:ℝ)*h)-U p) =
          U (p+((i+1:ℕ):ℝ)*h)-U p := by ring
        rw [hcancel] at htri
        have hpast := ih hi'
        push_cast at ⊢ htri hlocal hmul
        dsimp [K] at ⊢ hpast
        nlinarith
    have hlast := hstep n le_rfl
    have heq : p+(n:ℝ)*h=q := by linarith
    rw [heq] at hlast
    have heval : (n:ℝ)*(K*h+h^2/2)=K*(q-p)+(q-p)^2/(2*(n:ℝ)) := by
      dsimp [h]
      field_simp
      <;> ring
    simpa [heval] using hlast
  by_contra! hbad
  let gap := |U q-U p|-K*(q-p)
  have hg : 0 < gap := by dsimp [gap]; linarith
  obtain ⟨n,hn⟩ := exists_nat_gt ((q-p)^2/(2*gap)+1)
  have hnn : 0 < (n:ℝ) := by
    have hnon : 0 ≤ (q-p)^2/(2*gap) := by positivity
    linarith
  have hn0 : 0 < n := by exact_mod_cast hnn
  have hsmall : (q-p)^2/(2*(n:ℝ)) < gap := by
    apply (div_lt_iff₀ (by positivity : 0 < 2*(n:ℝ))).2
    have hf := (div_lt_iff₀ (by positivity : 0 < 2*gap)).1 (show (q-p)^2/(2*gap) < (n:ℝ) by linarith)
    nlinarith
  have hfinal := hpart n hn0
  dsimp [gap] at hsmall
  linarith

#print axioms BosePolaronActual.exact_radial_acoustic_slack

end BosePolaronActual

