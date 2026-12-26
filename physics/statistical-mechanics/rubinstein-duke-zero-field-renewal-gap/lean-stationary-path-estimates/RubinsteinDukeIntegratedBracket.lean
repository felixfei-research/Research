import RubinsteinDukeCubicConcentrationLimit

open Finset Filter
open scoped BigOperators Topology
namespace RubinsteinDuke

theorem rdResistanceRatio_bound (n : ℕ) (hn : 1 ≤ n) (d : ℝ) (hd : 0 ≤ d) :
    let N := (n:ℝ)+1
    let R := (n:ℝ)+2/(2*d+1)
    0 ≤ N/R ∧ N/R ≤ 2 ∧ |N/R-1| ≤ 2/N := by
  let N := (n:ℝ)+1
  let κ := 2*d+1
  let R := (n:ℝ)+2/κ
  have hk : 0 < κ := by unfold κ; positivity
  have hk1 : 1 ≤ κ := by unfold κ; linarith
  have hR : 0 < R := by unfold R; positivity
  have hN : 0 < N := by unfold N; positivity
  have hRlarge : N/2 ≤ R := by
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have hp : 0 ≤ 2/κ := by positivity
    unfold N R
    linarith
  change 0 ≤ N/R ∧ N/R ≤ 2 ∧ |N/R-1| ≤ 2/N
  refine ⟨by positivity, (div_le_iff₀ hR).mpr (by linarith),?_⟩
  have he : N/R-1 = (1-2/κ)/R := by
    unfold N R
    field_simp
    ring
  rw [he,abs_div,abs_of_pos hR]
  have hκ2 : 0 ≤ 2/κ ∧ 2/κ ≤ 2 :=
    ⟨by positivity,(div_le_iff₀ hk).mpr (by linarith)⟩
  have hh : |1-2/κ| ≤ 1 := abs_le.mpr ⟨by linarith [hκ2.2],by linarith [hκ2.1]⟩
  exact (div_le_div_of_nonneg_right hh hR.le).trans
    ((div_le_div_iff₀ hR hN).mpr (by linarith))

/-- A finite step path with time intervals measured on the cubic scaled clock.
The sum is exactly original integrated square-rate divided by N² because each
interval represents N³ times the specified scaled duration. -/
noncomputable def rdIntegratedScaledBracket (n : ℕ) (d : ℝ) {k : ℕ}
    (states : Fin k → Finset (Fin (n+1))) (duration : Fin k → ℝ) : ℝ :=
  ((n:ℝ)+1)*(∑ j : Fin k,duration j*rdBracketDensity n d (states j))

theorem rdIntegratedScaledBracket_exact_units (n k : ℕ) (d : ℝ)
    (states : Fin k → Finset (Fin (n+1))) (duration : Fin k → ℝ) :
    rdIntegratedScaledBracket n d states duration =
      (∑ j : Fin k, (((n:ℝ)+1)^3*duration j)*rdBracketDensity n d (states j))/((n:ℝ)+1)^2 := by
  unfold rdIntegratedScaledBracket
  have hN : ((n:ℝ)+1) ≠ 0 := by positivity
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  field_simp

/-- All good visited configurations imply the desired uniform-in-prefix integrated
bracket error. The statement handles any nonnegative interval durations and a
possibly partial final interval, not merely whole clock steps. -/
theorem rdIntegratedScaledBracket_good_path (n : ℕ) (hn : 1 ≤ n) (d ε T : ℝ) (hd : 0 ≤ d)
    (hε : 0 ≤ ε) (k : ℕ)
    (states : Fin k → Finset (Fin (n+1))) (duration : Fin k → ℝ)
    (hgood : ∀ j, ¬rdBadConfiguration n d ε (states j))
    (hdt : ∀ j, 0 ≤ duration j)
    (horizon : ∑ j : Fin k, duration j ≤ T) :
    |rdIntegratedScaledBracket n d states duration-
      2*occDensity d*(1-occDensity d)*(∑ j : Fin k,duration j)| ≤
      T*(2*ε+4/((n:ℝ)+1)) := by
  let N := (n:ℝ)+1
  let R := (n:ℝ)+2/(2*d+1)
  let ρ := occDensity d
  let χ₂ := 2*ρ*(1-ρ)
  have hρ := rdOccDensity_interval d hd
  have hchi : 0 ≤ χ₂ := by unfold χ₂; exact mul_nonneg (mul_nonneg (by norm_num) hρ.1) (sub_nonneg.mpr hρ.2)
  have hchi1 : χ₂ ≤ 2 := by unfold χ₂; nlinarith [mul_nonneg hρ.1 (sub_nonneg.mpr hρ.2),sq_nonneg ρ]
  have hN : 0 < N := by unfold N; positivity
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨hRatio,hRatio2,hRatioErr⟩ := rdResistanceRatio_bound n hn d hd
  change 0 ≤ N/R at hRatio
  change N/R ≤ 2 at hRatio2
  change |N/R-1| ≤ 2/N at hRatioErr
  have hsingle (j : Fin k) : |N*rdBracketDensity n d (states j)-χ₂| ≤ 2*ε+4/N := by
    have hj : |R*rdBracketDensity n d (states j)-χ₂| ≤ ε := by
      have hb := hgood j
      unfold rdBadConfiguration at hb
      exact (not_le.mp (fun h => hb (Or.inr (Or.inr h)))).le
    have he : N*rdBracketDensity n d (states j)-χ₂ =
        N/R*(R*rdBracketDensity n d (states j)-χ₂)+(N/R-1)*χ₂ := by field_simp;ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hRatio,abs_of_nonneg hchi]
    have h0 := mul_le_mul_of_nonneg_left hj hRatio
    have h1 := mul_le_mul_of_nonneg_right hRatio2 hε
    have h2 := mul_le_mul_of_nonneg_right hRatioErr hchi
    have h3 := mul_le_mul_of_nonneg_left hchi1 (by positivity : 0 ≤ 2/N)
    calc
      _ ≤ 2*ε+(2/N)*2 := add_le_add (h0.trans h1) (h2.trans h3)
      _ = _ := by ring
  have hs : rdIntegratedScaledBracket n d states duration - χ₂*(∑ j : Fin k,duration j) =
    ∑ j : Fin k,duration j*(N*rdBracketDensity n d (states j)-χ₂) := by
    unfold rdIntegratedScaledBracket
    change N*(∑ j : Fin k,duration j*rdBracketDensity n d (states j))-χ₂*(∑ j : Fin k,duration j)=_
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  change |rdIntegratedScaledBracket n d states duration-χ₂*(∑ j : Fin k,duration j)| ≤ T*(2*ε+4/N)
  rw [hs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j : Fin k,duration j*(2*ε+4/N) := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul,abs_of_nonneg (hdt j)]
      exact mul_le_mul_of_nonneg_left (hsingle j) (hdt j)
    _ = (∑ j : Fin k,duration j)*(2*ε+4/N) := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right horizon (by positivity)

end RubinsteinDuke

#print axioms RubinsteinDuke.rdResistanceRatio_bound
#print axioms RubinsteinDuke.rdIntegratedScaledBracket_exact_units
#print axioms RubinsteinDuke.rdIntegratedScaledBracket_good_path
