import GibbsPeriodicRare
open scoped BigOperators
open Filter Set
namespace GibbsFit.Binary
variable {k : ℕ}
local notation "S" => @src k
local notation "T" => @dst k
local notation "A" => Block k → ℝ
theorem cyclic_energy_add_penalty (n : ℕ) (f y : A) (a : ℝ) (u : Fin (n+k+1)→Bool) :
    cyclicEnergy (f+a • y) u = cyclicEnergy f u + a*cyclicEnergy y u := by
  unfold cyclicEnergy
  simp [Finset.sum_add_distrib,Finset.mul_sum]

theorem cycExpectation_nonneg {N : ℕ} (E z : (Fin N → Bool) → ℝ)
    (hz : ∀ u, 0 ≤ z u) : 0 ≤ cycExpectation E z :=
  div_nonneg (Finset.sum_nonneg (fun u _ => mul_nonneg (Real.exp_pos _).le (hz u))) (cycZ_pos E).le

theorem cycEnergy_wholeWord_nonneg (n : ℕ) (u : Fin (n+k+1) → Bool) :
    0 ≤ cyclicEnergy wholeWordPenalty u := by
  apply Finset.sum_nonneg
  intro i _
  unfold wholeWordPenalty
  split <;> positivity

theorem periodic_pressure_rareWord_lower (r : A) (hr : Flow S T r) (f : A) (a b : ℝ)
    (hE : ∀ (n : ℕ) (i : Fin (n+k+1)) (u : Fin (n+k+1) → Bool), u i=true →
      cyclicEnergy f (flip i u)-cyclicEnergy f u ≤ b) :
    exactBinaryObjective r hr f + a * mean r wholeWordPenalty -
      (max a 0) * ((logistic b)^(k+1) / ((k+1:ℕ):ℝ)) ≤
        exactBinaryObjective r hr (f+a • wholeWordPenalty) := by
  let B := (logistic b)^(k+1) / ((k+1:ℕ):ℝ)
  let F (n : ℕ) := periodicLogPartition f n / ((n+k+1:ℕ):ℝ)-Real.log 2 + mean r f
  let G (n : ℕ) := periodicLogPartition (f+a • wholeWordPenalty) n /
    ((n+k+1:ℕ):ℝ)-Real.log 2 + mean r (f+a • wholeWordPenalty)
  have hF := periodic_pressure_matches_actual_free r hr f
  have hG := periodic_pressure_matches_actual_free r hr (f+a • wholeWordPenalty)
  have hFc : Tendsto (fun n => F n + a*mean r wholeWordPenalty - (max a 0)*B) atTop
      (nhds (exactBinaryObjective r hr f + a*mean r wholeWordPenalty - (max a 0)*B)) :=
    (hF.add tendsto_const_nhds).sub tendsto_const_nhds
  apply le_of_tendsto_of_tendsto hFc hG
  exact Eventually.of_forall (fun n => by
    let L : ℝ := ((n+k+1:ℕ):ℝ)
    have hL : 0 < L := by positivity
    have hJ := periodic_log_jensen (cyclicEnergy f (n:=n))
      (cyclicEnergy wholeWordPenalty (n:=n)) a
    have hJ' : periodicLogPartition f n -
        a * cycExpectation (cyclicEnergy f (n:=n)) (cyclicEnergy wholeWordPenalty (n:=n)) ≤
        periodicLogPartition (f+a • wholeWordPenalty) n := by
      simpa only [periodicLogPartition,cyclic_energy_add_penalty] using hJ
    have hsup := weighted_cyclic_word_penalty_le f b (hE n)
    have hsup' : cycExpectation (cyclicEnergy f (n:=n)) (cyclicEnergy wholeWordPenalty (n:=n)) ≤ L*B := by
      dsimp [L,B]
      simpa only [mul_div_assoc] using hsup
    have hlow := cycExpectation_nonneg (cyclicEnergy f (n:=n)) (cyclicEnergy wholeWordPenalty (n:=n))
      (cycEnergy_wholeWord_nonneg n)
    have hmul : a * cycExpectation (cyclicEnergy f (n:=n)) (cyclicEnergy wholeWordPenalty (n:=n)) ≤
        (max a 0)*B*L := by
      calc
        _ ≤ max a 0 * cycExpectation (cyclicEnergy f (n:=n)) (cyclicEnergy wholeWordPenalty (n:=n)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hlow
        _ ≤ _ := by
          rw [mul_assoc,mul_comm B L]
          exact mul_le_mul_of_nonneg_left hsup' (le_max_right _ _)
    have hp : periodicLogPartition f n / L - (max a 0)*B ≤
        periodicLogPartition (f+a • wholeWordPenalty) n / L := by
      apply (le_div_iff₀ hL).2
      rw [sub_mul, div_mul_cancel₀ _ hL.ne']
      linarith
    change F n + a * mean r wholeWordPenalty - max a 0 * B ≤ G n
    dsimp only [F,G]
    rw [mean_add,mean_smul]
    change _ / L - Real.log 2 + _ + _ - _ ≤ _ / L - Real.log 2 + _
    linarith)

theorem periodic_pressure_nonnegative_word_upper (r : A) (hr : Flow S T r) (f : A) (a : ℝ)
    (ha : 0 ≤ a) :
    exactBinaryObjective r hr (f+a • wholeWordPenalty) ≤
      exactBinaryObjective r hr f + a * mean r wholeWordPenalty := by
  apply le_of_tendsto_of_tendsto (periodic_pressure_matches_actual_free r hr (f+a • wholeWordPenalty))
    ((periodic_pressure_matches_actual_free r hr f).add tendsto_const_nhds)
  exact Eventually.of_forall (fun n => by
    have hlog : periodicLogPartition (f+a • wholeWordPenalty) n ≤ periodicLogPartition f n := by
      unfold periodicLogPartition
      apply Real.log_le_log (cycZ_pos _)
      apply Finset.sum_le_sum
      intro u _
      rw [cyclic_energy_add_penalty]
      exact Real.exp_le_exp.mpr (by linarith [mul_nonneg ha (cycEnergy_wholeWord_nonneg n u)])
    have hL : (0:ℝ) ≤ ((n+k+1:ℕ):ℝ) := by positivity
    have hh := div_le_div_of_nonneg_right hlog hL
    rw [mean_add,mean_smul]
    linarith)
end GibbsFit.Binary
