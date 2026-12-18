import GibbsStationary
open scoped BigOperators
open Set Filter
namespace GibbsFit.Binary
variable {k : ℕ}
noncomputable def cyclicEnergy (f : Block k → ℝ) {n : ℕ}
    (u : Fin (n+k+1) → Bool) : ℝ := ∑ i, f (cyclicWindow u i)
noncomputable def openEnergy (f : Block k → ℝ) {n : ℕ}
    (u : Fin (n+k+1) → Bool) : ℝ := ∑ i : Fin (n+1), f ((wordToPath u).val i)
noncomputable def periodicLogPartition (f : Block k → ℝ) (n : ℕ) : ℝ :=
  Real.log (∑ u : Fin (n+k+1) → Bool, Real.exp (-cyclicEnergy f u))
theorem periodic_open_energy_error (f : Block k → ℝ) {n : ℕ}
    (u : Fin (n+k+1) → Bool) :
    |cyclicEnergy f u-openEnergy f u| ≤ (k:ℝ)*‖f‖ := by
  let eq : n+1+k=n+k+1 := by omega
  have hsplit : cyclicEnergy f u = openEnergy f u +
      ∑ i : Fin k, f (cyclicWindow u (Fin.cast eq (Fin.natAdd (n+1) i))) := by
    unfold cyclicEnergy openEnergy
    rw [← Equiv.sum_comp (finCongr eq) (fun i => f (cyclicWindow u i)),Fin.sum_univ_add]
    congr 1
    apply Finset.sum_congr rfl
    exact fun i _ => congrArg f (cyclicWindow_open u i)
  rw [hsplit,add_sub_cancel_left]
  calc
    _ ≤ ∑ i : Fin k, |f (cyclicWindow u (Fin.cast eq (Fin.natAdd (n+1) i)))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin k, ‖f‖ := Finset.sum_le_sum (fun i _ => by
      simpa using norm_le_pi_norm f (cyclicWindow u (Fin.cast eq (Fin.natAdd (n+1) i))))
    _ = _ := by simp

theorem literal_logPartition_compare {α : Type*} [Fintype α] [Nonempty α]
    (f g : α → ℝ) (b : ℝ) (h : ∀ a, g a-f a ≤ b) :
    Real.log (∑ a, Real.exp (-f a)) ≤ Real.log (∑ a, Real.exp (-g a)) + b := by
  have hsum (g : α → ℝ) : 0 < ∑ a, Real.exp (-g a) := by
    classical
    let a₀ : α := Classical.choice inferInstance
    exact (Real.exp_pos (-g a₀)).trans_le (Finset.single_le_sum (f:=fun a => Real.exp (-g a))
      (fun a _ => (Real.exp_pos _).le) (Finset.mem_univ a₀))
  rw [add_comm,← Real.log_exp b,← Real.log_mul (Real.exp_pos _).ne' (hsum g).ne']
  apply Real.log_le_log (hsum f)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun a _ => by rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith [h a])

theorem periodic_open_logPartition_error (f : Block k → ℝ) (n : ℕ) :
    |periodicLogPartition f n - wordLogPartition f n| ≤ (k:ℝ)*‖f‖ := by
  unfold periodicLogPartition wordLogPartition
  change |Real.log (∑ u : Fin (n+k+1) → Bool, Real.exp (-cyclicEnergy f u)) -
    Real.log (∑ u : Fin (n+k+1) → Bool, Real.exp (-openEnergy f u))| ≤ _
  apply abs_le.mpr
  have hh₁ := literal_logPartition_compare (cyclicEnergy f (n:=n)) (openEnergy f (n:=n))
    ((k:ℝ)*‖f‖) (fun u => by linarith [(abs_le.mp (periodic_open_energy_error f u)).1])
  have hh₂ := literal_logPartition_compare (openEnergy f (n:=n)) (cyclicEnergy f (n:=n))
    ((k:ℝ)*‖f‖) (fun u => (abs_le.mp (periodic_open_energy_error f u)).2)
  constructor <;> linarith

theorem periodic_pressure_matches_actual_free (r : Block k → ℝ) (hr : Flow (@src k) (@dst k) r)
    (f : Block k → ℝ) :
    Tendsto (fun n : ℕ => periodicLogPartition f n / ((n+k+1:ℕ):ℝ) - Real.log 2 + mean r f)
      atTop (nhds (exactBinaryObjective r hr f)) := by
  let d (n : ℕ) := (periodicLogPartition f n - wordLogPartition f n) / ((n+k+1:ℕ):ℝ)
  have hn (n : ℕ) : (0:ℝ) < ((n+k+1:ℕ):ℝ) :=
    by exact_mod_cast (show 0 < n+k+1 by omega)
  have hC (c : ℝ) : Tendsto (fun n : ℕ => c / ((n+k+1:ℕ):ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat (k+1)))
  have hD : Tendsto d atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hC (-((k:ℝ)*‖f‖))) (hC ((k:ℝ)*‖f‖))
    · exact Eventually.of_forall (fun n => div_le_div_of_nonneg_right
        (abs_le.mp (periodic_open_logPartition_error f n)).1 (hn n).le)
    · exact Eventually.of_forall (fun n => div_le_div_of_nonneg_right
        (abs_le.mp (periodic_open_logPartition_error f n)).2 (hn n).le)
  have hEq (n : ℕ) : wordBernoulliLogPartition f n / ((n+k+1:ℕ):ℝ) =
      wordLogPartition f n / ((n+k+1:ℕ):ℝ) - Real.log 2 := by
    change (Real.log (((2:ℝ)^(n+k+1))⁻¹) + wordLogPartition f n) / _ = _
    rw [Real.log_inv,Real.log_pow,add_div,neg_div,mul_div_cancel_left₀ _ (hn n).ne']
    ring
  have ht := (actual_bernoulli_pressure_objective r hr f).add hD
  simp_rw [hEq] at ht
  apply Tendsto.congr' _ (by simpa using ht)
  exact Eventually.of_forall (fun n => by dsimp only [d]; rw [sub_div]; push_cast; ring)
end GibbsFit.Binary
