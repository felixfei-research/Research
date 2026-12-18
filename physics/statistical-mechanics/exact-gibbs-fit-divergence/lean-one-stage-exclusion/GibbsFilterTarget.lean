import GibbsTargetSupport
open scoped BigOperators
open Filter Set
namespace GibbsFit.Binary
variable {k : ℕ}
local notation "S" => @src k
local notation "T" => @dst k
local notation "A" => Block k → ℝ
theorem literal_thermal_target_minimizes_filter (A₀ : A) (r : A) (hr : Flow S T r)
    (F : Filter ℕ) [NeBot F] (ls : ℕ → ℕ) (hls : Tendsto ls F atTop)
    (hlim : Tendsto (fun n => periodicGibbsFlow A₀ (ls n)) F (nhds r)) :
    ∀ g : A, exactBinaryObjective r hr A₀ ≤ exactBinaryObjective r hr g := by
  intro g
  have hF := (periodic_pressure_matches_actual_free r hr A₀).comp hls
  have hG := (periodic_pressure_matches_actual_free r hr g).comp hls
  let h := g-A₀
  have hc : Continuous (fun r : A => mean r h) := by
    unfold mean
    apply continuous_finset_sum
    intro e _
    exact (continuous_apply e).mul continuous_const
  have hl := hc.continuousAt.tendsto.comp hlim
  have hh : ∀ n, periodicLogPartition A₀ (ls n) / ((ls n+k+1:ℕ):ℝ) -
      mean (periodicGibbsFlow A₀ (ls n)) h ≤ periodicLogPartition g (ls n) / ((ls n+k+1:ℕ):ℝ) := by
    intro n
    have hJ := periodic_log_jensen (cyclicEnergy A₀ (n:=ls n)) (cyclicEnergy h (n:=ls n)) 1
    have hg : A₀+(1:ℝ) • h=g := by simp [h]
    have hh' : periodicLogPartition A₀ (ls n) -
        cycExpectation (cyclicEnergy A₀ (n:=ls n)) (cyclicEnergy h (n:=ls n)) ≤ periodicLogPartition g (ls n) := by
      have hh' : periodicLogPartition A₀ (ls n) -
          cycExpectation (cyclicEnergy A₀ (n:=ls n)) (cyclicEnergy h (n:=ls n)) ≤
            periodicLogPartition (A₀+(1:ℝ) • h) (ls n) := by
        simpa only [periodicLogPartition,cyclic_energy_add_penalty,one_mul] using hJ
      rwa [hg] at hh'
    have hL : (0:ℝ)<((ls n+k+1:ℕ):ℝ) := by positivity
    have hd := div_le_div_of_nonneg_right hh' hL.le
    rwa [sub_div,← periodic_flow_energy_mean] at hd
  have hLL : exactBinaryObjective r hr A₀ + mean r h - mean r h ≤ exactBinaryObjective r hr g := by
    apply le_of_tendsto_of_tendsto ((hF.add tendsto_const_nhds).sub hl) hG
    exact Eventually.of_forall (fun n => by
      have hk := hh n
      simp only [Function.comp_def]
      have hm : mean r h = mean r g - mean r A₀ := by
        unfold h mean
        simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
      linarith)
  linarith


theorem rareWord_mean_of_thermal_target_eventual (f : A) (r : A)
    (F : Filter ℕ) [NeBot F] (ls : ℕ → ℕ) (hlim : Tendsto (fun n => periodicGibbsFlow f (ls n)) F (nhds r))
    (M : ℝ) (hE : ∀ᶠ n in F, ∀ (i : Fin (ls n+k+1)) (u : Fin (ls n+k+1)→Bool), u i=true → cyclicEnergy f (flip i u)-cyclicEnergy f u ≤ M) :
    mean r wholeWordPenalty ≤ (logistic M)^(k+1) / ((k+1:ℕ):ℝ) := by
  have hcont : Continuous (fun r : A => mean r wholeWordPenalty) := by
    unfold mean
    exact continuous_finset_sum _ (fun i _ => (continuous_apply i).mul continuous_const)
  apply le_of_tendsto (hcont.continuousAt.tendsto.comp hlim)
  filter_upwards [hE] with n hE
  ·
    change mean (periodicGibbsFlow f (ls n)) wholeWordPenalty ≤ _
    rw [periodic_flow_energy_mean]
    have hp : (0:ℝ) < ((ls n+k+1:ℕ):ℝ) := by positivity
    apply (div_le_iff₀ hp).2
    have h := weighted_cyclic_word_penalty_le f M hE
    convert h using 1
    ring

theorem thermal_target_full_support_eventual (f : A) (r : A)
    (F : Filter ℕ) [NeBot F] (ls : ℕ → ℕ) (hlim : Tendsto (fun n => periodicGibbsFlow f (ls n)) F (nhds r))
    (M : ℝ) (hE : ∀ᶠ n in F, ∀ (i : Fin (ls n+k+1)) (u : Fin (ls n+k+1)→Bool), cyclicEnergy f (flip i u)-cyclicEnergy f u ≤ M) :
    ∀ b, 0 < r b := by
  intro b
  have ht := ((continuous_apply b).continuousAt.tendsto).comp hlim
  have hh : (1-logistic M)^(k+1) ≤ r b := by
    apply ge_of_tendsto ht
    filter_upwards [hE] with n hn
    exact literal_periodic_target_positive f (ls n) M hn b
  exact (pow_pos (sub_pos.mpr (logistic_lt_one M)) _).trans_le hh

end GibbsFit.Binary
