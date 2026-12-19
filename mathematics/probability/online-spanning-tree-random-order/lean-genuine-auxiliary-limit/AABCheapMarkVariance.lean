import AABVarianceBounded

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators
noncomputable section
namespace AABFluid
open Classical

variable {E : Type*} [Fintype E]

theorem unitUniform_price_mass {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    unitUniform (Iic p) = ENNReal.ofReal p := by
  rw [unitUniform,Measure.restrict_apply measurableSet_Iic]
  have hx : Iic p ∩ Icc (0:ℝ) 1 = Icc 0 p := by
    ext x
    simp only [mem_inter_iff,mem_Iic,mem_Icc]
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans hp'⟩⟩
  rw [hx,Real.volume_Icc,sub_zero]

theorem genuine_price_mass (e : E) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (genuineMarkedArrival E).real {u | (u e).2 ≤ p} = p := by
  have hm : MeasurePreserving (fun u : OfferSample E => (u e).2)
      (genuineMarkedArrival E) unitUniform :=
    (measurePreserving_snd (μ:=unitUniform) (ν:=unitUniform)).comp
      (measurePreserving_eval (fun _ : E => offerLaw) e)
  change ((genuineMarkedArrival E) ((fun u : OfferSample E => (u e).2) ⁻¹' Iic p)).toReal = p
  rw [← Measure.map_apply hm.measurable measurableSet_Iic,hm.map_eq,
    unitUniform_price_mass hp hp',ENNReal.toReal_ofReal hp]

theorem actual_replay_cheap_mark_second_moment (h : ℝ) (h0 : 0 ≤ h) (hh : h < 1)
    (F : Replay E) (hF : ∀ e, Measurable (F e))
    (C p : ℝ) (hC : 0 ≤ C) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hbound : ∀ e z, ‖F e z‖ ≤ C)
    (hcut : ∀ e a u w, p < w → F e (a,u,w) = 0) :
    (∫ u,(replayTerminalError h F u)^2 ∂genuineMarkedArrival E) ≤
      Fintype.card E * (C^2*p) := by
  let m := genuineMarkedArrival E
  have h1 (e : E) : (∫ u,(replayJump h F u e)^2 ∂m) ≤ C^2*p := by
    let S : Set (OfferSample E) := {u | (u e).2 ≤ p}
    have hS : MeasurableSet S := measurableSet_le (measurable_snd.comp (measurable_pi_apply e))
      measurable_const
    have hi : Integrable (S.indicator (fun _ => C^2)) m := (integrable_const _).indicator hS
    have hb (u : OfferSample E) : (replayJump h F u e)^2 ≤ S.indicator (fun _ => C^2) u := by
      by_cases hu : u ∈ S
      · rw [Set.indicator_of_mem hu]
        have hj := replayJump_norm_le h F C hC hbound u e
        rw [Real.norm_eq_abs] at hj
        nlinarith only [sq_abs (replayJump h F u e),
          pow_le_pow_left₀ (abs_nonneg _) hj (2 : ℕ)]
      · have hu' : p < (u e).2 := lt_of_not_ge hu
        rw [Set.indicator_of_notMem hu]
        have hj : replayJump h F u e = 0 := by
          unfold replayJump
          split
          · exact hcut e _ _ _ hu'
          · rfl
        simp [hj]
    have ht := integral_mono_of_nonneg (ae_of_all m (fun u => sq_nonneg (replayJump h F u e)))
      hi (ae_of_all m hb)
    rw [integral_indicator hS,integral_const,smul_eq_mul,Measure.real,
      Measure.restrict_apply_univ,← Measure.real,genuine_price_mass e hp hp',mul_comm] at ht
    exact ht
  rw [bounded_replay_ito_isometry h h0 hh F hF C hC hbound]
  simpa using Finset.sum_le_sum (fun e (_ : e ∈ Finset.univ) => h1 e)

theorem actual_replay_MST_Terminal_L2 (h : ℝ) (h0 : 0 ≤ h) (hh : h < 1)
    (n : ℕ) (hn : 0 < n) (hcard : Fintype.card E ≤ n^2)
    (F : Replay E) (hF : ∀ e, Measurable (F e))
    (A M : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M) (hMn : M ≤ n)
    (hbound : ∀ e z, ‖F e z‖ ≤ A/n)
    (hcut : ∀ e a u w, M/n < w → F e (a,u,w) = 0) :
    (∫ u,(replayTerminalError h F u)^2 ∂genuineMarkedArrival E) ≤ A^2*M/n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : (Fintype.card E : ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hcard
  calc
    _ ≤ (Fintype.card E : ℝ) * ((A/n)^2*(M/n)) :=
      actual_replay_cheap_mark_second_moment h h0 hh F hF (A/n) (M/n)
        (div_nonneg hA hn'.le) (div_nonneg hM hn'.le) ((div_le_one hn').mpr hMn) hbound hcut
    _ ≤ (n:ℝ)^2*((A/n)^2*(M/n)) := mul_le_mul_of_nonneg_right he
      (mul_nonneg (sq_nonneg _) (div_nonneg hM hn'.le))
    _ = _ := by field_simp

#print axioms actual_replay_MST_Terminal_L2
end AABFluid
