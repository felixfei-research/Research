import GibbsPartition
open scoped BigOperators
open Filter Set
namespace GibbsFit
variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
variable (s t : E → V)
noncomputable def pressure (hs : Function.Surjective s) (q : E → ℝ)
    (hq : Flow s t q) (f : E → ℝ) : ℝ :=
  (logPartition_subadditive s t f hs q hq).lim
theorem pressure_tendsto (hs : Function.Surjective s) (q : E → ℝ) (hq : Flow s t q)
    (f : E → ℝ) :
    Tendsto (fun n => logPartition s t f n / n) atTop (nhds (pressure s t hs q hq f)) := by
  obtain ⟨L, hh,-⟩ := exists_path_pressure s t f hs q hq
  have b : BddBelow (range fun n => logPartition s t f n / n) := by
    refine ⟨min 0 (-mean q f), ?_⟩
    rintro _ ⟨n,rfl⟩
    by_cases hn : n = 0
    · subst n; simp
    · apply (min_le_right _ _).trans
      apply (le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hn)).2
      nlinarith [path_logPartition_lower s t f hs q hq n]
  exact (logPartition_subadditive s t f hs q hq).tendsto_lim b

theorem pressure_lower (hs : Function.Surjective s) (q : E → ℝ) (hq : Flow s t q)
    (f : E → ℝ) (p : E → ℝ) (hp : Flow s t p) :
    -mean p f ≤ pressure s t hs q hq f := by
  apply ge_of_tendsto (pressure_tendsto s t hs q hq f)
  filter_upwards [eventually_ne_atTop 0] with n hn
  apply (le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hn)).2
  nlinarith [path_logPartition_lower s t f hs p hp n]

theorem logPartition_energy_compare (hs : Function.Surjective s) (q : E → ℝ)
    (hq : Flow s t q) (f g : E → ℝ) (C : ℝ)
    (hd : ∀ e, g e - f e ≤ C) (n : ℕ) :
    logPartition s t f n ≤ logPartition s t g n + n*C := by
  classical
  have he (w : Path s t n) : ∑ i, (g (w.val i) - f (w.val i)) ≤ (n:ℝ)*C := by
    calc
      _ ≤ ∑ _i : Fin n, C := Finset.sum_le_sum (fun i _ => hd (w.val i))
      _ = _ := by simp
  simp only [Finset.sum_sub_distrib] at he
  have hterm (w : Path s t n) : Real.exp (-(∑ i, f (w.val i))) ≤
      Real.exp ((n:ℝ)*C) * Real.exp (-(∑ i, g (w.val i))) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith [he w]
  unfold logPartition
  have hp := path_sum_pos s t g hs q hq n
  rw [add_comm, ← Real.log_exp ((n:ℝ)*C), ← Real.log_mul (Real.exp_pos _).ne' hp.ne']
  apply Real.log_le_log (path_sum_pos s t f hs q hq n)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun w _ => hterm w)

theorem pressure_energy_compare (hs : Function.Surjective s) (q : E → ℝ)
    (hq : Flow s t q) (f g : E → ℝ) (C : ℝ)
    (hd : ∀ e, g e - f e ≤ C) :
    pressure s t hs q hq f ≤ pressure s t hs q hq g + C := by
  apply le_of_tendsto_of_tendsto (pressure_tendsto s t hs q hq f)
    ((pressure_tendsto s t hs q hq g).add tendsto_const_nhds)
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  apply (div_le_iff₀ hn').2
  have h := logPartition_energy_compare s t hs q hq f g C hd n
  calc
    _ ≤ logPartition s t g n + n*C := h
    _ = (logPartition s t g n / n + C) * n := by
      rw [add_mul, div_mul_cancel₀ _ hn'.ne', mul_comm C]

theorem pressure_lipschitz (hs : Function.Surjective s) (q : E → ℝ) (hq : Flow s t q) :
    LipschitzWith 1 (pressure s t hs q hq) := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  have h (u v : E → ℝ) (e : E) : u e - v e ≤ dist u v := by
    have hn : ‖(u-v) e‖ ≤ ‖u-v‖ := norm_le_pi_norm (u-v) e
    rw [dist_eq_norm]
    have hh := le_abs_self (u e - v e)
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using hh.trans hn
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  apply abs_le.mpr
  constructor
  · have h' := pressure_energy_compare s t hs q hq g f (dist f g) (h f g)
    linarith
  · have h' := pressure_energy_compare s t hs q hq f g (dist f g)
      (fun e => by rw [dist_comm]; exact h g f e)
    linarith
end GibbsFit
