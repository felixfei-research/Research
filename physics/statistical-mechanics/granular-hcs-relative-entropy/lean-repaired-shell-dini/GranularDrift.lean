import GranularRepair
import GranularDini
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Filter Set MeasureTheory
open scoped Topology
namespace GranularLocal

noncomputable def driftFunctional (f g B : Vel→ℝ) : ℝ := ∫ v, (f v-g v)*B v

noncomputable def entropyProduction (σ : Measure Impact) (e : ℝ) (f g B : Vel→ℝ) : ℝ :=
    collisionWeak σ volume e f (testLog f g)+cooling e f*driftFunctional f g B

theorem drift_trial_limit (R : ℕ→ℝ) (hR : ∀ j,1≤R j) (hRt : Tendsto R atTop atTop)
    (f g ρ₀ ρ₁ η B : Vel→ℝ) (M : ℝ) {C : ℝ} (hC : 0≤C)
    (hbase : Integrable (fun v => (f v-g v)*B v) volume)
    (h0 : Integrable (fun v => ρ₀ v*B v) volume)
    (h1 : Integrable (fun v => ρ₁ v*B v) volume)
    (hShell : ∀ j, Integrable (fun v => dilate (R j) η v*B v) volume)
    (hTail : ∀ j, |∫ v, dilate (R j) η v*B v|≤C*(1+R j)) :
    Tendsto (fun j => driftFunctional (repairedTrial f ρ₀ ρ₁ η (R j) M) g B)
      atTop (𝓝 (driftFunctional f g B)) := by
  let a₀ j := γ₀ ρ₀ ρ₁ η (R j) M
  let a₁ j := γ₁ ρ₀ ρ₁ η (R j) M
  have hR0 j : 0<R j := zero_lt_one.trans_le (hR j)
  obtain ⟨hγ₀,hγ₁⟩ := repair_coefficients_vanish ρ₀ ρ₁ η M R hR0 hRt
  have heq j : driftFunctional (repairedTrial f ρ₀ ρ₁ η (R j) M) g B =
      driftFunctional f g B + a₀ j*(∫ v,ρ₀ v*B v) + a₁ j*(∫ v,ρ₁ v*B v) +
        (M/(R j)^3)*(∫ v, dilate (R j) η v*B v) := by
    unfold driftFunctional
    have hh : (fun v => (repairedTrial f ρ₀ ρ₁ η (R j) M v-g v)*B v) =
      fun v => (f v-g v)*B v + a₀ j*(ρ₀ v*B v) + a₁ j*(ρ₁ v*B v) +
      (M/(R j)^3)*(dilate (R j) η v*B v) := by
      funext v
      unfold repairedTrial trial core a₀ a₁
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [hh]
    change (∫ v, (((fun v => (f v-g v)*B v)+(fun v => a₀ j*(ρ₀ v*B v)))+
      (fun v => a₁ j*(ρ₁ v*B v))) v + (M/(R j)^3)*(dilate (R j) η v*B v)) = _
    rw [integral_add ((hbase.add (h0.const_mul (a₀ j))).add (h1.const_mul (a₁ j))) ((hShell j).const_mul (M/(R j)^3))]
    rw [show (∫ v, (((fun v => (f v-g v)*B v)+(fun v => a₀ j*(ρ₀ v*B v)))+
      (fun v => a₁ j*(ρ₁ v*B v))) v) = _ from integral_add (hbase.add (h0.const_mul (a₀ j))) (h1.const_mul (a₁ j))]
    rw [show (∫ v, (((fun v => (f v-g v)*B v)+(fun v => a₀ j*(ρ₀ v*B v)))) v) = _ from integral_add hbase (h0.const_mul (a₀ j))]
    simp only [integral_const_mul]
  have ht : Tendsto (fun j => (M/(R j)^3)*(∫ v, dilate (R j) η v*B v)) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [dist_zero_right,Real.norm_eq_abs]
    apply squeeze_zero (g:=fun j => (|M| * C)*(((R j)⁻¹)^3+((R j)⁻¹)^2))
    · intro j; positivity
    · intro j
      rw [abs_mul,abs_div,abs_of_pos (pow_pos (hR0 j) _)]
      have hh := mul_le_mul_of_nonneg_left (hTail j) (show 0≤|M| /(R j)^3 by have := hR0 j; positivity)
      exact hh.trans_eq (by field_simp [(hR0 j).ne'] <;> ring)
    · have hi := tendsto_inv_atTop_zero.comp hRt
      simpa [Function.comp_def] using ((hi.pow 3).add (hi.pow 2)).const_mul (|M| * C)
  have hh := ((((tendsto_const_nhds : Tendsto (fun _ : ℕ => driftFunctional f g B) atTop (𝓝 (driftFunctional f g B))).add (hγ₀.mul_const (∫ v, ρ₀ v*B v))).add
    (hγ₁.mul_const (∫ v, ρ₁ v*B v))).add ht)
  simpa only [heq,zero_mul,add_zero,a₀,a₁] using hh

theorem log_envelope_of_exponential_tail {g f : Vel→ℝ} {c K U : ℝ}
    (hc : 0<c) (hK : 0≤K) (hU : 0<U)
    (hg : ∀ v, c*Real.exp (-K*‖v‖)≤g v)
    (hf : ∀ v, (1/2)*g v≤f v ∧ f v≤U) :
    ∀ v, |testLog f g v|≤(|Real.log (1/2)|+|Real.log (U/c)|+K)*(1+‖v‖) := by
  intro v
  have hpre : 0<c*Real.exp (-K*‖v‖) := by positivity
  have hg0 : 0<g v := hpre.trans_le (hg v)
  have hf0 : 0<f v := (mul_pos (by norm_num) hg0).trans_le (hf v).1
  have hl : Real.log (1/2) ≤ testLog f g v :=
    Real.log_le_log (by norm_num) ((le_div_iff₀ hg0).mpr (hf v).1)
  have hu : testLog f g v≤Real.log (U/c)+K*‖v‖ := by
    unfold testLog
    refine (Real.log_le_log (div_pos hf0 hg0) (((div_le_div_of_nonneg_right (hf v).2 hg0.le).trans (div_le_div_of_nonneg_left hU.le hpre (hg v))))).trans_eq ?_
    rw [Real.log_div (ne_of_gt hU) hpre.ne',Real.log_mul hc.ne' (Real.exp_ne_zero _),
      Real.log_exp,Real.log_div hU.ne' hc.ne']
    ring
  have hx : 0 ≤ |Real.log (1/2)|+|Real.log (U/c)|+K := by positivity
  have hnorm : 0≤‖v‖ := norm_nonneg v
  rw [abs_le]
  refine ⟨?_,?_⟩
  · have hd := mul_nonneg hx hnorm
    linarith only [hl, neg_abs_le (Real.log (1/2)),abs_nonneg (Real.log (U/c)),hK,hd]
  · have hd := mul_nonneg (show 0≤|Real.log (1/2)|+|Real.log (U/c)| by positivity) hnorm
    nlinarith only [hu,le_abs_self (Real.log (U/c)),abs_nonneg (Real.log (1/2)),hK,hd]

end GranularLocal
