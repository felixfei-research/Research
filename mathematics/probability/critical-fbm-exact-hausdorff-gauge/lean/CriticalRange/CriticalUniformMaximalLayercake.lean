import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The strong bound needed in the critical maximal argument genuinely
follows from the truncated weak tail by layer cake and Tonelli.
The exponent-dependent bound is made a single geometric constant
after weighting by one more power of the true smoothed density. -/

open Set Filter MeasureTheory
open scoped ENNReal

namespace CriticalRange
noncomputable section

def criticalHighCut {α : Type*} (f : α → ℝ≥0∞) (t : ℝ) (a : α) : ℝ≥0∞ :=
  if t<2*(f a).toReal then f a else 0

theorem critical_high_cut_measurable {α : Type*} [MeasurableSpace α]
    (f : α → ℝ≥0∞) (hf : Measurable f) :
    Measurable (fun p : ℝ × α => criticalHighCut f p.1 p.2) :=
  Measurable.ite (measurableSet_lt measurable_fst
    (measurable_const.mul ((hf.comp measurable_snd).ennreal_toReal)))
    (hf.comp measurable_snd) measurable_const

private theorem critical_lintegral_truncated_natural_power (b : ℝ) (hb : 0≤b)
    (m : ℕ) (hm : 0<m) :
    (∫⁻ t in Ioi (0:ℝ), if t<b then ENNReal.ofReal (t^(m-1)) else 0) =
      ENNReal.ofReal (b^m)/(m:ℝ≥0∞) := by
  let Q : Measure Unit := Measure.dirac ()
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  have hm₀ : (m:ℝ≥0∞) ≠ 0 := by positivity
  have hmTop : (m:ℝ≥0∞) ≠ ∞ := by simp
  have hw (t : ℝ) : Q {a : Unit | t<b} = if t<b then 1 else 0 := by
    by_cases ht : t<b <;> simp [Q,ht]
  have hp (t : ℝ) : t^((m:ℝ)-1) = t^(m-1) := by
    rw [← Nat.cast_one,← Nat.cast_sub (show 1≤m from hm),Real.rpow_natCast]
  have H := lintegral_rpow_eq_lintegral_meas_lt_mul Q (f := fun _ : Unit => b)
    (Filter.Eventually.of_forall (fun _ => hb)) measurable_const.aemeasurable hm'
  simp only [lintegral_const,measure_univ,mul_one,Real.rpow_natCast,ENNReal.ofReal_natCast] at H
  apply (ENNReal.eq_div_iff hm₀ hmTop).2
  calc
    _ = (m:ℝ≥0∞) * ∫⁻ t in Ioi (0:ℝ), Q {a : Unit | t<b} * ENNReal.ofReal (t^((m:ℝ)-1)) := by
      congr 1
      apply lintegral_congr
      intro t
      have he : Q {a : Unit | t<b} * ENNReal.ofReal (t^((m:ℝ)-1)) =
          (if t<b then 1 else 0) * ENNReal.ofReal (t^(m-1)) :=
        congrArg₂ (fun (u v : ℝ≥0∞) => u*v) (hw t) (congrArg ENNReal.ofReal (hp t))
      rw [he]
      by_cases ht : t<b <;> simp [ht]
    _ = _ := H.symm

private theorem critical_layercake_div_factor {t : ℝ} (ht : 0<t)
    (m : ℕ) (hm : 0<m) :
    ENNReal.ofReal (t^m) / ENNReal.ofReal (t/2) =
      (2:ℝ≥0∞)*ENNReal.ofReal (t^(m-1)) := by
  rw [← ENNReal.ofReal_div_of_pos (by positivity : 0<t/2),
    show (2:ℝ≥0∞)=ENNReal.ofReal (2:ℝ) by norm_num,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
  congr 1
  have he : m-1+1=m := Nat.sub_add_cancel hm
  nth_rw 1 [← he,pow_succ]
  field_simp [ht.ne']
  <;> ring

theorem critical_strong_power_from_truncated_weak_tail {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] (f g : α → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g)
    (hfTop : ∀ a, f a≠∞) (hgTop : ∀ a, g a≠∞) (A : ℝ≥0∞)
    (hTail : ∀ t : ℝ, 0<t → μ {a | t<(g a).toReal} ≤
      A*(∫⁻ a, criticalHighCut f t a ∂μ)/ENNReal.ofReal (t/2))
    (m : ℕ) (hm : 0<m) :
    (∫⁻ a, (g a)^(m+1) ∂μ) ≤
      (2:ℝ≥0∞)^(m+2)*A * ∫⁻ a, (f a)^(m+1) ∂μ := by
  let p : ℝ≥0∞ := ((m+1:ℕ):ℝ≥0∞)
  let v := volume.restrict (Ioi (0:ℝ))
  let K : ℝ × α → ℝ≥0∞ := fun q => criticalHighCut f q.1 q.2 * ENNReal.ofReal (q.1^(m-1))
  have hp : (0:ℝ)<(m+1:ℕ) := by positivity
  have hm₀ : (m:ℝ≥0∞)≠0 := by positivity
  have hmTop : (m:ℝ≥0∞)≠∞ := by simp
  have hK : Measurable K := (critical_high_cut_measurable f hf).mul
    (ENNReal.measurable_ofReal.comp (measurable_fst.pow_const _))
  have hKi (t : ℝ) : Measurable (fun a => K (t,a)) := hK.comp measurable_prodMk_left
  have hF (a : α) : Measurable (fun t : ℝ =>
      if t<2*(f a).toReal then ENNReal.ofReal (t^(m-1)) else 0) :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const)
      (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)) measurable_const
  have hKg (a : α) : (∫⁻ t, K (t,a) ∂v) =
      ((2:ℝ≥0∞)^m / (m:ℝ≥0∞))*(f a)^(m+1) := by
    let b := 2*(f a).toReal
    have hb : 0≤b := by dsimp only [b]; positivity
    have hb₂ : ENNReal.ofReal b = 2*f a := by
      unfold b
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_toReal (hfTop a)]
      norm_num
    calc
      _ = ∫⁻ t, f a*(if t<b then ENNReal.ofReal (t^(m-1)) else 0) ∂v := by
        apply lintegral_congr
        intro t
        by_cases ht : t<b <;> simp [K,criticalHighCut,b] at ht ⊢ <;> simp [ht]
      _ = f a * ∫⁻ t, (if t<b then ENNReal.ofReal (t^(m-1)) else 0) ∂v :=
        lintegral_const_mul _ (hF a)
      _ = f a*(ENNReal.ofReal (b^m)/(m:ℝ≥0∞)) := by
        rw [critical_lintegral_truncated_natural_power b hb m hm]
      _ = _ := by rw [ENNReal.ofReal_pow hb,hb₂,mul_pow,pow_succ,div_eq_mul_inv,div_eq_mul_inv]; ac_rfl
  have hLp : (∫⁻ a, (g a)^(m+1) ∂μ) =
      p * ∫⁻ t, μ {a | t<(g a).toReal} * ENNReal.ofReal (t^m) ∂v := by
    have Hr := lintegral_rpow_eq_lintegral_meas_lt_mul μ (f := fun a => (g a).toReal)
      (Filter.Eventually.of_forall (fun _ => ENNReal.toReal_nonneg))
      hg.ennreal_toReal.aemeasurable hp
    have he (a : α) : ENNReal.ofReal ((g a).toReal ^ (m+1)) = (g a)^(m+1) := by
      rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (hgTop a)]
    have he' (t : ℝ) : t^(((m+1:ℕ):ℝ)-1) = t^m := by
      rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,Real.rpow_natCast]
    simpa only [p,v,Real.rpow_natCast,ENNReal.ofReal_natCast,he,he'] using Hr
  have hscale : ((m+1:ℕ):ℝ≥0∞)/(m:ℝ≥0∞) ≤ 2 := by
    apply (ENNReal.div_le_iff hm₀ hmTop).2
    calc
      _ = (m:ℝ≥0∞)+1 := by simp
      _ ≤ (m:ℝ≥0∞)+(m:ℝ≥0∞) := add_le_add_left (by exact_mod_cast hm) _
      _ = _ := (two_mul _).symm
  calc
    _ = _ := hLp
    _ ≤ p * ∫⁻ t, (2*A)*(∫⁻ a, K (t,a) ∂μ) ∂v := by
      apply mul_le_mul_left'
      apply lintegral_mono_ae
      filter_upwards [self_mem_ae_restrict (μ:=volume) (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))]
        with t ht
      have ht' : 0<t := ht
      calc
        _ ≤ (A*(∫⁻ a, criticalHighCut f t a ∂μ)/ENNReal.ofReal (t/2)) * ENNReal.ofReal (t^m) :=
          mul_le_mul_right' (hTail t ht') _
        _ = (2*A)*((∫⁻ a, criticalHighCut f t a ∂μ)*ENNReal.ofReal (t^(m-1))) := by
          rw [show (A*(∫⁻ a, criticalHighCut f t a ∂μ)/ENNReal.ofReal (t/2))*ENNReal.ofReal (t^m) =
             A*(∫⁻ a, criticalHighCut f t a ∂μ)*(ENNReal.ofReal (t^m)/ENNReal.ofReal (t/2))
             by simp only [div_eq_mul_inv]; ac_rfl,
            critical_layercake_div_factor ht' m hm]
          ac_rfl
        _ = _ := by
          have hcut : Measurable (fun a : α => criticalHighCut f t a) :=
            Measurable.ite (measurableSet_lt measurable_const
              (measurable_const.mul hf.ennreal_toReal)) hf measurable_const
          rw [show (∫⁻ a, K (t,a) ∂μ) =
              (∫⁻ a, criticalHighCut f t a ∂μ)*ENNReal.ofReal (t^(m-1)) by
            change (∫⁻ a, criticalHighCut f t a * ENNReal.ofReal (t^(m-1)) ∂μ) = _
            exact lintegral_mul_const _ hcut]
    _ = p * ((2*A) * ∫⁻ t, ∫⁻ a, K (t,a) ∂μ ∂v) := by
      rw [lintegral_const_mul _ hK.lintegral_prod_right']
    _ = p * ((2*A) * ∫⁻ a, ∫⁻ t, K (t,a) ∂v ∂μ) := by
      rw [lintegral_lintegral_swap hK.aemeasurable]
    _ = p * ((2*A) * ((2:ℝ≥0∞)^m/(m:ℝ≥0∞) * ∫⁻ a, (f a)^(m+1) ∂μ)) := by
      simp_rw [hKg]
      rw [lintegral_const_mul _ (hf.pow_const (m+1))]
    _ = (p/(m:ℝ≥0∞))*((2:ℝ≥0∞)^(m+1)*A * ∫⁻ a, (f a)^(m+1) ∂μ) := by
      rw [pow_succ]
      simp only [div_eq_mul_inv]
      ac_rfl
    _ ≤ _ := by
      change (((m+1:ℕ):ℝ≥0∞)/(m:ℝ≥0∞))*_ ≤ _
      refine (mul_le_mul_right' hscale _).trans_eq ?_
      rw [show (2:ℝ≥0∞)^(m+2) = (2:ℝ≥0∞)^(m+1)*(2:ℝ≥0∞) from pow_succ _ _]
      ac_rfl

end
end CriticalRange
