import HairerMaxwell
import Mathlib.Analysis.Calculus.MeanValue

open MeasureTheory Filter Set
open scoped Topology
namespace HairerCritical

theorem phase_sub_norm (u x y : ℝ) : ‖phase u x-phase u y‖=‖phase u (x-y)-1‖ := by
  have hh : x = (x-y)+y := by ring
  nth_rw 1 [hh]
  rw [phase_add,← sub_one_mul, norm_mul,norm_phase,mul_one]

theorem phase_test_transfer
    {E : Type*} [MeasurableSpace E] (ν : ℕ→Measure E) [∀ j,IsProbabilityMeasure (ν j)]
    (X Y : ℕ→E→ℝ) (hmX : ∀j,Measurable (X j)) (hmY : ∀j,Measurable (Y j))
    (hXY : ∀ δ > 0, Tendsto (fun j => (ν j).real {z | δ < |X j z-Y j z|}) atTop (𝓝 0))
    (u : ℝ) :
    Tendsto (fun j => (∫ z, phase u (X j z) ∂ν j) - ∫ z, phase u (Y j z) ∂ν j)
      atTop (𝓝 0) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [dist_zero_right]
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall (fun j => ha.trans_le (norm_nonneg _))
  · intro a ha
    have hphase : Continuous (phase u) := by unfold phase; fun_prop
    have hz : phase u 0=1 := by simp [phase]
    have hc := Metric.continuousAt_iff.mp (hphase.continuousAt (x:=0)) (a/2) (by positivity)
    obtain ⟨d,hd,hsmall⟩ := hc
    have hev := (hXY (d/2) (by positivity)).eventually_lt_const (show 0<a/4 by positivity)
    filter_upwards [hev] with j hj
    let bad : Set E := {z | d/2 < |X j z-Y j z|}
    have hm : MeasurableSet bad := measurableSet_lt measurable_const (((hmX j).sub (hmY j)).abs)
    have hix : Integrable (fun z => phase u (X j z)) (ν j) :=
      Integrable.of_bound (by have := hmX j; unfold phase; fun_prop) 1 (by simp)
    have hiy : Integrable (fun z => phase u (Y j z)) (ν j) :=
      Integrable.of_bound (by have := hmY j; unfold phase; fun_prop) 1 (by simp)
    have hi : Integrable (fun z => a/2+bad.indicator (fun _ => (2:ℝ)) z) (ν j) :=
      (integrable_const _).add ((integrable_const _).indicator hm)
    rw [← integral_sub hix hiy]
    refine (norm_integral_le_integral_norm _).trans_lt ?_
    calc
      _ ≤ ∫ z, (a/2+bad.indicator (fun _ => (2:ℝ)) z) ∂ν j := by
        apply integral_mono (hix.sub hiy).norm hi
        intro z
        change ‖phase u (X j z)-phase u (Y j z)‖ ≤ a/2+bad.indicator (fun _ => (2:ℝ)) z
        by_cases h : z∈bad
        · rw [indicator_of_mem h]
          have hh := norm_sub_le (phase u (X j z)) (phase u (Y j z))
          simp only [norm_phase] at hh
          linarith only [hh,ha]
        · rw [indicator_of_notMem h,add_zero,phase_sub_norm]
          have hd' : dist (X j z-Y j z) 0<d := by
            rw [dist_zero_right,Real.norm_eq_abs]
            exact (le_of_not_gt h).trans_lt (by linarith)
          have hh := hsmall hd'
          exact (by simpa only [hz,dist_eq_norm] using hh.le)
      _ < a := by
        rw [integral_add (integrable_const _) ((integrable_const _).indicator hm),
          integral_const,integral_indicator hm,integral_const,measureReal_restrict_apply_univ]
        simp only [measureReal_univ_eq_one,smul_eq_mul,one_mul]
        show a/2+(ν j).real bad*2<a
        change (ν j).real bad<a/4 at hj
        linarith

end HairerCritical
