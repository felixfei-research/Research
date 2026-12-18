import BGKEnergyOrbit
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Order.MonotoneContinuity

noncomputable section
namespace BGKEnergyOrbit
open MeasureTheory Set Filter
open scoped Topology

def clock (u : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, u t

theorem clock_derivative {u : ℝ → ℝ} (hu : Continuous u) (x : ℝ) :
    HasDerivAt (clock u) (u x) x := by
  apply intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable _ _)
  · exact hu.stronglyMeasurable.stronglyMeasurableAtFilter
  · exact hu.continuousAt

theorem clock_shift {u : ℝ → ℝ} {p : ℝ} (hu : Continuous u)
    (hp : Function.Periodic u p) (x : ℝ) :
    clock u (x+p)=clock u x+clock u p := by
  unfold clock
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hu.intervalIntegrable 0 x) (hu.intervalIntegrable x (x+p))]
  congr 1
  simpa only [zero_add] using (hp.intervalIntegral_add_eq x 0)

theorem clock_inverse {u : ℝ → ℝ} {d : ℝ} (hd : 0<d) (hu : Continuous u)
    (hl : ∀ x, d≤u x) :
    ∃ e : ℝ ≃o ℝ, (∀ x,e x=clock u x) ∧
      ∀ x, HasDerivAt e.symm (1/u (e.symm x)) x := by
  have hder := clock_derivative hu
  have hm : StrictMono (clock u) :=
    strictMono_of_deriv_pos (fun x => by rw [(hder x).deriv]; exact hd.trans_le (hl x))
  have H : Monotone (fun x : ℝ => clock u x-d*x) := by
    apply monotone_of_deriv_nonneg
    · exact fun x => ((hder x).sub ((hasDerivAt_id x).const_mul d)).differentiableAt
    · intro x
      have hx : HasDerivAt (fun y : ℝ => clock u y-d*y) (u x-d) x := by
        simpa only [Pi.sub_apply,id_eq,mul_one] using (hder x).sub ((hasDerivAt_id x).const_mul d)
      rw [hx.deriv]
      simpa using sub_nonneg.mpr (hl x)
  have hc : clock u 0=0 := by simp [clock]
  have hs : Function.Surjective (clock u) := by
    intro y
    let n := (|y|+1)/d
    have hp : 0≤n := by dsimp [n]; positivity
    have h₁ := H (neg_nonpos.mpr hp)
    have h₂ := H hp
    dsimp only at h₁ h₂
    rw [hc] at h₁ h₂
    have hdn : d*n=|y|+1 := by dsimp [n]; field_simp
    have hlow : clock u (-n)≤y := by nlinarith [neg_abs_le y]
    have hhigh : y≤clock u n := by nlinarith [le_abs_self y]
    exact intermediate_value_Icc (by linarith : -n≤n)
      (fun x _ => (hder x).continuousAt.continuousWithinAt) ⟨hlow,hhigh⟩
      |>.imp (fun _ h => h.2)
  let e := hm.orderIsoOfSurjective _ hs
  have he (x : ℝ) : e x=clock u x := rfl
  refine ⟨e,he,fun x => ?_⟩
  have hn : u (e.symm x) ≠ 0 := (hd.trans_le (hl _)).ne'
  simpa only [one_div] using
    (hder (e.symm x)).of_local_left_inverse e.symm.continuous.continuousAt hn
      (.of_forall (fun y => (he _).symm.trans (e.apply_symm_apply y)))

end BGKEnergyOrbit
