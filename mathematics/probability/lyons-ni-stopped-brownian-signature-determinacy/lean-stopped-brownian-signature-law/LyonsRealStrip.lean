import LyonsDisk
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.TaylorSeries

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace LyonsTransport

def radialTaylorCoeff (f : ℂ → ℂ) (x : ℝ) (n : ℕ) : ℂ :=
  (n.factorial : ℂ)⁻¹ * iteratedDeriv n f (x : ℂ)

def horizontalStrip (r : ℝ) : Set ℂ := {z | |z.im| < r}

theorem horizontalStrip_open (r : ℝ) : IsOpen (horizontalStrip r) :=
  isOpen_lt Complex.continuous_im.abs continuous_const

theorem horizontalStrip_preconnected (r : ℝ) : IsPreconnected (horizontalStrip r) := by
  have h : Convex ℝ (horizontalStrip r) := by
    simpa only [horizontalStrip,abs_lt,Set.setOf_and] using
      ((convex_halfSpace_im_gt (-r)).inter (convex_halfSpace_im_lt r))
  exact h.isPreconnected

theorem norm_sub_re (z : ℂ) : ‖z-(z.re:ℂ)‖ = |z.im| := by
  have h : z-(z.re:ℂ) = (z.im:ℂ)*Complex.I := by
    apply Complex.ext <;> simp
  rw [h,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]

theorem power_series_L2_analytic {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (p : ℕ → L2 Ω μ) (r : ℝ≥0) (hr : 0<r)
    (hp : Summable fun n => ‖p n‖*(r:ℝ)^n) :
    AnalyticOnNhd ℂ (fun z : ℂ => ∑' n, z^n • p n) (EMetric.ball 0 r) := by
  let P : FormalMultilinearSeries ℂ ℂ (L2 Ω μ) := fun n =>
    ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (p n)
  have hR : (r:ℝ≥0∞) ≤ P.radius :=
    P.le_radius_of_summable (by simpa [P, ContinuousMultilinearMap.norm_mkPiRing] using hp)
  have e : P.sum = (fun z : ℂ => ∑' n, z^n • p n) := by
    funext z
    unfold FormalMultilinearSeries.sum
    apply tsum_congr
    intro n
    simp [P,ContinuousMultilinearMap.mkPiRing_apply]
  rw [← e]
  exact (P.hasFPowerSeriesOnBall ((by exact_mod_cast hr : (0:ℝ≥0∞)<r).trans_le hR)).analyticOnNhd.mono
    (EMetric.ball_subset_ball hR)

/-- Raw real-center coefficient moments as in LLN (35) imply L² analyticity on
the horizontal strip. No strip holomorphy is assumed. -/
theorem l2_strip_from_radial_coefficients {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (f : Ω → ℂ → ℂ)
    (hf : ∀ ω, Differentiable ℂ (f ω))
    (R : ℝ) (hR : 0<R) (M : ℝ) (hM : 0≤M)
    (p : ℝ → ℕ → L2 Ω μ)
    (hcoeff : ∀ x n, (fun ω => p x n ω) =ᵐ[μ] fun ω => radialTaylorCoeff (f ω) x n)
    (hbound : ∀ x n, ‖p x n‖ ≤ M*(R⁻¹)^n) :
    ∃ F : ℂ → L2 Ω μ, AnalyticOnNhd ℂ F (horizontalStrip (R/2)) ∧
      ∀ z∈horizontalStrip (R/2), (fun ω => F z ω) =ᵐ[μ] fun ω => f ω z := by
  let r : ℝ≥0 := ⟨R/2,by positivity⟩
  have hr : 0<r := by change 0 < R/2; linarith
  have hs (x : ℝ) : Summable (fun n => ‖p x n‖*(r:ℝ)^n) := by
    have ht : Summable (fun n : ℕ => (R⁻¹*(r:ℝ))^n) := by
      apply summable_geometric_of_lt_one (by positivity)
      dsimp [r]
      have h : R⁻¹ * (R/2)=1/2 := by field_simp
      rw [h]
      norm_num
    apply (ht.mul_left M).of_nonneg_of_le (fun n => by positivity)
    intro n
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hbound x n) (by positivity)
  let S (x : ℝ) (z : ℂ) : L2 Ω μ := ∑' n, (z-(x:ℂ))^n • p x n
  have inDisk {x : ℝ} {z : ℂ} (hz : ‖z-(x:ℂ)‖ < r) :
      z-(x:ℂ)∈EMetric.ball (0:ℂ) r := by
    rw [EMetric.mem_ball,edist_zero_right]
    exact_mod_cast hz
  have hsrep (x : ℝ) (z : ℂ) (hz : ‖z-(x:ℂ)‖ ≤ r) :
      (fun ω => S x z ω) =ᵐ[μ] fun ω => f ω z := by
    have hAE : ∀ᵐ ω ∂μ, ∀ n, p x n ω = radialTaylorCoeff (f ω) x n := ae_all_iff.mpr (hcoeff x)
    filter_upwards [sampleSum_realizes_L2 (p x) r (hs x) _ hz,hAE] with ω h₁ h₂
    change S x z ω = f ω z
    rw [show S x z ω = sampleSum (p x) ω (z-(x:ℂ)) from h₁]
    unfold sampleSum
    simp_rw [h₂,radialTaylorCoeff]
    exact Complex.taylorSeries_eq_of_entire' (x:ℂ) z (hf ω)
  let F (z : ℂ) := S z.re z
  have Frep (z : ℂ) (hz : z∈horizontalStrip (R/2)) :
      (fun ω => F z ω) =ᵐ[μ] fun ω => f ω z := by
    apply hsrep
    rw [norm_sub_re]
    exact hz.le
  refine ⟨F,?_,Frep⟩
  intro z hz
  let x := z.re
  have hz' : ‖z-(x:ℂ)‖ < r := by simpa [x,norm_sub_re] using hz
  have hzF : AnalyticAt ℂ (fun w : ℂ => w-(x:ℂ)) z :=
    (analyticAt_id (𝕜 := ℂ) (z := z)).sub analyticAt_const
  have hSS := (power_series_L2_analytic (p x) r hr (hs x)) _ (inDisk hz')
  have hS : AnalyticAt ℂ (S x) z := hSS.comp (f := fun w : ℂ => w-(x:ℂ)) (x := z) hzF
  apply (analyticAt_congr (f := S x) (g := F) ?_).mp hS
  have ht : {w : ℂ | ‖w-(x:ℂ)‖ < (r:ℝ)} ∈ 𝓝 z :=
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds hz'
  filter_upwards [(horizontalStrip_open _).mem_nhds hz,ht] with w hw hw'
  exact Lp.ext ((hsrep x w hw'.le).trans (Frep w hw).symm)

end LyonsTransport
