import LyonsOverlap
import Mathlib.Analysis.Normed.Module.Convex
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace LyonsTransport

theorem analytic_transport {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (D : Set ℂ) (ho : IsOpen D) (hc : IsPreconnected D)
    (F : ℂ → L2 Ω μ) (hF : AnalyticOnNhd ℂ F D)
    (g : Ω → ℂ → ℂ) (hg : ∀ᵐ ω ∂μ, AnalyticOnNhd ℂ (g ω) D)
    (V : Set ℂ) (hV : IsOpen V) (hVD : (D ∩ V).Nonempty)
    (seed : ∀ x ∈ V, (fun ω => F x ω) =ᵐ[μ] fun ω => g ω x) :
    ∀ x ∈ D, (fun ω => F x ω) =ᵐ[μ] fun ω => g ω x := by
  apply transport_representative D hc F g hg _ V hV hVD seed
  intro z hz
  obtain ⟨P,R,hP⟩ := hF z hz
  obtain ⟨s,hs,hsD⟩ := EMetric.mem_nhds_iff.mp (ho.mem_nhds hz)
  obtain ⟨r,hr0,hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (lt_min hP.r_pos hs)
  let p : ℕ → L2 Ω μ := fun n => P n fun _ => 1
  have hp : Summable fun n => ‖p n‖*(r:ℝ)^n := by
    apply (P.summable_norm_mul_pow (hr.trans_le ((min_le_left _ _).trans hP.r_le))).of_nonneg_of_le
      (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg r.coe_nonneg _))
    intro n
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg r.coe_nonneg _)
    change ‖P n (fun _ => (1:ℂ))‖ ≤ ‖P n‖
    simpa only [Finset.prod_const_one, norm_one, mul_one] using (P n).le_opNorm (fun _ => (1:ℂ))
  have hr' : 0 < r := by exact_mod_cast hr0
  have hball (x : ℂ) (hx : x ∈ EMetric.ball z r) :
      x - z ∈ EMetric.ball (0:ℂ) r := by simpa [edist_dist,dist_eq_norm] using hx
  refine ⟨EMetric.ball z r, EMetric.isOpen_ball, ?_, EMetric.mem_ball_self hr0,
    (EMetric.ball_subset_ball (hr.le.trans (min_le_right _ _))).trans hsD,
    fun ω x => sampleSum p ω (x-z), ?_, ?_⟩
  · rw [show EMetric.ball z (r:ℝ≥0∞) = Metric.ball z (r:ℝ) by
      ext w; simp [EMetric.mem_ball, Metric.mem_ball, edist_dist]]
    exact (convex_ball z _).isPreconnected
  · filter_upwards [sampleSum_analytic_ae p r hr' hp] with ω hω
    intro x hx
    have han : AnalyticAt ℂ (fun y : ℂ => y-z) x := analyticAt_id.sub analyticAt_const
    exact (hω _ (hball x hx)).comp_of_eq han rfl
  · intro x hx
    have hxR := EMetric.ball_subset_ball (hr.le.trans (min_le_left _ _)) hx
    have H := (hP.hasSum_sub hxR).tsum_eq
    have H' (n : ℕ) : P n (fun _ => x-z) = (x-z)^n • p n := by
      have hh := (P n).map_smul_univ (fun _ => x-z) (fun _ => 1)
      simpa [p] using hh
    simp_rw [H'] at H
    rw [← H]
    apply sampleSum_realizes_L2 p r hp
    have hh := hball x hx
    exact (show ‖x-z‖ < (r:ℝ) by simpa [EMetric.mem_ball, edist_dist] using hh).le

#print axioms analytic_transport
