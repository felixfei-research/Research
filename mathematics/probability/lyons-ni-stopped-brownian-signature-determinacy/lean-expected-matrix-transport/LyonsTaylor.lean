import LyonsDevelopment
import Mathlib.Analysis.Analytic.Uniqueness
open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace LyonsTransport

theorem source_taylor_coefficients {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (F : ℂ → L2 Ω μ) (D : Set ℂ) (hD : IsOpen D) (h0 : (0:ℂ) ∈ D)
    (Fanalytic : AnalyticAt ℂ F 0)
    (a : Ω → ℕ → ℂ) (ha : ∀ᵐ ω ∂μ, ∀ r : ℝ≥0, Summable fun n => ‖a ω n‖ * (r:ℝ)^n)
    (l : ℕ → L2 Ω μ) (hl : ∀ n, (fun ω => l n ω) =ᵐ[μ] fun ω => a ω n)
    (hF : ∀ x ∈ D, (fun ω => F x ω) =ᵐ[μ] fun ω => ∑' n, a ω n*x^n) :
    ∃ r : ℝ≥0, 0 < r ∧ (Summable fun n => ‖l n‖ * (r:ℝ)^n) ∧
      ∀ x ∈ Metric.ball 0 (r:ℝ), HasSum (fun n => x^n • l n) (F x) := by
  obtain ⟨P,R,hP⟩ := Fanalytic
  obtain ⟨s,hs,hsD⟩ := EMetric.mem_nhds_iff.mp (hD.mem_nhds h0)
  obtain ⟨r,hr0,hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (lt_min hP.r_pos hs)
  let U := EMetric.ball (0:ℂ) r
  have hUD : U ⊆ D := (EMetric.ball_subset_ball (hr.le.trans (min_le_right _ _))).trans hsD
  let p : ℕ → L2 Ω μ := fun n => P n fun _ => 1
  have hp : Summable fun n => ‖p n‖*(r:ℝ)^n := by
    apply (P.summable_norm_mul_pow (hr.trans_le ((min_le_left _ _).trans hP.r_le))).of_nonneg_of_le
      (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg r.coe_nonneg _))
    intro n
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg r.coe_nonneg _)
    change ‖P n (fun _ => (1:ℂ))‖ ≤ ‖P n‖
    simpa only [Finset.prod_const_one,norm_one,mul_one] using (P n).le_opNorm (fun _ => (1:ℂ))
  have hsum (x : ℂ) (hx : x ∈ U) : HasSum (fun n => x^n • p n) (F x) := by
    have hh := hP.hasSum ((EMetric.ball_subset_ball (hr.le.trans (min_le_left _ _))) hx)
    simp only [zero_add] at hh
    convert hh using 1
    funext n
    have hv := (P n).map_smul_univ (fun _ => x) (fun _ => 1)
    simpa [p] using hv.symm
  have htest : ∀ᵐ ω ∂μ, ∀ j, denseSeq ℂ j ∈ U →
      sampleSum p ω (denseSeq ℂ j) = ∑' n, a ω n*(denseSeq ℂ j)^n := by
    rw [ae_all_iff]
    intro j
    by_cases hj : denseSeq ℂ j ∈ U
    · let x := denseSeq ℂ j
      have hb : ‖x‖ ≤ (r:ℝ) := (by simpa [U, x, EMetric.mem_ball, edist_dist] using hj :
        ‖x‖ < (r:ℝ)).le
      have hh := sampleSum_realizes_L2 p r hp x hb
      rw [(hsum x hj).tsum_eq] at hh
      exact (hh.symm.trans (hF _ (hUD hj))).mono (fun _ he _ => he)
    · exact Filter.Eventually.of_forall fun _ hj' => False.elim (hj hj')
  have hlall : ∀ᵐ ω ∂μ, ∀ n, l n ω = a ω n := ae_all_iff.mpr hl
  have hmatch : ∀ᵐ ω ∂μ, ∀ n, p n ω = l n ω := by
    filter_upwards [htest,hlall,ha,normal_disk_ae p r r.coe_nonneg hp] with ω ht hll hae hn
    let P₁ := FormalMultilinearSeries.ofScalars ℂ (fun n => p n ω)
    let P₂ := FormalMultilinearSeries.ofScalars ℂ (a ω)
    have hnorm₁ : (r:ℝ≥0∞) ≤ P₁.radius := P₁.le_radius_of_summable
      (by simpa [P₁,FormalMultilinearSeries.ofScalars_norm] using hn)
    have hnorm₂ : (r:ℝ≥0∞) ≤ P₂.radius := P₂.le_radius_of_summable
      (by simpa [P₂,FormalMultilinearSeries.ofScalars_norm] using hae r)
    have hb₁ := P₁.hasFPowerSeriesOnBall (hr0.trans_le hnorm₁)
    have hb₂ := P₂.hasFPowerSeriesOnBall (hr0.trans_le hnorm₂)
    have hp₁ : P₁.sum = sampleSum p ω := FormalMultilinearSeries.ofScalarsSum_eq_tsum _
    have hp₂ : P₂.sum = fun x => ∑' n, a ω n*x^n :=
      FormalMultilinearSeries.ofScalarsSum_eq_tsum _
    have he := eqOn_of_denseSeq (U:=U) EMetric.isOpen_ball
      ((hb₁.analyticOnNhd.mono (EMetric.ball_subset_ball hnorm₁)).continuousOn)
      ((hb₂.analyticOnNhd.mono (EMetric.ball_subset_ball hnorm₂)).continuousOn)
      (by simpa only [hp₁,hp₂] using ht)
    have huv : ∀ᶠ x in 𝓝 (0:ℂ), x ∈ U := EMetric.ball_mem_nhds _ hr0
    have hEq := hb₁.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually
      hb₂.hasFPowerSeriesAt (huv.mono fun x hx => he hx)
    intro n
    have hh := congrArg (fun P : FormalMultilinearSeries ℂ ℂ ℂ => P n (fun _ => 1)) hEq
    simpa [P₁,P₂,hll n,FormalMultilinearSeries.ofScalars] using hh
  have hpl : p = l := funext fun n => Lp.ext (hmatch.mono fun _ hh => hh n)
  refine ⟨r,by exact_mod_cast hr0, hpl ▸ hp,?_⟩
  intro x hx
  rw [← hpl]
  exact hsum x (by simpa [U,Metric.mem_ball, EMetric.mem_ball, edist_dist] using hx)
#print axioms source_taylor_coefficients
