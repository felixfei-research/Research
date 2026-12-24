import CriticalRange.LiteralCriticalRangeTheorem
import CriticalRange.LiteralCriticalBoxMassMeasurable
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Tactic.Abel

/-! # Exact diameter-range endpoint: joining the named classical upper input

External mathematics: Hakiki--Lee--Xiao, "Polarity of points for Gaussian
random fields in critical dimension", arXiv:2604.08129v1, Theorem 1.5,
gauge (8) at gamma = 0, and deterministic cover estimate (73).
Their covering estimate is the explicit hypothesis, not a Lean axiom and
not a supplied bound on Hausdorff measure or a supplied occupation identity.
The proof below converts their closed-ball costs using the actual diameter,
derives measurability from the actual field, and joins the authored new
range lower proof with the external upper covers and a genuine L2 bound.
-/

open Filter Set MeasureTheory
open scoped ENNReal Topology

namespace CriticalRange

noncomputable section

/-- In a nontrivial real normed space, the two antipodal points realize
the actual extended diameter. In particular the factor two in (73)
does not change the chosen diameter gauge normalization. -/
private theorem actual_hly_closed_ball_ediam {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (z : E) (r : ℝ) (hr : 0 ≤ r) :
    EMetric.diam (Metric.closedBall z r) = ENNReal.ofReal (2*r) := by
  apply le_antisymm
  · calc
      _ = EMetric.diam (EMetric.closedBall z (ENNReal.ofReal r)) :=
        congrArg EMetric.diam (Metric.emetric_closedBall hr).symm
      _ ≤ 2 * ENNReal.ofReal r := EMetric.diam_closedBall
      _ = ENNReal.ofReal r + ENNReal.ofReal r := two_mul _
      _ = ENNReal.ofReal (r+r) := (ENNReal.ofReal_add hr hr).symm
      _ = _ := congrArg ENNReal.ofReal (two_mul r).symm
  · obtain ⟨a, ha⟩ := exists_norm_eq E hr
    have eplus : z+a-z = a := by abel
    have eminus : z-a-z = -a := by abel
    have eanti : z+a-(z-a) = a+a := by abel
    have hplus : z+a ∈ Metric.closedBall z r := by
      simpa only [Metric.mem_closedBall,dist_eq_norm,eplus,ha] using (le_rfl : r≤r)
    have hminus : z-a ∈ Metric.closedBall z r := by
      simpa only [Metric.mem_closedBall,dist_eq_norm,eminus,norm_neg,ha] using (le_rfl : r≤r)
    have hdist : dist (z+a) (z-a) = 2*r := by
      rw [dist_eq_norm,eanti,← two_smul ℝ a,norm_smul,
        Real.norm_of_nonneg (zero_le_two : (0:ℝ)≤2),ha]
    have h := EMetric.edist_le_diam_of_mem hplus hminus
    rw [edist_dist,hdist] at h
    exact h

/-- Closed ball data of (73), indexed by naturals and if necessary padded
with zero-radius balls of cost zero. The cap controls diameter, not radius.
We require one eventual deterministic *budget*, not a random finite mass. -/
def HLYGammaZeroClosedBallCoverBudget {d : ℕ}
    (K : Set (CriticalSpatial d)) (B : ℝ≥0∞) : Prop :=
  ∃ (cap : ℕ → ℝ≥0∞) (z : ℕ → ℕ → CriticalSpatial d) (r : ℕ → ℕ → ℝ),
    Tendsto cap atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      (K ⊆ ⋃ j, Metric.closedBall (z n j) (r n j)) ∧
      (∀ j, 0 ≤ r n j) ∧ (∀ j, ENNReal.ofReal (2*r n j) ≤ cap n) ∧
      (∑' j, criticalDiameterGauge d (ENNReal.ofReal (2*r n j))) ≤ B

/-- Actual diameter measure, bounded by the supplied vanishing-cover costs. -/
theorem literal_diameter_measure_le_hly_closed_ball_cover_budget {d : ℕ}
    (hd : 0<d) (K : Set (CriticalSpatial d)) (B : ℝ≥0∞)
    (h : HLYGammaZeroClosedBallCoverBudget K B) :
    criticalDiameterMeasure d K ≤ B := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  letI : Nontrivial (CriticalSpatial d) := by
    change Nontrivial (WithLp 2 (Fin d → ℝ))
    infer_instance
  obtain ⟨cap,z,r,hcap,hU⟩ := h
  rw [criticalDiameterMeasure, Measure.mkMetric_apply]
  refine iSup₂_le fun δ hδ => ?_
  have hs : ∀ᶠ n in atTop, cap n < δ := hcap.eventually (Iio_mem_nhds hδ)
  obtain ⟨n,hn,hcover,hnonneg,hcapn,hbudget⟩ := (hs.and hU).exists
  let U : ℕ → Set (CriticalSpatial d) := fun j => Metric.closedBall (z n j) (r n j)
  have hdiam (j : ℕ) : EMetric.diam (U j) = ENNReal.ofReal (2*r n j) :=
    actual_hly_closed_ball_ediam (z n j) (r n j) (hnonneg j)
  have hcut : ∀ j, EMetric.diam (U j) ≤ δ :=
    fun j => (hdiam j).le.trans ((hcapn j).trans hn.le)
  refine iInf₂_le_of_le U hcover (iInf_le_of_le hcut ?_)
  apply le_trans _ hbudget
  exact ENNReal.tsum_le_tsum fun j => iSup_le fun _ => le_of_eq (congrArg (criticalDiameterGauge d) (hdiam j))

/-- The explicit external HLY gamma-zero cover input for an enclosing
parameter box. The event may depend on that fixed box. -/
def HLYGammaZeroExternalCoverBound {Ω : Type*} [MeasurableSpace Ω]
    {d N : ℕ} (P : Measure Ω) (x : Ω × ParameterEuclidean N → CriticalSpatial d)
    (I : Set (ParameterEuclidean N)) : Prop :=
  ∃ B : ℝ≥0∞, B ≠ ∞ ∧
    ∀ᵐ ω ∂P, HLYGammaZeroClosedBallCoverBudget ((fun t => x (ω,t)) '' I) B

/-- Eq. (73)'s deterministic budget, rather than mere almost-sure
finiteness, yields L2 for the actual measurable real compact-range mass. -/
theorem critical_hly_cover_bound_box_mass_memLp_two
    {Ω : Type*} [MeasurableSpace Ω] {d N : ℕ}
    (hd : 0<d) (P : Measure Ω) [IsFiniteMeasure P]
    (x : Ω × ParameterEuclidean N → CriticalSpatial d) (hx : Measurable x)
    (hcts : ∀ᵐ ω ∂P, Continuous (fun t => x (ω,t)))
    (J I : Set (ParameterEuclidean N)) (hJ : IsCompact J) (hJI : J ⊆ I)
    (hUpper : HLYGammaZeroExternalCoverBound P x I) :
    MemLp (fun ω => (criticalDiameterMeasure d ((fun t => x (ω,t)) '' J)).toReal) 2 P := by
  obtain ⟨B,hB,hU⟩ := hUpper
  have hMeas := aemeasurable_literal_compact_range_mass hd P x hx J hJ hcts
  refine MemLp.of_bound hMeas.ennreal_toReal.aestronglyMeasurable B.toReal ?_
  filter_upwards [hU] with ω hω
  have hm : criticalDiameterMeasure d ((fun t => x (ω,t)) '' J) ≤ B :=
    (measure_mono (image_mono hJI)).trans
      (literal_diameter_measure_le_hly_closed_ball_cover_budget hd _ B hω)
  have hf := ne_top_of_le_ne_top hB hm
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact (ENNReal.toReal_le_toReal hf hB).2 hm

/-- Actual deterministic strictly positive lower and finite upper bounds
for the same literal diameter mass on a fixed compact positive-volume
parameter box (one can take I = J), together with its real L2 bound.
Pitt SLND, centered weak (1,1), and HLY gamma-zero (73) are separate
named inputs. No conditional occupation proportionality is asserted. -/
theorem literal_isotropic_critical_fbm_range_bounds_of_hly_covers
    {Ω : Type} [MeasurableSpace Ω] {d N : ℕ} (hd : 0<d) (hN : 0<N)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω × ParameterEuclidean N → CriticalSpatial d) (hx : Measurable x)
    (hcts : ∀ᵐ ω ∂P, Continuous (fun t => x (ω,t)))
    (J I : Set (ParameterEuclidean N)) (hJ : IsCompact J)
    (hJpos : 0<(volume : Measure (ParameterEuclidean N)) J) (hJI : J ⊆ I)
    (H c : ℝ) (law : IsLiteralIsotropicFBMFiniteLaw P x H)
    (hH : 0<H) (hH₁ : H<1) (hc : 0<c) (hcrit : H*(d:ℝ)=(N:ℝ))
    (hpitt : PittFiniteScalarSLND (ParameterEuclidean N) H c)
    (W : ℝ≥0∞) (hW : 1≤W) (hWTop : W≠∞)
    (hWeak : ClassicalCenteredHardyLittlewoodWeakOneOne d W)
    (hUpper : HLYGammaZeroExternalCoverBound P x I) :
    ∃ b : ℝ, 0<b ∧ ∃ B : ℝ≥0∞, B≠∞ ∧
      (∀ᵐ ω ∂P,
        ENNReal.ofReal b ≤ criticalDiameterMeasure d ((fun t => x (ω,t)) '' J) ∧
        criticalDiameterMeasure d ((fun t => x (ω,t)) '' J) ≤ B) ∧
      MemLp (fun ω => (criticalDiameterMeasure d ((fun t => x (ω,t)) '' J)).toReal) 2 P := by
  obtain ⟨b,hb,hLower⟩ :=
    literal_isotropic_critical_fbm_range_hausdorff_lower hd hN P x hx hcts
      J hJ hJpos H c law hH hH₁ hc hcrit hpitt W hW hWTop hWeak
  have hL2 := critical_hly_cover_bound_box_mass_memLp_two hd P x hx hcts J I hJ hJI hUpper
  obtain ⟨B,hB,hU⟩ := hUpper
  refine ⟨b,hb,B,hB,?_,hL2⟩
  filter_upwards [hLower,hU] with ω hωL hωU
  have himage : (fun t => x (ω,t)) '' J ⊆ (fun t => x (ω,t)) '' I :=
    image_mono hJI
  exact ⟨hωL, (measure_mono himage).trans
    (literal_diameter_measure_le_hly_closed_ball_cover_budget hd _ _ hωU)⟩

end
end CriticalRange
