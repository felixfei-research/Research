import GinibreBulkHermiteBasis
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Distribution.FourierSchwartz
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.CompactlySupported

open MeasureTheory Set Metric Filter Function
open scoped ENNReal SchwartzMap Topology ContDiff CompactlySupported

namespace GinibreWall

noncomputable def bulkSchwartzLp : 𝓢(ℝ, ℂ) →L[ℂ] BulkL2 :=
  SchwartzMap.toLpCLM ℂ ℂ 2 volume

lemma bulk_smooth_compact_eLp_approx (f : ℝ → ℂ) (hc : Continuous f)
    (hs : HasCompactSupport f) (ε : ℝ≥0∞) (hε : ε ≠ 0) :
    ∃ g : 𝓢(ℝ, ℂ), HasCompactSupport (⇑g) ∧ eLpNorm (f - (⇑g)) 2 volume ≤ ε := by
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let r := max 1 R
  let φ : ContDiffBump (0 : ℝ) := ⟨r, r+1, lt_of_lt_of_le zero_lt_one (le_max_left _ _), by linarith⟩
  let S := closedBall (0 : ℝ) (r+1)
  have hS : MeasurableSet S := isClosed_closedBall.measurableSet
  let B := (volume (S : Set ℝ)) ^ ((2 : ℝ≥0∞).toReal)⁻¹
  have hfinite : volume S ≠ ⊤ := (isCompact_closedBall (x := (0:ℝ)) (r := r+1)).measure_lt_top.ne
  have hB : B ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hfinite
  let δ := (min 1 ε).toReal / (B.toReal + 1)
  have hδ : 0 < δ := by
    apply div_pos _ (by positivity)
    exact ENNReal.toReal_pos (ne_of_gt (lt_min (zero_lt_one : (0 : ℝ≥0∞) < 1) (pos_iff_ne_zero.mpr hε)))
      (ne_of_lt (lt_of_le_of_lt (min_le_left _ _) ENNReal.one_lt_top))
  have hfU : UniformContinuous f := hc.uniformContinuous_of_tendsto_cocompact hs.is_zero_at_infty
  obtain ⟨g, hg, hclose⟩ := hfU.exists_contDiff_dist_le hδ
  let q : ℝ → ℂ := fun x => φ x • g x
  have hq : ContDiff ℝ ∞ q := φ.contDiff.smul hg
  have hqs : HasCompactSupport q := φ.hasCompactSupport.smul_right
  let qS := hqs.toSchwartzMap hq
  refine ⟨qS, hqs, ?_⟩
  have hφf (x : ℝ) : φ x • f x = f x := by
    by_cases hx : x ∈ tsupport f
    · have hxR : x ∈ closedBall (0:ℝ) r := closedBall_subset_closedBall (le_max_right _ _) (hR hx)
      simpa [φ.one_of_mem_closedBall hxR]
    · have hh := image_eq_zero_of_notMem_tsupport hx
      simp [hh]
  have hbd (x : ℝ) : ‖(f - ⇑qS) x‖ ≤ δ := by
    change ‖f x - φ x • g x‖ ≤ δ
    rw [← hφf x, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg φ.nonneg]
    exact (mul_le_mul_of_nonneg_right φ.le_one (norm_nonneg _)).trans (by simpa [dist_eq_norm] using (lt_of_le_of_lt (le_of_eq (dist_comm (f x) (g x))) (hclose x)).le)
  have hsp : support (f - ⇑qS) ⊆ S := by
    intro x hx
    by_contra hxs
    have hxφ : φ x = 0 := φ.zero_of_le_dist (le_of_lt (lt_of_not_ge (by
      simpa [S, mem_closedBall] using hxs : ¬ dist x (0 : ℝ) ≤ r+1)))
    have hxf : f x = 0 := image_eq_zero_of_notMem_tsupport (fun hx' =>
      hxs (closedBall_subset_closedBall (by dsimp [r]; linarith [le_max_right 1 R]) (hR hx')))
    exact hx (by simp [qS, q, hxf, hxφ])
  rw [← eLpNorm_restrict_eq_of_support_subset hsp]
  have hb := eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞)) (μ := volume.restrict S)
    (Eventually.of_forall hbd)
  rw [Measure.restrict_apply_univ] at hb
  apply hb.trans
  change B * ENNReal.ofReal δ ≤ ε
  have hne : B * ENNReal.ofReal δ ≠ ⊤ := ENNReal.mul_ne_top hB ENNReal.ofReal_ne_top
  have hmin : min 1 ε ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (min_le_left _ _) ENNReal.one_lt_top)
  apply le_trans _ (min_le_right 1 ε)
  apply (ENNReal.toReal_le_toReal hne hmin).1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le]
  dsimp [δ]
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith [show 0 ≤ (min 1 ε).toReal from ENNReal.toReal_nonneg]


theorem bulkSchwartzLp_denseRange : DenseRange bulkSchwartzLp := by
  intro f
  rw [EMetric.mem_closure_iff]
  intro ε hε
  let d : ℝ≥0∞ := min 1 (ε/3)
  have hd : 0 < d := lt_min (by norm_num) (ENNReal.div_pos hε.ne' (by norm_num))
  obtain ⟨g, hgc, hfg, hcont, hmg⟩ :=
    (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hd.ne'
  obtain ⟨p, _, hgp⟩ := bulk_smooth_compact_eLp_approx g hcont hgc d hd.ne'
  refine ⟨bulkSchwartzLp p, ⟨p, rfl⟩, ?_⟩
  have h1 : edist f (hmg.toLp g) ≤ d := by
    have h1 := Lp.edist_toLp_toLp f g (Lp.memLp f) hmg
    simpa only [Lp.toLp_coeFn] using (h1.le.trans hfg)
  have h2 : edist (hmg.toLp g) (bulkSchwartzLp p) ≤ d := by
    exact (Lp.edist_toLp_toLp g p hmg (p.memLp 2 volume)).le.trans hgp
  calc
    edist f (bulkSchwartzLp p) ≤ edist f (hmg.toLp g) + edist (hmg.toLp g) (bulkSchwartzLp p) :=
      edist_triangle _ _ _
    _ ≤ d+d := add_le_add h1 h2
    _ < ε := by
      rcases eq_or_ne ε ⊤ with h | h
      · rw [h]
        exact ENNReal.add_lt_top.2 ⟨(min_le_left _ _).trans_lt ENNReal.one_lt_top,
          (min_le_left _ _).trans_lt ENNReal.one_lt_top⟩
      · have hfin : d + d ≠ ⊤ := ENNReal.add_ne_top.2
          ⟨ne_of_lt ((min_le_left _ _).trans_lt ENNReal.one_lt_top),
            ne_of_lt ((min_le_left _ _).trans_lt ENNReal.one_lt_top)⟩
        apply (ENNReal.toReal_lt_toReal hfin h).mp
        rw [ENNReal.toReal_add (ne_of_lt ((min_le_left _ _).trans_lt ENNReal.one_lt_top))
          (ne_of_lt ((min_le_left _ _).trans_lt ENNReal.one_lt_top))]
        have hdε := ENNReal.toReal_mono (ENNReal.div_ne_top h (by norm_num)) (min_le_right 1 (ε/3))
        rw [ENNReal.toReal_div] at hdε
        have hp := ENNReal.toReal_pos hε.ne' h
        norm_num at hdε
        linarith

#print axioms bulkSchwartzLp_denseRange
end GinibreWall
