import EHZPlanarSantaloAntiperiodicPhase
import EHZPlanarSantaloFirstHarmonicEllipse
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic

open scoped NNReal

noncomputable section
open Set MeasureTheory

namespace EHZQuarterTurn

private theorem angular_cos_sin_lipschitz :
    LipschitzWith 1 Real.cos ∧ LipschitzWith 1 Real.sin := by
  constructor
  · refine lipschitzWith_of_nnnorm_deriv_le (fun t => (Real.hasDerivAt_cos t).differentiableAt) ?_
    intro t
    apply NNReal.coe_le_coe.mp
    change ‖deriv Real.cos t‖ ≤ 1
    rw [(Real.hasDerivAt_cos t).deriv, Real.norm_eq_abs, abs_neg]
    exact Real.abs_sin_le_one t
  · refine lipschitzWith_of_nnnorm_deriv_le (fun t => (Real.hasDerivAt_sin t).differentiableAt) ?_
    intro t
    apply NNReal.coe_le_coe.mp
    change ‖deriv Real.sin t‖ ≤ 1
    rw [(Real.hasDerivAt_sin t).deriv, Real.norm_eq_abs]
    exact Real.abs_cos_le_one t

/-- The phase lemma really applies to the original support of every ordinary
centrally symmetric planar convex body. In particular the derivative
witness here is the ordinary Mathlib derivative everywhere, not a smooth
support replacement or an independently chosen a.e. function. -/
theorem actual_planar_support_nonsmooth_data
    (K : Set (ℝ × ℝ)) (hK : IsCompact K)
    (hSym : ∀ z ∈ K, -z ∈ K) (h0 : (0 : ℝ × ℝ) ∈ interior K) :
    let h := actualPlanarAngularSupport K
    ∃ L : ℝ≥0, ∃ m M : ℝ, 0 < m ∧
      (∀ t, m ≤ h t) ∧ (∀ t, h t ≤ M) ∧ LipschitzWith L h ∧
      Function.Periodic h Real.pi ∧ Measurable (deriv h) ∧
      (∀ t, |deriv h t| ≤ (L : ℝ)) ∧
      (∀ᵐ t ∂(volume : Measure ℝ), HasDerivAt h (deriv h t) t) := by
  let h := actualPlanarAngularSupport K
  have hne : K.Nonempty := ⟨0, interior_subset h0⟩
  have hmax (t : ℝ) : IsGreatest (angularDot t '' K) (h t) :=
    angularSupport_isGreatest K hK hne t
  have h0' : (0 : ℝ × ℝ) ∈ interior K := h0
  obtain ⟨δ, hδ, hδK⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0')
  let m : ℝ := δ / 2
  have hm : 0 < m := half_pos hδ
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ × ℝ)
  let N : ℝ := max R 0
  have hN : 0 ≤ N := le_max_right _ _
  have habs (p : ℝ × ℝ) (hp : p ∈ K) : |p.1| ≤ N ∧ |p.2| ≤ N := by
    have h₁ : ‖p‖ ≤ R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hR hp
    have hn : ‖p‖ ≤ N := h₁.trans (le_max_left _ _)
    exact ⟨by simpa only [Real.norm_eq_abs] using (norm_fst_le p).trans hn,
      by simpa only [Real.norm_eq_abs] using (norm_snd_le p).trans hn⟩
  have hlow (t : ℝ) : m ≤ h t := by
    let p : ℝ × ℝ := (m * Real.cos t, m * Real.sin t)
    have hpc : |m * Real.cos t| ≤ m := by
      rw [abs_mul, abs_of_pos hm]
      exact mul_le_of_le_one_right hm.le (Real.abs_cos_le_one t)
    have hps : |m * Real.sin t| ≤ m := by
      rw [abs_mul, abs_of_pos hm]
      exact mul_le_of_le_one_right hm.le (Real.abs_sin_le_one t)
    have hpn : ‖p‖ ≤ m := by
      rw [Prod.norm_def]
      exact max_le (by simpa only [p, Real.norm_eq_abs] using hpc)
        (by simpa only [p, Real.norm_eq_abs] using hps)
    have hpK : p ∈ K := hδK (by
      rw [Metric.mem_ball, dist_zero_right]
      exact hpn.trans_lt (half_lt_self hδ))
    have hpDot : angularDot t p = m := by
      calc
        _ = m * (Real.sin t ^ 2 + Real.cos t ^ 2) := by dsimp [angularDot, p]; ring
        _ = m := by rw [Real.sin_sq_add_cos_sq, mul_one]
    simpa only [hpDot] using (hmax t).2 ⟨p, hpK, rfl⟩
  have hupp (t : ℝ) : h t ≤ 2 * N := by
    obtain ⟨p, hp, hpt⟩ := (hmax t).1
    rw [← hpt]
    calc
      angularDot t p ≤ |p.1| * |Real.cos t| + |p.2| * |Real.sin t| := by
        dsimp only [angularDot]
        exact add_le_add ((le_abs_self _).trans_eq (abs_mul _ _))
          ((le_abs_self _).trans_eq (abs_mul _ _))
      _ ≤ N * 1 + N * 1 := add_le_add
        (mul_le_mul (habs p hp).1 (Real.abs_cos_le_one t) (abs_nonneg _) hN)
        (mul_le_mul (habs p hp).2 (Real.abs_sin_le_one t) (abs_nonneg _) hN)
      _ = _ := by ring
  have hhalf (t s : ℝ) : h t - h s ≤ 2 * N * |t - s| := by
    obtain ⟨p, hp, hpt⟩ := (hmax t).1
    have hps : angularDot s p ≤ h s := (hmax s).2 ⟨p, hp, rfl⟩
    have hc : |Real.cos t - Real.cos s| ≤ |t - s| := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
        angular_cos_sin_lipschitz.1.dist_le_mul t s
    have hs : |Real.sin t - Real.sin s| ≤ |t - s| := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
        angular_cos_sin_lipschitz.2.dist_le_mul t s
    calc
      h t - h s ≤ angularDot t p - angularDot s p := by rw [hpt]; exact sub_le_sub_left hps _
      _ = p.1 * (Real.cos t - Real.cos s) + p.2 * (Real.sin t - Real.sin s) := by
        unfold angularDot
        ring
      _ ≤ |p.1| * |Real.cos t - Real.cos s| + |p.2| * |Real.sin t - Real.sin s| :=
        add_le_add ((le_abs_self _).trans_eq (abs_mul _ _))
          ((le_abs_self _).trans_eq (abs_mul _ _))
      _ ≤ N * |t - s| + N * |t - s| :=
        add_le_add (mul_le_mul (habs p hp).1 hc (abs_nonneg _) hN)
          (mul_le_mul (habs p hp).2 hs (abs_nonneg _) hN)
      _ = _ := by ring
  let L : ℝ≥0 := ⟨2 * N, mul_nonneg (by norm_num) hN⟩
  have hLip : LipschitzWith L h := by
    refine LipschitzWith.of_dist_le_mul (fun t s => ?_)
    simp only [Real.dist_eq]
    change |h t - h s| ≤ 2 * N * |t - s|
    rw [abs_le]
    refine ⟨?_, hhalf t s⟩
    have hswap := hhalf s t
    rw [abs_sub_comm s t] at hswap
    linarith only [hswap]
  have hPer : Function.Periodic h Real.pi := by
    intro t
    have hshift (p : ℝ × ℝ) : angularDot (t + Real.pi) p = angularDot t (-p) := by
      change p.1 * Real.cos (t + Real.pi) + p.2 * Real.sin (t + Real.pi) =
        -p.1 * Real.cos t + -p.2 * Real.sin t
      rw [Real.cos_add_pi, Real.sin_add_pi]
      ring
    apply le_antisymm
    · obtain ⟨p, hp, hpt⟩ := (hmax (t + Real.pi)).1
      rw [← hpt, hshift]
      exact (hmax t).2 ⟨-p, hSym p hp, rfl⟩
    · obtain ⟨p, hp, hpt⟩ := (hmax t).1
      have h := (hmax (t + Real.pi)).2 ⟨-p, hSym p hp, rfl⟩
      rw [hshift, neg_neg, hpt] at h
      exact h
  have hdmeas : Measurable (deriv h) := measurable_deriv h
  have hdnorm (t : ℝ) : |deriv h t| ≤ (L : ℝ) := by
    simpa only [Real.norm_eq_abs] using (norm_deriv_le_of_lipschitz (x₀ := t) hLip)
  have hdae : ∀ᵐ t ∂(volume : Measure ℝ), HasDerivAt h (deriv h t) t := by
    filter_upwards [hLip.ae_differentiableAt_real] with t ht
    exact ht.hasDerivAt
  exact ⟨L, m, 2 * N, hm, hlow, hupp, hLip, hPer, hdmeas, hdnorm, hdae⟩

#print axioms actual_planar_support_nonsmooth_data

end EHZQuarterTurn
