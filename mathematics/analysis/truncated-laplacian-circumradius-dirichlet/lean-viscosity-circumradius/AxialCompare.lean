import WallPenalty
import Mathlib.Topology.MetricSpace.Thickening
namespace TruncatedCircumradius
open Set Filter
open scoped Topology
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem axial_strict_comparison {Ω : Set V} (ho : IsOpen Ω) {μ : ℝ} (hμ : 0 ≤ μ)
    {u : V → ℝ} (hu : LowerSemicontinuousOn u Ω) (hpos : ∀ z ∈ Ω, 0 < u z)
    (hv : LargestHessianSupersolution Ω μ u) {x e : V} (he : ‖e‖ = 1)
    {a b : ℝ} (hab : a < b) (hsegment : ∀ t ∈ Icc a b, x+t • e ∈ Ω)
    {w : ℝ → ℝ} (hwC : ContDiff ℝ 2 w) (hw : Differentiable ℝ w)
    (hw' : Differentiable ℝ (deriv w)) (hwp : ∀ t ∈ Icc a b, 0 < w t)
    (ha : w a < u (x+a • e)) (hb : w b < u (x+b • e))
    (hstrict : ∀ t ∈ Ioo a b, 0 < deriv (deriv w) t + μ * w t) :
    ∀ t ∈ Icc a b, w t ≤ u (x+t • e) := by
  let line : ℝ → V := fun t => x+t • e
  have hl : Continuous line := continuous_const.add (continuous_id.smul continuous_const)
  have hcomp : IsCompact (line '' Icc a b) := isCompact_Icc.image hl
  obtain ⟨δ,hδ,hsub⟩ := hcomp.exists_cthickening_subset_open ho (image_subset_iff.mpr hsegment)
  have hs_a := hsegment a ⟨le_rfl,hab.le⟩
  have hs_b := hsegment b ⟨hab.le,le_rfl⟩
  have hn_a : ∀ᶠ z in 𝓝 (line a), w a < u z := by
    have h' := hu _ hs_a _ ha
    rwa [nhdsWithin_eq_nhds.2 (ho.mem_nhds hs_a)] at h'
  have hn_b : ∀ᶠ z in 𝓝 (line b), w b < u z := by
    have h' := hu _ hs_b _ hb
    rwa [nhdsWithin_eq_nhds.2 (ho.mem_nhds hs_b)] at h'
  obtain ⟨ra,hra,hballa⟩ := Metric.mem_nhds_iff.mp hn_a
  obtain ⟨rb,hrb,hballb⟩ := Metric.mem_nhds_iff.mp hn_b
  let ε := min δ (min ra rb) / 2
  have hε : 0 < ε := half_pos (lt_min hδ (lt_min hra hrb))
  have hdε : ε ≤ δ := (half_le_self (lt_min hδ (lt_min hra hrb)).le).trans (min_le_left _ _)
  have hrε : ε < min ra rb :=
    (half_lt_self (lt_min hδ (lt_min hra hrb))).trans_le (min_le_right _ _)
  let K : Set (ℝ × transverseSpace e) := Icc a b ×ˢ Metric.closedBall 0 ε
  let C : ℝ × transverseSpace e → V := fun p => x + chart e p
  have hC : Continuous C := continuous_const.add
    ((continuous_fst.smul continuous_const).add
      (continuous_subtype_val.comp continuous_snd))
  have hmap : MapsTo C K Ω := by
    intro p hp
    apply hsub (Metric.closedBall_subset_cthickening (mem_image_of_mem line hp.1) δ ?_)
    have hh := Metric.mem_closedBall.mp hp.2
    rw [dist_zero_right] at hh
    rw [Metric.mem_closedBall]
    change dist (x+(p.1 • e+(p.2:V))) (line p.1) ≤ δ
    rw [← add_assoc]
    change dist (line p.1+(p.2:V)) (line p.1) ≤ δ
    rw [dist_eq_norm,add_sub_cancel_left]
    exact hh.trans hdε
  have hlu : LowerSemicontinuousOn (u ∘ C) K := by
    intro p hp z hz
    exact (hC.continuousWithinAt.tendsto_nhdsWithin hmap).eventually (hu _ (hmap hp) z hz)
  have hPu : ∀ p ∈ K, 0 < (u ∘ C) p := fun p hp => hpos _ (hmap hp)
  obtain ⟨P,hP,hwall⟩ := exists_wall_penalty hab.le hε hwC.continuous hlu hPu
  have hca : ∀ y ∈ Metric.closedBall (0 : transverseSpace e) ε, w a ≤ u (C (a,y)) := by
    intro y hy
    have H : C (a,y) ∈ Metric.ball (line a) ra := by
      rw [Metric.mem_ball]
      have hh := Metric.mem_closedBall.mp hy
      rw [dist_zero_right] at hh
      change dist (x+(a • e+(y:V))) (line a) < ra
      rw [← add_assoc]
      change dist (line a+(y:V)) (line a) < ra
      rw [dist_eq_norm,add_sub_cancel_left]
      exact hh.trans_lt (hrε.trans_le (min_le_left _ _))
    exact le_of_lt (hballa H)
  have hcb : ∀ y ∈ Metric.closedBall (0 : transverseSpace e) ε, w b ≤ u (C (b,y)) := by
    intro y hy
    have H : C (b,y) ∈ Metric.ball (line b) rb := by
      rw [Metric.mem_ball]
      have hh := Metric.mem_closedBall.mp hy
      rw [dist_zero_right] at hh
      change dist (x+(b • e+(y:V))) (line b) < rb
      rw [← add_assoc]
      change dist (line b+(y:V)) (line b) < rb
      rw [dist_eq_norm,add_sub_cancel_left]
      exact hh.trans_lt (hrε.trans_le (min_le_right _ _))
    exact le_of_lt (hballb H)
  have htest := viscosity_to_chart hv he
    (fun t ht y hy => hmap (show (t,y) ∈ K from ⟨Ioo_subset_Icc_self ht,Metric.ball_subset_closedBall hy⟩))
  intro t ht
  have H := cylinder_positive_barrier hab hε hμ hP hlu hPu hwC hw hw' hwp hca hcb hwall hstrict htest t ht
  simpa [C,chart] using H
theorem axial_comparison {Ω : Set V} (ho : IsOpen Ω) {μ : ℝ} (hμ : 0 ≤ μ)
    {u : V → ℝ} (hu : LowerSemicontinuousOn u Ω) (hpos : ∀ z ∈ Ω, 0 < u z)
    (hv : LargestHessianSupersolution Ω μ u) {x e : V} (he : ‖e‖ = 1)
    {a b : ℝ} (hab : a < b) (hsegment : ∀ t ∈ Icc a b, x+t • e ∈ Ω)
    {w : ℝ → ℝ} (hwC : ContDiff ℝ 2 w) (hw : Differentiable ℝ w)
    (hw' : Differentiable ℝ (deriv w)) (hwp : ∀ t ∈ Icc a b, 0 < w t)
    (ha : w a ≤ u (x+a • e)) (hb : w b ≤ u (x+b • e))
    (hstrict : ∀ t ∈ Ioo a b, 0 < deriv (deriv w) t + μ * w t) :
    ∀ t ∈ Icc a b, w t ≤ u (x+t • e) := by
  intro t ht
  by_contra! ht'
  let c := (1 + u (x+t • e)/w t)/2
  have hc0 : 0 < c := by
    dsimp [c]
    linarith [div_pos (hpos _ (hsegment t ht)) (hwp t ht)]
  have hc1 : c < 1 := by
    dsimp [c]
    linarith [(div_lt_one (hwp t ht)).2 ht']
  let W : ℝ → ℝ := fun t => c * w t
  have hW : ContDiff ℝ 2 W := contDiff_const.mul hwC
  have hWd : deriv W = fun t => c * deriv w t := by
    funext z
    exact ((hw z).hasDerivAt.const_mul c).deriv
  have hWdd : ∀ z, deriv (deriv W) z = c * deriv (deriv w) z := by
    intro z
    rw [hWd]
    exact ((hw' z).hasDerivAt.const_mul c).deriv
  have hW1 : Differentiable ℝ W := hW.differentiable (by decide)
  have hW2 : Differentiable ℝ (deriv W) := by
    rw [hWd]
    exact fun z => ((hw' z).hasDerivAt.const_mul c).differentiableAt
  have Hp (z) (hz : z ∈ Icc a b) : 0 < W z := mul_pos hc0 (hwp z hz)
  have Ha : W a < u (x+a • e) := by
    exact (mul_lt_of_lt_one_left (hwp a ⟨le_rfl,hab.le⟩) hc1).trans_le ha
  have Hb : W b < u (x+b • e) := by
    exact (mul_lt_of_lt_one_left (hwp b ⟨hab.le,le_rfl⟩) hc1).trans_le hb
  have Hs (z) (hz : z ∈ Ioo a b) : 0 < deriv (deriv W) z + μ * W z := by
    rw [hWdd]
    change 0 < c * deriv (deriv w) z + μ * (c*w z)
    have H := mul_pos hc0 (hstrict z hz)
    nlinarith only [H]
  have H := axial_strict_comparison ho hμ hu hpos hv he hab hsegment hW hW1 hW2 Hp Ha Hb Hs t ht
  have H' : u (x+t • e) / w t < c := by
    dsimp [c]
    linarith [(div_lt_one (hwp t ht)).2 ht']
  exact (not_le_of_gt ((div_lt_iff₀ (hwp t ht)).1 H')) H

end
end TruncatedCircumradius
