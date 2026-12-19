import WassersteinQuarticJets

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff
noncomputable section
namespace HermiteGap

def quarticDelta (R : ℕ) : ℝ :=
  min (gaussianCDF (-(8*((R:ℝ)+1)))) (1-gaussianCDF (8*((R:ℝ)+1))) / 2

theorem quartic_delta_good (R : ℕ) : 0 < quarticDelta R ∧ quarticDelta R < 1/2 := by
  have B (x : ℝ) : gaussianCDF x ∈ Ioo (0:ℝ) 1 := by rw [← GaussianCDF_range]; exact ⟨x,rfl⟩
  have p := B (-(8*((R:ℝ)+1)))
  have q := B (8*((R:ℝ)+1))
  exact ⟨by unfold quarticDelta; exact div_pos (lt_min p.1 (sub_pos.mpr q.2)) (by norm_num),
    by unfold quarticDelta; linarith [p.2, min_le_left (gaussianCDF (-(8*((R:ℝ)+1)))) (1-gaussianCDF (8*((R:ℝ)+1)))]⟩

theorem actual_profile_support (R : ℕ) (h : ℝ → ℝ)
    (h0 : ∀ x, 8*((R:ℝ)+1) ≤ |x| → h x = 0) :
    ∀ s ∉ Ioo (quarticDelta R) (1-quarticDelta R), flowProfile h s = 0 := by
  have hδ := (quartic_delta_good R).1
  have C : quarticDelta R < gaussianCDF (-(8*((R:ℝ)+1))) := by
    unfold quarticDelta at *
    linarith [min_le_left (gaussianCDF (-(8*((R:ℝ)+1)))) (1-gaussianCDF (8*((R:ℝ)+1)))]
  have D : gaussianCDF (8*((R:ℝ)+1)) < 1-quarticDelta R := by
    unfold quarticDelta at *
    linarith [min_le_right (gaussianCDF (-(8*((R:ℝ)+1)))) (1-gaussianCDF (8*((R:ℝ)+1)))]
  intro s hs
  apply flow_profile_zero_outside _ _ h0
  intro H
  exact hs ⟨C.trans H.1,H.2.trans D⟩

theorem support_profiles_three (R : ℕ) :
    (∀ s ∉ Ioo (quarticDelta R) (1-quarticDelta R), quarticProfileL R s = 0) ∧
    (∀ s ∉ Ioo (quarticDelta R) (1-quarticDelta R), quarticProfileQ R s = 0) ∧
    (∀ s ∉ Ioo (quarticDelta R) (1-quarticDelta R), quarticProfileNegL R s = 0) := by
  refine ⟨actual_profile_support R _ ?_,actual_profile_support R _ ?_,actual_profile_support R _ ?_⟩ <;>
    intro x hx <;> simp [quarticLin, quarticQuad, quartic_cut_zero R hx]

theorem core_compact_bounds (f : ℝ→ℝ) (hf : Differentiable ℝ f)
    (hd : Continuous (deriv f)) {δ : ℝ} (hf0 : ∀ x ∉ Ioo δ (1-δ), f x=0) :
    (∃ M : ℝ, ∀ x, |f x| ≤ M) ∧ (∃ L : ℝ≥0, LipschitzWith L f) ∧
      (∀ x ∉ Icc δ (1-δ), f x=0 ∧ deriv f x=0) := by
  have hF : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (fun x hx => Set.Ioo_subset_Icc_self (by by_contra H; exact hx (hf0 x H)))
  obtain ⟨M,hM⟩ := hf.continuous.bounded_above_of_compact_support hF
  obtain ⟨C,hC⟩ := hd.bounded_above_of_compact_support hF.deriv
  let L : ℝ≥0 := ⟨max C 0,le_max_right _ _⟩
  refine ⟨⟨M,by simpa [Real.norm_eq_abs] using hM⟩,⟨L,?_⟩,?_⟩
  · exact lipschitzOnWith_univ.mp
      (convex_univ.lipschitzOnWith_of_nnnorm_hasDerivWithin_le
        (fun x _ => (hf x).hasDerivAt.hasDerivWithinAt)
        (fun x _ => NNReal.coe_le_coe.mp ((hC x).trans (le_max_left _ _))))
  · intro x hx
    refine ⟨hf0 _ (fun H => hx (Set.Ioo_subset_Icc_self H)),?_⟩
    by_contra hn
    apply hx
    exact (closure_minimal hF' isClosed_Icc) (support_deriv_subset hn)
where
  hF' : Function.support f ⊆ Icc δ (1-δ) :=
    fun x hx => Set.Ioo_subset_Icc_self (by by_contra H; exact hx (hf0 x H))

end HermiteGap
