import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.Compact

open Set Filter Function
open scoped Topology
noncomputable section
namespace XuSchwarz

theorem negative_to_right_of_neg_deriv {F : ℝ → ℝ} {a b d : ℝ}
    (h : HasDerivAt F d a) (h0 : F a = 0) (hd : d<0) (hab : a<b) :
    ∃ x ∈ Ioo a b, F x < 0 := by
  have hS := (hasDerivAt_iff_tendsto_slope_left_right.mp h).2.eventually_lt_const hd
  have hm : ∀ᶠ x in 𝓝[>] a, x ∈ Ioi a := self_mem_nhdsWithin
  have hR : ∀ᶠ x in 𝓝[>] a, x∈Ioo a b := by
    filter_upwards [hm,eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hab)] with x hx hy
    exact ⟨hx,hy⟩
  obtain ⟨x,hx,hN⟩ := (hR.and hS).exists
  refine ⟨x,hx,?_⟩
  rw [slope_def_field,h0,sub_zero] at hN
  exact ((div_neg_iff.mp hN).resolve_left (fun hp => (not_lt_of_ge (sub_nonneg.mpr hx.1.le)) hp.2)).1

theorem no_upcrossing {F : ℝ → ℝ} (hF : Continuous F)
    {a b : ℝ} (hab : a<b) (hA : F a ≤ 0) (hB : 0<F b)
    (hd : ∀ x ∈ Icc a b, F x = 0 → deriv F x < 0)
    (hs : Differentiable ℝ F) : False := by
  have hZ : ∃ x ∈ Icc a b, F x = 0 :=
    intermediate_value_Icc hab.le hF.continuousOn ⟨hA,hB.le⟩
  let Z : Set ℝ := Icc a b ∩ F ⁻¹' {0}
  have hK : IsCompact Z := isCompact_Icc.inter_right (isClosed_singleton.preimage hF)
  obtain ⟨c,hc,hmax⟩ := hK.exists_isMaxOn ⟨hZ.choose, hZ.choose_spec.1,hZ.choose_spec.2⟩ continuous_id.continuousOn
  have hc0 : F c = 0 := hc.2
  have hcB : c<b := lt_of_le_of_ne hc.1.2 (fun he => hB.ne' (he ▸ hc0))
  obtain ⟨x,hx,hFx⟩ := negative_to_right_of_neg_deriv (hs c).hasDerivAt hc0 (hd c hc.1 hc0) hcB
  obtain ⟨y,hy,hy0⟩ := intermediate_value_Icc hx.2.le hF.continuousOn
    (show (0:ℝ) ∈ Icc (F x) (F b) from ⟨hFx.le,hB.le⟩)
  have H : y ∈ Z := ⟨⟨hc.1.1.trans (hx.1.le.trans hy.1),hy.2⟩,hy0⟩
  exact (not_lt_of_ge (hmax H)) (hx.1.trans_le hy.1)

#print axioms no_upcrossing
end XuSchwarz
