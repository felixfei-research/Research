import ThermalScalarAmpResult

open Set Filter
open scoped Topology
namespace ThermalScalar
noncomputable section

def Crossing (F : ℝ→ℝ) (r : ℝ) : Prop :=
  r∈Ioc 0 1 ∧ ∀ x∈Ioo (0:ℝ) 1, (0<F x ↔ x<r) ∧ (F x<0 ↔ r<x)

theorem strict_crossing {F : ℝ→ℝ} {r : ℝ} (hr : r∈Ioo 0 1) (hz : F r=0)
    (hL : ∀ x∈Ico 0 r,0<F x) (hR : ∀ x∈Ioo r 1,F x<0) : Crossing F r := by
  refine ⟨⟨hr.1,hr.2.le⟩,fun x hx=>⟨?_,?_⟩⟩
  · refine ⟨fun h=>?_ ,fun h=>hL x ⟨hx.1.le,h⟩⟩
    by_contra H
    rcases (le_of_not_gt H).eq_or_lt with H|H
    · rw [← H,hz] at h
      exact lt_irrefl _ h
    · exact (not_lt_of_ge (hR x ⟨H,hx.2⟩).le) h
  · refine ⟨fun h=>?_ ,fun h=>hR x ⟨h,hx.2⟩⟩
    by_contra H
    rcases (le_of_not_gt H).eq_or_lt with H|H
    · rw [H,hz] at h
      exact lt_irrefl _ h
    · exact (not_lt_of_ge (hL x ⟨hx.1.le,H⟩).le) h

theorem endpoint_crossing {F : ℝ→ℝ} (h : ∀ x∈Ioo (0:ℝ) 1,0<F x) : Crossing F 1 := by
  refine ⟨⟨by norm_num,le_rfl⟩,fun x hx=>?_⟩
  exact ⟨⟨fun _=>hx.2,fun _=>h x hx⟩,⟨fun H=>False.elim ((not_lt_of_ge (h x hx).le) H),
    fun H=>False.elim (lt_asymm H hx.2)⟩⟩

theorem crossing_unique {F : ℝ→ℝ} {r s : ℝ}
    (hr : Crossing F r) (hs : Crossing F s) : r=s := by
  by_contra H
  rcases lt_or_gt_of_ne H with H|H
  · obtain ⟨x,hx,hxs⟩ := exists_between H
    have hI : x∈Ioo (0:ℝ) 1 := ⟨hr.1.1.trans hx,hxs.trans_le hs.1.2⟩
    exact lt_asymm ((hr.2 x hI).2.mpr hx) ((hs.2 x hI).1.mpr hxs)
  · obtain ⟨x,hx,hxr⟩ := exists_between H
    have hI : x∈Ioo (0:ℝ) 1 := ⟨hs.1.1.trans hx,hxr.trans_le hr.1.2⟩
    exact lt_asymm ((hs.2 x hI).2.mpr hx) ((hr.2 x hI).1.mpr hxr)

theorem crossing_selector_continuousOn {B : Type*} [TopologicalSpace B] {s : Set B}
    {F : B→ℝ→ℝ} {r : B→ℝ} (hr : ∀ b∈s,Crossing (F b) (r b))
    (hF : ∀ x∈Ioo (0:ℝ) 1,ContinuousOn (fun b=>F b x) s) : ContinuousOn r s := by
  intro b hb
  change Tendsto r (𝓝[s] b) (𝓝 (r b))
  refine Metric.tendsto_nhds.mpr fun ε hε=>?_
  have hR := (hr b hb).1
  obtain ⟨a,ha,haB⟩ := exists_between (show max 0 (r b-ε) < r b from
    max_lt hR.1 (sub_lt_self _ hε))
  have haI : a∈Ioo (0:ℝ) 1 := ⟨(le_max_left _ _).trans_lt ha,haB.trans_le hR.2⟩
  have Ea : ∀ᶠ c in 𝓝[s] b, 0<F c a :=
    ((hF a haI b hb).tendsto).eventually (lt_mem_nhds (((hr b hb).2 a haI).1.mpr haB))
  have Em : ∀ᶠ c in 𝓝[s] b,c∈s := self_mem_nhdsWithin
  by_cases H : r b<1
  · obtain ⟨z,hz,hzB⟩ := exists_between (show r b < min 1 (r b+ε) from
      lt_min H (lt_add_of_pos_right _ hε))
    have hzI : z∈Ioo (0:ℝ) 1 := ⟨hR.1.trans hz,hzB.trans_le (min_le_left _ _)⟩
    have Ez : ∀ᶠ c in 𝓝[s] b,F c z<0 :=
      ((hF z hzI b hb).tendsto).eventually (gt_mem_nhds (((hr b hb).2 z hzI).2.mpr hz))
    filter_upwards [Ea,Ez,Em] with c hc hz' hcs
    rw [Real.dist_eq,abs_lt]
    constructor
    · have ha' := ((hr c hcs).2 a haI).1.mp hc
      linarith [(le_max_right 0 (r b-ε)).trans_lt ha]
    · have hz' := ((hr c hcs).2 z hzI).2.mp hz'
      linarith [hzB.trans_le (min_le_right 1 (r b+ε))]
  · have hOne : r b=1 := le_antisymm hR.2 (le_of_not_gt H)
    filter_upwards [Ea,Em] with c hc hcs
    rw [Real.dist_eq,abs_lt]
    constructor
    · have ha' := ((hr c hcs).2 a haI).1.mp hc
      linarith [(le_max_right 0 (r b-ε)).trans_lt ha]
    · linarith [(hr c hcs).1.2]

theorem lossDiff_equal_positive {ell p x : ℝ} (he : 0<ell) (hE : ell<1) (hp : 1<p)
    (hx : x∈Ioo 0 1) : 0<lossDiff ell p p x := by
  have hcont : ContinuousOn (lossDiff ell p p) (Icc x 1) := by
    unfold lossDiff
    have hg := Real.continuous_rpow_const (sub_nonneg.mpr hp.le)
    exact ((continuousOn_const.add (continuousOn_const.mul
      (hg.comp_continuousOn (lossBase_continuousOn he hE.le)))).sub hg.continuousOn).mono
        (Icc_subset_Icc_left hx.1.le)
  have hA : StrictAntiOn (lossDiff ell p p) (Icc x 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont
    intro r hr
    rw [interior_Icc] at hr
    have hr0 : 0<r := hx.1.trans hr.1
    rw [(hasDerivAt_lossDiff he hE.le hp hr0 hr.2.le).deriv]
    apply mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr hp) (Real.rpow_pos_of_pos hr0 _))
    apply sub_neg.mpr
    unfold slopeRatio
    rw [sub_self,Real.rpow_zero,div_self (sub_ne_zero.mpr hp.ne'),one_mul,mul_one]
    apply (div_lt_one (Real.rpow_pos_of_pos (lossDenom_pos he hE.le hr.2.le) _)).2
    apply Real.rpow_lt_rpow he.le _ (by linarith)
    unfold lossDenom
    linarith [mul_pos (sub_pos.mpr hE) (sub_pos.mpr hr.2)]
  have h := hA (left_mem_Icc.mpr hx.2.le) (right_mem_Icc.mpr hx.2.le) hx.2
  rwa [lossDiff_one he] at h

theorem ampDrive_equal_positive {k p x : ℝ} (hk : 1<k) (hp : 1<p)
    (hx : x∈Ioo 0 1) : 0<ampDrive k p p x := by
  have hki : 0<k⁻¹ := inv_pos.mpr (by linarith)
  have hK : k⁻¹<1 := inv_lt_one_of_one_lt₀ hk
  have he : 1<dualExp p := lt_add_of_pos_right _ (inv_pos.mpr (sub_pos.mpr hp))
  have hs := ampBase_mem hk ⟨hx.1.le,hx.2⟩
  apply (ampDrive_sign hk hp hp ⟨hx.1.le,hx.2⟩).1.mpr
  exact lossDiff_equal_positive hki hK he ⟨Real.rpow_pos_of_pos hs.1 _,by
    simpa using Real.rpow_lt_rpow hs.1.le hs.2 (sub_pos.mpr hp)⟩

end
end ThermalScalar
