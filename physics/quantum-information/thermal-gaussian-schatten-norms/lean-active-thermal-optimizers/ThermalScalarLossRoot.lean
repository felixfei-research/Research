import ThermalScalarLossShape

open Set Filter
open scoped Topology
namespace ThermalScalar
noncomputable section

theorem slopeRatio_zero {ell p q : ℝ} (hpq : p<q) : slopeRatio ell p q 0=0 := by
  simp [slopeRatio,Real.zero_rpow (sub_ne_zero.mpr hpq.ne')]

theorem slopeRatio_one {ell p q : ℝ} (he : 0<ell) : slopeRatio ell p q 1=(q-1)/(p-1) := by
  have hD : lossDenom ell 1=ell := by simp [lossDenom]
  rw [slopeRatio,hD,Real.one_rpow,mul_one,mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos he _).ne']

theorem lossDiff_zero {ell p q : ℝ} (hp : 1<p) (hpq : p<q) : lossDiff ell p q 0=1-ell := by
  simp [lossDiff,lossBase,Real.zero_rpow (sub_ne_zero.mpr hp.ne'),
    Real.zero_rpow (sub_ne_zero.mpr (hp.trans hpq).ne')]

theorem lossDiff_one {ell p q : ℝ} (he : 0<ell) : lossDiff ell p q 1=0 := by
  have hD : lossDenom ell 1=ell := by simp [lossDenom]
  simp [lossDiff,lossBase,hD,he.ne']

theorem lossDiff_single_crossing {ell p q : ℝ} (he : 0<ell) (hE : ell<1)
    (hp : 1<p) (hpq : p<q) :
    ∃ r∈Ioo (0:ℝ) 1, lossDiff ell p q r=0 ∧
      (∀ x∈Ico 0 r, 0<lossDiff ell p q x) ∧
      (∀ x∈Ioo r 1, lossDiff ell p q x<0) := by
  let F := lossDiff ell p q
  let Q := slopeRatio ell p q
  have hQcont : ContinuousOn Q (Icc 0 1) := slopeRatio_continuousOn he hE.le hp hpq
  have hQmono : StrictMonoOn Q (Icc 0 1) := slopeRatio_strictMonoOn he hE.le hp hpq
  have hQ0 : Q 0=0 := slopeRatio_zero hpq
  have hQ1 : 1<Q 1 := by
    change 1<slopeRatio ell p q 1
    rw [slopeRatio_one he,lt_div_iff₀ (sub_pos.mpr hp)]
    linarith
  obtain ⟨m,hm,hme⟩ := intermediate_value_Icc (show (0:ℝ)≤1 by norm_num) hQcont
    (show (1:ℝ)∈Icc (Q 0) (Q 1) by rw [hQ0]; exact ⟨by norm_num,hQ1.le⟩)
  have hm0 : 0<m := lt_of_le_of_ne hm.1 (by intro h; rw [← h,hQ0] at hme; norm_num at hme)
  have hm1 : m<1 := lt_of_le_of_ne hm.2 (by
    intro h
    have heq : Q 1=1 := by simpa [h] using hme
    rw [heq] at hQ1
    exact lt_irrefl _ hQ1)
  have hFc : ContinuousOn F (Icc 0 1) := lossDiff_continuousOn he hE.le hp hpq
  have hFA : StrictAntiOn F (Icc 0 m) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (hFc.mono (Icc_subset_Icc_right hm1.le))
    intro r hr
    rw [interior_Icc] at hr
    have hq : Q r<1 := (hQmono ⟨hr.1.le,hr.2.le.trans hm.2⟩ hm hr.2).trans_eq hme
    change deriv (lossDiff ell p q) r<0
    rw [(hasDerivAt_lossDiff he hE.le hp hr.1 (hr.2.le.trans hm.2)).deriv]
    exact mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr hp) (Real.rpow_pos_of_pos hr.1 _))
      (sub_neg.mpr hq)
  have hFM : StrictMonoOn F (Icc m 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (hFc.mono (Icc_subset_Icc_left hm0.le))
    intro r hr
    rw [interior_Icc] at hr
    have hq : 1<Q r := hme.symm.trans_lt (hQmono hm ⟨hm.1.trans hr.1.le,hr.2.le⟩ hr.1)
    change 0<deriv (lossDiff ell p q) r
    rw [(hasDerivAt_lossDiff he hE.le hp (hm0.trans hr.1) hr.2.le).deriv]
    exact mul_pos (mul_pos (sub_pos.mpr hp) (Real.rpow_pos_of_pos (hm0.trans hr.1) _))
      (sub_pos.mpr hq)
  have hF0 : 0<F 0 := by
    change 0<lossDiff ell p q 0
    rw [lossDiff_zero hp hpq]
    exact sub_pos.mpr hE
  have hF1 : F 1=0 := lossDiff_one he
  have hFm : F m<0 := (hFM (left_mem_Icc.mpr hm1.le) (right_mem_Icc.mpr hm1.le) hm1).trans_eq hF1
  obtain ⟨r,hr,hre⟩ := intermediate_value_Icc' hm0.le (hFc.mono (Icc_subset_Icc_right hm1.le))
    (show (0:ℝ)∈Icc (F m) (F 0) from ⟨hFm.le,hF0.le⟩)
  have hr0 : 0<r := lt_of_le_of_ne hr.1 (by intro H; rw [← H] at hre; exact hF0.ne' hre)
  have hrm : r<m := lt_of_le_of_ne hr.2 (by intro H; rw [H] at hre; exact hFm.ne hre)
  refine ⟨r,⟨hr0,hrm.trans hm1⟩,hre,?_,?_⟩
  · intro x hx
    exact hre.symm.trans_lt (hFA ⟨hx.1,hx.2.le.trans hr.2⟩ hr hx.2)
  · intro x hx
    by_cases H : x≤m
    · exact (hFA hr ⟨hr.1.trans hx.1.le,H⟩ hx.1).trans_eq hre
    · exact (hFM ⟨le_of_not_ge H,hx.2.le⟩ (right_mem_Icc.mpr hm1.le) hx.2).trans_eq hF1

#print axioms lossDiff_single_crossing
end
end ThermalScalar
