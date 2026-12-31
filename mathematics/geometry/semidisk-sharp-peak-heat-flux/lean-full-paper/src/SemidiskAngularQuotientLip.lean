import SemidiskLipschitzProductInterval
noncomputable section
open Set Filter MeasureTheory Metric SemidiskModel
open scoped NNReal ENNReal Topology ContDiff
namespace SemidiskPhysical

theorem positive_quotient_interval_lip {A J:ℝ→ℝ} {C D:NNReal} {a b:ℝ} (hab:a≤b)
    (hA:LipschitzOnWith C A (Icc a b)) (hJ:LipschitzOnWith D J (Icc a b))
    (hP:∀ x∈Icc a b,0<J x):
    ∃ K:NNReal,LipschitzOnWith K (fun r=>A r/J r) (Icc a b):=by
  obtain ⟨M,hM⟩:=isCompact_Icc.exists_bound_of_continuousOn hA.continuousOn
  obtain ⟨x,hx,hMin⟩:=isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hJ.continuousOn
  let m:=J x
  have hm:0<m:=hP x hx
  have hMeas (r:ℝ) (hr:r∈Icc a b):m≤J r:=hMin hr
  let K:ℝ:=(C:ℝ)/m+(max M 0)*(D:ℝ)/(m*m)
  have hK:0≤K:=by dsimp [K];positivity
  refine ⟨K.toNNReal,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro r hr t ht
  have hJr:=hP r hr
  have hJt:=hP t ht
  have hMr:|A t|≤max M 0:=(show |A t|≤M by simpa [Real.norm_eq_abs] using hM t ht).trans (le_max_left _ _)
  have hA' : |A r-A t|≤(C:ℝ)*dist r t:=by simpa [Real.dist_eq] using hA.dist_le_mul r hr t ht
  have hJ' : |J t-J r|≤(D:ℝ)*dist r t:=by
    rw [abs_sub_comm]
    simpa [Real.dist_eq] using hJ.dist_le_mul r hr t ht
  rw [Real.dist_eq,Real.coe_toNNReal _ hK]
  calc
    |A r/J r-A t/J t|=|(A r-A t)/J r+A t*(J t-J r)/(J r*J t)|:=by
      congr 1;field_simp;ring
    _≤|(A r-A t)/J r|+|A t*(J t-J r)/(J r*J t)|:=abs_add_le _ _
    _≤((C:ℝ)*dist r t)/m+(max M 0)*((D:ℝ)*dist r t)/(m*m):=by
      rw [abs_div,abs_of_pos hJr,abs_div,abs_of_pos (mul_pos hJr hJt),abs_mul]
      apply add_le_add
      · exact (div_le_div_of_nonneg_left (abs_nonneg _) hm (hMeas r hr)).trans (div_le_div_of_nonneg_right hA' hm.le)
      · have hDen:m*m≤J r*J t:=mul_le_mul (hMeas r hr) (hMeas t ht) hm.le hJr.le
        exact (div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_pos hm hm) hDen).trans
          (div_le_div_of_nonneg_right (mul_le_mul hMr hJ' (abs_nonneg _) (le_max_right _ _)) (mul_nonneg hm.le hm.le))
    _=K*dist r t:=by unfold K;ring

theorem actual_angular_quotient_lip {Q:Point→ℝ} {C:NNReal} (hQ:LipschitzWith C Q) {k j:ℝ}
    (hk:0<k) (hFirst:∀ r∈Ioo 0 j,0<j1 r):
    ∀ a∈Ioo (0:ℝ) (j/k),∀ b∈Ioo (0:ℝ) (j/k),a≤b→
      ∃ D:NNReal,LipschitzOnWith D (fun r=>angularMoment Q r/scaledJ k r) (Icc a b):=by
  intro a ha b hb hab
  have hJ:ContDiff ℝ ∞ (scaledJ k):=j1_smooth.comp (contDiff_const.mul contDiff_id)
  obtain ⟨D,hD⟩:=smooth_interval_lip (hJ.of_le (by simp)) a b
  refine positive_quotient_interval_lip hab (angularMoment_lipschitz hQ).lipschitzOnWith hD ?_
  intro r hr
  exact hFirst _ ⟨mul_pos hk (ha.1.trans_le hr.1),by
    have h:=hr.2.trans_lt hb.2
    nlinarith only [(lt_div_iff₀ hk).mp h]⟩

#print axioms positive_quotient_interval_lip
#print axioms actual_angular_quotient_lip
end SemidiskPhysical
