import RubinsteinDukeWeightedCurrentSpan
open Finset
namespace RubinsteinDuke

noncomputable def rdWeightedSpan {n:ℕ}(d:ℝ)(S:Finset (Fin (n+1)))(as:List (RDAttempt n)):ℝ:=
    (rdWeightedCurrentExtrema d S as).2-(rdWeightedCurrentExtrema d S as).1

noncomputable def rdWeightedSpanFraction {n:ℕ}(d:ℝ)(S:Finset (Fin (n+1)))(K:ℝ)(as:List (RDAttempt n)):ℝ:=
    max 0 (K-rdWeightedSpan d S as)/K

noncomputable def rdWeightedSpanThresholdValue {n:ℕ}(d:ℝ)(S:Finset (Fin (n+1)))(K:ℝ)(as:List (RDAttempt n)):ℝ:=
    if rdWeightedSpan d S as≤K then 1 else 0

theorem rd_weighted_span_nonneg {n:ℕ}(d:ℝ)(S:Finset (Fin (n+1)))(as:List (RDAttempt n)):
    0≤rdWeightedSpan d S as:=by
  cases as <;> simp [rdWeightedSpan,rdWeightedCurrentExtrema,sub_nonneg]

theorem rd_weighted_span_fraction_bounds {n:ℕ}(d:ℝ)(S:Finset (Fin (n+1)))(K:ℝ)(hK:0<K)(as:List (RDAttempt n)):
    0≤rdWeightedSpanFraction d S K as ∧ rdWeightedSpanFraction d S K as≤1:=by
  unfold rdWeightedSpanFraction
  constructor
  · positivity
  · rw [div_le_one₀ hK,max_le_iff]
    exact ⟨hK.le,by linarith [rd_weighted_span_nonneg d S as]⟩

theorem rd_weighted_span_threshold_bounds {n:ℕ}(d:ℝ)(S:Finset (Fin (n+1)))(K:ℝ)(as:List (RDAttempt n)):
    0≤rdWeightedSpanThresholdValue d S K as ∧ rdWeightedSpanThresholdValue d S K as≤1:=by
  unfold rdWeightedSpanThresholdValue
  split_ifs <;> norm_num

theorem rd_native_weighted_span_fraction_error (n:ℕ)(d ε:ℝ)(hd:0<d)(hε:0<ε)
    (S:Finset (Fin (n+1)))(as:List (RDAttempt n)):
    |rdCurrentRangeFraction S (occDensity d*rdLength n) as-
      rdWeightedSpanFraction d S (occDensity d*rdLength n) as|≤
      2*ε/occDensity d+(if rdWordHit (rdBadConfiguration n d ε) S as then 1 else 0):=by
  have hρ:0<occDensity d:=by unfold occDensity;positivity
  have hN:=rd_length_pos n
  have hK:0<occDensity d*rdLength n:=mul_pos hρ hN
  by_cases h:rdWordHit (rdBadConfiguration n d ε) S as
  · have hF:=rd_current_range_fraction_bounds S _ hK as
    have hG:=rd_weighted_span_fraction_bounds d S _ hK as
    simp only [h,if_true]
    rw [abs_le]
    have he:0≤2*ε/occDensity d:=by positivity
    constructor <;> linarith [hF.1,hF.2,hG.1,hG.2]
  · have H:=rd_native_current_span_error_good_word n d ε hd.le S as h
    unfold rdCurrentRangeFraction rdWeightedSpanFraction rdWeightedSpan
    simp only [h,if_false,add_zero]
    rw [←sub_div,abs_div,abs_of_pos hK,div_le_iff₀ hK]
    have hmax:=rd_max_zero_abs_le
      (occDensity d*rdLength n-(↑(rdLeftCurrentExtrema S as).2-↑(rdLeftCurrentExtrema S as).1))
      (occDensity d*rdLength n-rdWeightedSpan d S as) (2*ε*rdLength n) (by
        unfold rdWeightedSpan
        rw [show (occDensity d*rdLength n-(↑(rdLeftCurrentExtrema S as).2-↑(rdLeftCurrentExtrema S as).1))-
            (occDensity d*rdLength n-((rdWeightedCurrentExtrema d S as).2-(rdWeightedCurrentExtrema d S as).1))=
            -((↑(rdLeftCurrentExtrema S as).2-↑(rdLeftCurrentExtrema S as).1)-
            ((rdWeightedCurrentExtrema d S as).2-(rdWeightedCurrentExtrema d S as).1)) by ring,abs_neg]
        exact H)
    convert hmax using 1
    field_simp [hρ.ne']

/-- Both threshold directions use the same true bad-word event and
a shift of exactly 2εL, not a stochastic limiting assumption. -/
theorem rd_native_weighted_span_threshold_transfer (n:ℕ)(d ε:ℝ)(hd:0≤d)
    (S:Finset (Fin (n+1)))(as:List (RDAttempt n))(K:ℝ):
    rdSpanThresholdValue S K as≤rdWeightedSpanThresholdValue d S (K+2*ε*rdLength n) as+
      (if rdWordHit (rdBadConfiguration n d ε) S as then 1 else 0) ∧
    rdWeightedSpanThresholdValue d S K as≤rdSpanThresholdValue S (K+2*ε*rdLength n) as+
      (if rdWordHit (rdBadConfiguration n d ε) S as then 1 else 0):=by
  by_cases h:rdWordHit (rdBadConfiguration n d ε) S as
  · simp only [h,if_true]
    have H:=rd_span_threshold_bounds S K as
    have H1:=rd_weighted_span_threshold_bounds d S (K+2*ε*rdLength n) as
    have H2:=rd_weighted_span_threshold_bounds d S K as
    have H3:=rd_span_threshold_bounds S (K+2*ε*rdLength n) as
    constructor <;> linarith [H.2,H1.1,H2.2,H3.1]
  · have H:=abs_le.mp (rd_native_current_span_error_good_word n d ε hd S as h)
    simp only [h,if_false,add_zero]
    unfold rdSpanThresholdValue rdWeightedSpanThresholdValue rdWeightedSpan
    constructor
    · split_ifs with hL hR hR
      · norm_num
      · exfalso; linarith [H.1]
      · norm_num
      · norm_num
    · split_ifs with hL hR hR
      · norm_num
      · exfalso; linarith [H.2]
      · norm_num
      · norm_num

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_native_weighted_span_fraction_error
#print axioms RubinsteinDuke.rd_native_weighted_span_threshold_transfer
