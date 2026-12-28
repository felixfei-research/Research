import RubinsteinDukeConditionalDeterministicCubic
open Finset
namespace RubinsteinDuke

/-- Sample the actual weighted current only at successive block
endpoints (including the initial vertex). The occupation is carried
between blocks exactly as in the whole native word. -/
noncomputable def rdNativeGridExtrema {n:ℕ}(d:ℝ)(m:ℕ)(S:Finset (Fin (n+1)))
    (as:List (RDAttempt n)):ℕ→ℝ×ℝ
 | 0=>(0,0)
 | r+1=>
    let xs:=as.take m
    let z:=rdNativeGridExtrema d m (rdNativeOccupationEnd S xs) (as.drop m) r
    let t:=rdWeightedWordTotal d S xs
    (min 0 (t+z.1),max 0 (t+z.2))

noncomputable def rdNativeGridSpan {n:ℕ}(d:ℝ)(m r:ℕ)(S:Finset (Fin (n+1)))
    (as:List (RDAttempt n)):ℝ:=
    (rdNativeGridExtrema d m S as r).2-(rdNativeGridExtrema d m S as r).1

theorem rd_native_grid_span_nonneg {n:ℕ}(d:ℝ)(m r:ℕ)(S:Finset (Fin (n+1)))(as:List (RDAttempt n)):
    0≤rdNativeGridSpan d m r S as:=by
  cases r <;> simp [rdNativeGridSpan,rdNativeGridExtrema,sub_nonneg]

/-- Exact native good block event gives full vs sampled extrema error
at most ηL (not a multiple of the number of blocks). -/
theorem rd_native_grid_extrema_good_error {n:ℕ}(d η:ℝ)(m r:ℕ)(S:Finset (Fin (n+1)))
    (as:List (RDAttempt n))(hlen:as.length=r*m)
    (h:¬rdNativeBlockMaxHit d η m S as r)(hη:0≤η):
    |(rdWeightedCurrentExtrema d S as).1-(rdNativeGridExtrema d m S as r).1|≤η*rdLength n ∧
    |(rdWeightedCurrentExtrema d S as).2-(rdNativeGridExtrema d m S as r).2|≤η*rdLength n:=by
  induction r generalizing S as with
  | zero=>
    have hnil:as=[]:=List.length_eq_zero_iff.mp (by simpa using hlen)
    subst as
    simp [rdNativeGridExtrema,rdWeightedCurrentExtrema]
    exact mul_nonneg hη (rd_length_pos n).le
  | succ r ih=>
    let xs:=as.take m
    let ys:=as.drop m
    let T:=rdNativeOccupationEnd S xs
    have hfirst:¬rdCurrentWordHit d η ⟨S,0,0⟩ xs:=(not_or.mp h).1
    have hrest:¬rdNativeBlockMaxHit d η m T ys r:=(not_or.mp h).2
    have hrestlen:ys.length=r*m:=by
      dsimp [ys];rw [List.length_drop,hlen,Nat.succ_mul];omega
    have Htail:=ih T ys hrestlen hrest
    have Hfirst:=rd_native_nohit_weighted_extrema_bound d η (⟨S,0,0⟩:RDCurrentState n) xs hfirst
    simp only [zero_add] at Hfirst
    have Happend:=rd_weighted_extrema_append d S xs ys
    have E:xs++ys=as:=List.take_append_drop _ _
    rw [E] at Happend
    rw [Happend.1,Happend.2]
    change |min (rdWeightedCurrentExtrema d S xs).1
      (rdWeightedWordTotal d S xs+(rdWeightedCurrentExtrema d T ys).1)-
      min 0 (rdWeightedWordTotal d S xs+(rdNativeGridExtrema d m T ys r).1)|≤η*rdLength n ∧
      |max (rdWeightedCurrentExtrema d S xs).2
      (rdWeightedWordTotal d S xs+(rdWeightedCurrentExtrema d T ys).2)-
      max 0 (rdWeightedWordTotal d S xs+(rdNativeGridExtrema d m T ys r).2)|≤η*rdLength n
    constructor
    · apply rd_min_pair_error
      · simpa using Hfirst.1
      · convert Htail.1 using 1;congr 1;ring
    · apply rd_max_pair_error
      · simpa using Hfirst.2
      · convert Htail.2 using 1;congr 1;ring

theorem rd_native_grid_span_good_error {n:ℕ}(d η:ℝ)(m r:ℕ)(S:Finset (Fin (n+1)))
    (as:List (RDAttempt n))(hlen:as.length=r*m)
    (h:¬rdNativeBlockMaxHit d η m S as r)(hη:0≤η):
    |rdWeightedSpan d S as-rdNativeGridSpan d m r S as|≤2*η*rdLength n:=by
  have H:=rd_native_grid_extrema_good_error d η m r S as hlen h hη
  unfold rdWeightedSpan rdNativeGridSpan
  have H1:=abs_le.mp H.1
  have H2:=abs_le.mp H.2
  rw [abs_le]
  constructor <;> linarith [H1.1,H1.2,H2.1,H2.2]

noncomputable def rdNativeGridRangeFraction {n:ℕ}(d:ℝ)(m r:ℕ)(S:Finset (Fin (n+1)))(K:ℝ)
    (as:List (RDAttempt n)):ℝ:=max 0 (K-rdNativeGridSpan d m r S as)/K

noncomputable def rdNativeGridThreshold {n:ℕ}(d:ℝ)(m r:ℕ)(S:Finset (Fin (n+1)))(K:ℝ)
    (as:List (RDAttempt n)):ℝ:=if rdNativeGridSpan d m r S as≤K then 1 else 0

theorem rd_native_grid_range_fraction_bounds {n:ℕ}(d:ℝ)(m r:ℕ)(S:Finset (Fin (n+1)))(K:ℝ)
    (hK:0<K)(as:List (RDAttempt n)):
    0≤rdNativeGridRangeFraction d m r S K as ∧ rdNativeGridRangeFraction d m r S K as≤1:=by
  unfold rdNativeGridRangeFraction
  constructor
  · positivity
  · rw [div_le_one₀ hK,max_le_iff]
    exact ⟨hK.le,by linarith [rd_native_grid_span_nonneg d m r S as]⟩

theorem rd_native_grid_threshold_bounds {n:ℕ}(d:ℝ)(m r:ℕ)(S:Finset (Fin (n+1)))(K:ℝ)
    (as:List (RDAttempt n)):
    0≤rdNativeGridThreshold d m r S K as ∧ rdNativeGridThreshold d m r S K as≤1:=by
  unfold rdNativeGridThreshold
  split_ifs <;> norm_num

theorem rd_native_grid_fraction_comparison {n:ℕ}(d η:ℝ)(hd:0<d)(hη:0<η)(m r:ℕ)
    (S:Finset (Fin (n+1)))(as:List (RDAttempt n))(hlen:as.length=r*m):
    |rdWeightedSpanFraction d S (occDensity d*rdLength n) as-
      rdNativeGridRangeFraction d m r S (occDensity d*rdLength n) as|≤
      2*η/occDensity d+(if rdNativeBlockMaxHit d η m S as r then 1 else 0):=by
  let K:=occDensity d*rdLength n
  have hρ:0<occDensity d:=by unfold occDensity;positivity
  have hK:0<K:=mul_pos hρ (rd_length_pos n)
  by_cases H:rdNativeBlockMaxHit d η m S as r
  · have H1:=rd_weighted_span_fraction_bounds d S K hK as
    have H2:=rd_native_grid_range_fraction_bounds d m r S K hK as
    simp only [H,if_true]
    change |rdWeightedSpanFraction d S K as-rdNativeGridRangeFraction d m r S K as|≤_
    rw [abs_le];constructor <;> linarith [H1.1,H1.2,H2.1,H2.2,show 0≤2*η/occDensity d by positivity]
  · have HS:=rd_native_grid_span_good_error d η m r S as hlen H hη.le
    simp only [H,if_false,add_zero]
    have Hspan:|K-rdWeightedSpan d S as-(K-rdNativeGridSpan d m r S as)|≤2*η*rdLength n:=by
      rw [abs_le] at HS ⊢;constructor <;> linarith [HS.1,HS.2]
    have Hmax:=rd_max_zero_abs_le _ _ _ Hspan
    change |max 0 (K-rdWeightedSpan d S as)/K-max 0 (K-rdNativeGridSpan d m r S as)/K|≤_
    rw [←sub_div,abs_div,abs_of_pos hK,div_le_iff₀ hK]
    convert Hmax using 1
    dsimp [K];field_simp [hρ.ne']

theorem rd_native_grid_threshold_comparison {n:ℕ}(d η K:ℝ)(hη:0≤η)(m r:ℕ)
    (S:Finset (Fin (n+1)))(as:List (RDAttempt n))(hlen:as.length=r*m):
    rdWeightedSpanThresholdValue d S K as≤rdNativeGridThreshold d m r S (K+2*η*rdLength n) as+
      (if rdNativeBlockMaxHit d η m S as r then 1 else 0) ∧
    rdNativeGridThreshold d m r S K as≤rdWeightedSpanThresholdValue d S (K+2*η*rdLength n) as+
      (if rdNativeBlockMaxHit d η m S as r then 1 else 0):=by
  by_cases H:rdNativeBlockMaxHit d η m S as r
  · simp only [H,if_true]
    have H1:=rd_weighted_span_threshold_bounds d S K as
    have H2:=rd_native_grid_threshold_bounds d m r S (K+2*η*rdLength n) as
    have H3:=rd_native_grid_threshold_bounds d m r S K as
    have H4:=rd_weighted_span_threshold_bounds d S (K+2*η*rdLength n) as
    constructor <;> linarith [H1.2,H2.1,H3.2,H4.1]
  · have HS:=abs_le.mp (rd_native_grid_span_good_error d η m r S as hlen H hη)
    simp only [H,if_false,add_zero]
    unfold rdWeightedSpanThresholdValue rdNativeGridThreshold
    constructor
    · split_ifs with h1 h2 h2
      · norm_num
      · exact False.elim (h2 (by linarith [HS.1]))
      · norm_num
      · norm_num
    · split_ifs with h1 h2 h2
      · norm_num
      · exact False.elim (h2 (by linarith [HS.2]))
      · norm_num
      · norm_num

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_native_grid_extrema_good_error
#print axioms RubinsteinDuke.rd_native_grid_span_good_error
#print axioms RubinsteinDuke.rd_native_grid_fraction_comparison
#print axioms RubinsteinDuke.rd_native_grid_threshold_comparison
