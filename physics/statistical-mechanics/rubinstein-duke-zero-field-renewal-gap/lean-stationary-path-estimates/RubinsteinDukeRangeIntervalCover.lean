import RubinsteinDukeGaussianComparatorCubic
open Finset
namespace RubinsteinDuke

structure RDRangeExtrema where
  lo:ℝ
  hi:ℝ
  lo_nonpos:lo≤0
  hi_nonneg:0≤hi

noncomputable def rdRangeFraction (b:ℝ)(x:RDRangeExtrema):ℝ:=max 0 (b-(x.hi-x.lo))/b

def RDRangeInInterval (l w:ℝ)(x:RDRangeExtrema):Prop:=l≤x.lo ∧ x.hi≤l+w

noncomputable def rdRangeIntervalIndicator (l w:ℝ)(x:RDRangeExtrema):ℝ:=by
  classical
  exact if RDRangeInInterval l w x then 1 else 0

theorem rd_range_fraction_bounds (b:ℝ)(hb:0<b)(x:RDRangeExtrema):0≤rdRangeFraction b x ∧ rdRangeFraction b x≤1:=by
  unfold rdRangeFraction
  exact ⟨div_nonneg (le_max_left ..) hb.le,(div_le_one₀ hb).mpr
    (max_le hb.le (by linarith [x.lo_nonpos,x.hi_nonneg]))⟩

theorem rd_range_fraction_centered_interval_lower (b w:ℝ)(hb:0<b)(hw:0<w)(hwb:w<b)(x:RDRangeExtrema):
    (b-w)/b*rdRangeIntervalIndicator (-w/2) w x≤rdRangeFraction b x:=by
  unfold rdRangeIntervalIndicator
  split
  · rename_i h
    unfold RDRangeInInterval at h
    rw [mul_one]
    unfold rdRangeFraction
    apply div_le_div_of_nonneg_right _ hb.le
    linarith [h.1,h.2,le_max_right (0:ℝ) (b-(x.hi-x.lo))]
  · rw [mul_zero]
    exact (rd_range_fraction_bounds b hb x).1

/-- A true range of width at most b, starting at zero, lies in one
of N+1 deterministic intervals of width b+s with left endpoints
−i*s, where N*s≥b. No path or probabilistic assumption. -/
theorem rd_range_interval_cover (b s:ℝ)(hb:0<b)(hs:0<s)(N:ℕ)(hN:b≤(N:ℝ)*s)(x:RDRangeExtrema)
    (hx:x.hi-x.lo≤b):
    ∃ i:ℕ,i≤N ∧ RDRangeInInterval (-((i:ℝ)*s)) (b+s) x:=by
  have hlo:-b≤x.lo:=by linarith [x.hi_nonneg]
  let i:=Nat.ceil (-x.lo/s)
  have hq:0≤-x.lo/s:=div_nonneg (neg_nonneg.mpr x.lo_nonpos) hs.le
  have hceil:-x.lo/s≤(i:ℝ):=Nat.le_ceil _
  have hi1:(i:ℝ) < -x.lo/s+1:=Nat.ceil_lt_add_one hq
  have hiN:i≤N:=Nat.ceil_le.mpr ((div_le_iff₀ hs).mpr (by linarith))
  refine ⟨i,hiN,?_⟩
  unfold RDRangeInInterval
  constructor
  · have H: -x.lo≤(i:ℝ)*s:=(div_le_iff₀ hs).mp hceil
    linarith
  · have H:((i:ℝ)-1)*s≤-x.lo:=(le_div_iff₀ hs).mp (by linarith)
    nlinarith only [hx,H]

theorem rd_range_fraction_interval_cover_upper (b s:ℝ)(hb:0<b)(hs:0<s)(N:ℕ)(hN:b≤(N:ℝ)*s)(x:RDRangeExtrema):
    rdRangeFraction b x≤∑ i∈range (N+1),rdRangeIntervalIndicator (-((i:ℝ)*s)) (b+s) x:=by
  classical
  have hI:∀ i:ℕ,0≤rdRangeIntervalIndicator (-((i:ℝ)*s)) (b+s) x:=by
    intro i;unfold rdRangeIntervalIndicator;split <;> norm_num
  by_cases hx:x.hi-x.lo≤b
  · obtain ⟨i,hi,hxI⟩:=rd_range_interval_cover b s hb hs N hN x hx
    have H:rdRangeIntervalIndicator (-((i:ℝ)*s)) (b+s) x=1:=by simp [rdRangeIntervalIndicator,hxI]
    have HM:=Finset.single_le_sum (f:=fun j:ℕ=>rdRangeIntervalIndicator (-((j:ℝ)*s)) (b+s) x)
      (fun j _=>hI j) (mem_range.mpr (by omega : i<N+1))
    change rdRangeIntervalIndicator (-((i:ℝ)*s)) (b+s) x≤_ at HM
    rw [H] at HM
    exact (rd_range_fraction_bounds b hb x).2.trans HM
  · have H:rdRangeFraction b x=0:=by unfold rdRangeFraction;rw [max_eq_left (by linarith),zero_div]
    rw [H]
    exact Finset.sum_nonneg (fun i _=>hI i)

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_range_fraction_centered_interval_lower
#print axioms RubinsteinDuke.rd_range_fraction_interval_cover_upper
