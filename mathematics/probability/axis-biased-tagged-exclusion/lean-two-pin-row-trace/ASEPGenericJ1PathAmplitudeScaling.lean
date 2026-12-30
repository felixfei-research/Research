import ASEPFiniteRangeGeneratingSupportUnconditionalPhysicalCadlagFCLTCovariance
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
def asepJ1PathScale (c:ℝ)(x:ASEPJ1Path):ASEPJ1Path:=⟨fun k t=>c*x.eval k t⟩
theorem asepJ1PathScaleCadlag (c:ℝ)(x:ASEPJ1CadlagPath):asepJ1Cadlag (asepJ1PathScale c x.val):=by
  constructor
  · intro k t;exact (x.property.1 k t).const_mul c
  · intro k t
    obtain ⟨a,ha⟩:=x.property.2 k t
    exact ⟨c*a,ha.const_mul c⟩
def asepJ1CadlagScale (c:ℝ)(x:ASEPJ1CadlagPath):ASEPJ1CadlagPath:=⟨asepJ1PathScale c x.val,asepJ1PathScaleCadlag c x⟩
theorem asepJ1PathScaleCost (c:ℝ)(x y:ASEPJ1Path)(l:ASEPJ1TimeChange):
    asepJ1Cost (asepJ1PathScale c x) (asepJ1PathScale c y) l≤ENNReal.ofReal (max 1 |c|)*asepJ1Cost x y l:=by
  unfold asepJ1Cost
  apply max_le
  · have h:1≤ENNReal.ofReal (max 1 |c|):=by exact_mod_cast (ENNReal.ofReal_le_ofReal (le_max_left (1:ℝ) |c|))
    exact (le_max_left _ _).trans (by simpa using mul_le_mul_right' h (max (asepJ1TimeCost l) (asepJ1PathCost x y l)))
  · unfold asepJ1PathCost
    apply iSup_le;intro k
    apply iSup_le;intro t
    change ENNReal.ofReal |c*x.eval k t-c*y.eval k (l t)|≤_
    rw [←mul_sub,abs_mul,ENNReal.ofReal_mul (abs_nonneg c)]
    apply mul_le_mul'
    · exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
    · exact (le_iSup_of_le k (le_iSup (fun t:ASEPBrownianInterval=>ENNReal.ofReal |x.eval k t-y.eval k (l t)|) t)).trans (le_max_right _ _)
theorem asepJ1PathScaleRawDistance (c:ℝ)(x y:ASEPJ1Path):
    asepJ1RawDistance (asepJ1PathScale c x) (asepJ1PathScale c y)≤ENNReal.ofReal (max 1 |c|)*asepJ1RawDistance x y:=by
  unfold asepJ1RawDistance
  rw [ENNReal.mul_iInf (fun h _=>False.elim (ENNReal.ofReal_ne_top h))]
  apply le_iInf;intro l
  exact (iInf_le _ l).trans (asepJ1PathScaleCost c x y l)
theorem asepJ1PathScaleLipschitz (c:ℝ):LipschitzWith (max 1 |c|).toNNReal (asepJ1PathScale c):=by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let K:=max 1 |c|
  have hK:0≤K:=le_trans zero_le_one (le_max_left _ _)
  have hK1:1≤K:=le_max_left _ _
  change (asepJ1BoundedDistance (asepJ1PathScale c x) (asepJ1PathScale c y)).toReal≤(K.toNNReal:ℝ)*(asepJ1BoundedDistance x y).toReal
  rw [Real.coe_toNNReal _ hK]
  have H:asepJ1BoundedDistance (asepJ1PathScale c x) (asepJ1PathScale c y)≤ENNReal.ofReal K*asepJ1BoundedDistance x y:=by
    unfold asepJ1BoundedDistance
    by_cases h:asepJ1RawDistance x y≤1
    · rw [min_eq_right h];exact (min_le_right _ _).trans (asepJ1PathScaleRawDistance c x y)
    · rw [min_eq_left (le_of_not_ge h),mul_one]
      exact (min_le_left _ _).trans (by simpa using ENNReal.ofReal_le_ofReal hK1)
  have hfin:asepJ1BoundedDistance x y≠⊤:=ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)
  have H':=ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) H
  simpa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hK] using H'
theorem asepJ1CadlagScaleLipschitz (c:ℝ):LipschitzWith (max 1 |c|).toNNReal (asepJ1CadlagScale c):=by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  exact (asepJ1PathScaleLipschitz c).dist_le_mul x.val y.val
#print axioms asepJ1PathScaleCadlag
#print axioms asepJ1PathScaleCost
#print axioms asepJ1PathScaleRawDistance
#print axioms asepJ1PathScaleLipschitz
#print axioms asepJ1CadlagScaleLipschitz
end
end ASEPTwoPin
