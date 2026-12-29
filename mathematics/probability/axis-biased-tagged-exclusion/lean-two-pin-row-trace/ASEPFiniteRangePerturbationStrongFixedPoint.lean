import ASEPActualPalmMarkedTaggedKVVectorNondegenerateFCLTCovarianceData
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem asepUniformContractionFixedPointStrong {I E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (l:Filter I) [NeBot l] (A:I→E→L[ℂ] E) (A₀:E→L[ℂ] E)
    (b x:I→E) (b₀ x₀:E) (q:ℝ) (hq:q<1)
    (hA:∀ᶠi in l,‖A i‖≤q)
    (hx:∀ᶠi in l,x i=b i+A i (x i))
    (hx₀:x₀=b₀+A₀ x₀)
    (hb:Tendsto b l (𝓝 b₀))
    (hAx:Tendsto (fun i=>A i x₀) l (𝓝 (A₀ x₀))):
    Tendsto x l (𝓝 x₀):=by
  have H:Tendsto (fun i=>‖b i-b₀+(A i x₀-A₀ x₀)‖/(1-q)) l (𝓝 0):=by
    simpa using (((hb.sub (tendsto_const_nhds (x:=b₀))).add (hAx.sub (tendsto_const_nhds (x:=A₀ x₀)))).norm).div_const (1-q)
  have hq':0<1-q:=sub_pos.mpr hq
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hA,hx,H.eventually (eventually_lt_nhds hε)] with i hi hxi hHi
  have he:x i-x₀=(b i-b₀+(A i x₀-A₀ x₀))+A i (x i-x₀):=by
    rw [map_sub]
    calc
      _=b i+A i (x i)-(b₀+A₀ x₀):=by rw [←hxi,←hx₀]
      _=_:=by abel
  have hbnd:‖x i-x₀‖≤‖b i-b₀+(A i x₀-A₀ x₀)‖+q*‖x i-x₀‖:=by
    calc
      _=‖(b i-b₀+(A i x₀-A₀ x₀))+A i (x i-x₀)‖:=congrArg norm he
      _≤‖b i-b₀+(A i x₀-A₀ x₀)‖+‖A i (x i-x₀)‖:=norm_add_le _ _
      _≤_:=add_le_add_left ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))) _
  have hbnd':‖x i-x₀‖≤‖b i-b₀+(A i x₀-A₀ x₀)‖/(1-q):=by
    apply (le_div_iff₀ hq').mpr
    nlinarith [hbnd]
  rw [dist_eq_norm]
  exact hbnd'.trans_lt hHi

#print axioms asepUniformContractionFixedPointStrong
end
end ASEPTwoPin
