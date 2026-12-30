import ASEPGenericJ1CadlagFiniteCounts
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
theorem asepFiniteRangeScaledCountLeftConstant (D:Finset Site)(a:ASEPFiniteRangeMarkedRealTimePath D)(T:NNReal)
    (i:{z:Site // z∈D})(t:ℝ)(ht:0<t):
    ∃u<t,∃d:ℕ,∀v,u<v→v<t→asepFiniteRangeMarkedCountRegularization D a (T*v.toNNReal) i=d:=by
  by_cases hT:T=0
  · refine ⟨0,ht,asepFiniteRangeMarkedCountRegularization D a 0 i,?_⟩;simp [hT]
  · have hT':0<(T:ℝ):=by exact_mod_cast (pos_iff_ne_zero.mpr hT)
    have hTT:0<T*t.toNNReal:=mul_pos (by exact_mod_cast hT') (Real.toNNReal_pos.mpr ht)
    obtain ⟨U,hU,d,hd⟩:=asepFiniteRangeMarkedCountRegularizationLeftConstant D a (T*t.toNNReal) hTT
    refine ⟨(U:ℝ)/T,?_,d i,?_⟩
    · apply (div_lt_iff₀ hT').2
      have h:(U:ℝ)<((T*t.toNNReal:NNReal):ℝ):=by exact_mod_cast hU
      push_cast at h
      rw [Real.coe_toNNReal _ ht.le] at h
      linarith
    · intro v hv hvt
      have hv0:0≤v:=(div_nonneg U.coe_nonneg hT'.le).trans hv.le
      apply congrFun (hd (T*v.toNNReal) ?_ ?_) i
      · have H:(U:ℝ)<v*(T:ℝ):=(div_lt_iff₀ hT').mp hv
        apply NNReal.coe_lt_coe.mp
        push_cast
        rw [Real.coe_toNNReal _ hv0]
        linarith
      · apply mul_lt_mul_of_pos_left _ (by exact_mod_cast hT')
        apply NNReal.coe_lt_coe.mp
        rw [Real.coe_toNNReal _ hv0,Real.coe_toNNReal _ ht.le]
        exact hvt
theorem asepFiniteRangePhysicalJ1Cadlag (D:Finset Site)(ρ:ℝ)(p:Site→ℝ)(r:ℝ)(a:ASEPFiniteRangeMarkedRealTimePath D):
    asepJ1Cadlag (asepFiniteRangePhysicalJ1Path D ρ p r a):=by
  let T:NNReal:=(r^2).toNNReal
  let c:=fun (i:{z:Site // z∈D})(t:ℝ)=>asepFiniteRangeMarkedCountRegularization D a (T*t.toNNReal) i
  let w:=fun k (i:{z:Site // z∈D})=>r⁻¹*(actualPalmSiteAxis k i.val:ℝ)
  let b:=fun k:Fin 2=>r⁻¹*(T:ℝ)*(1-ρ)*asepFiniteRangeRateMean D p k
  have hRc(i:{z:Site // z∈D})(t:ℝ)(ht:t∈Set.Icc (0:ℝ) 1):∃u>t,∀v,t≤v→v<u→c i v=c i t:=
    asepFiniteRangeScaledCountRightConstant D a T i t ht.1
  have hLc(i:{z:Site // z∈D})(t:ℝ)(ht:t∈Set.Icc (0:ℝ) 1)(ht0:0<t):∃u<t,∃d:ℕ,∀v,u<v→v<t→c i v=d:=
    asepFiniteRangeScaledCountLeftConstant D a T i t ht0
  have he:asepFiniteRangePhysicalJ1Path D ρ p r a=asepJ1FiniteCountPath c w b:=by
    unfold asepFiniteRangePhysicalJ1Path asepJ1FiniteCountPath
    congr 1
    funext k t
    change asepPhysicalScaledPath (asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p) r a k t=_
    unfold asepPhysicalScaledPath asepFiniteRangeMarkedCenteredAxisDisplacement asepFiniteRangeMarkedAxisDisplacement c w b T
    push_cast
    rw [Real.coe_toNNReal _ t.property.1,mul_sub,Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl;intro i hi;ring
    · ring
  rw [he]
  exact asepJ1FiniteCountCadlag c w b hRc hLc
def asepFiniteRangePhysicalCadlagPath (D:Finset Site)(ρ:ℝ)(p:Site→ℝ)(r:ℝ)(a:ASEPFiniteRangeMarkedRealTimePath D):ASEPJ1CadlagPath:=
  ⟨asepFiniteRangePhysicalJ1Path D ρ p r a,asepFiniteRangePhysicalJ1Cadlag D ρ p r a⟩
def asepBrownianCadlagPath (x:ASEPBrownianVectorPath):ASEPJ1CadlagPath:=
  ⟨asepJ1ContinuousPath x,asepJ1ContinuousPathCadlag x⟩
theorem asepFiniteRangePhysicalCadlagPathMeasurable (D:Finset Site)(ρ:ℝ)(p:Site→ℝ)(r:ℝ):
    Measurable (asepFiniteRangePhysicalCadlagPath D ρ p r):=(asepFiniteRangePhysicalJ1PathMeasurable D ρ p r).subtype_mk
theorem asepBrownianCadlagPathLipschitz:LipschitzWith 1 asepBrownianCadlagPath:=by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  exact asepJ1ContinuousPathLipschitz.dist_le_mul x y
#print axioms asepFiniteRangeScaledCountLeftConstant
#print axioms asepFiniteRangePhysicalJ1Cadlag
#print axioms asepFiniteRangePhysicalCadlagPathMeasurable
#print axioms asepBrownianCadlagPathLipschitz
end
end ASEPTwoPin
