import ASEPGenericJ1HorizonWeakFromFinite
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
def asepJ1IntegerHorizon (n:ℕ):NNReal:=(n+1:ℕ)
theorem asepJ1IntegerHorizonPos(n:ℕ):0<asepJ1IntegerHorizon n:=by unfold asepJ1IntegerHorizon;positivity
def asepJ1HorizonFraction (n m:ℕ)(h:n≤m):ASEPBrownianInterval:=
  ⟨((n:ℝ)+1)/((m:ℝ)+1),⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by rw [one_mul]; exact add_le_add_right (by exact_mod_cast h) 1)⟩⟩
theorem asepJ1HorizonFractionTime (n m:ℕ)(h:n≤m)(t:ASEPBrownianInterval):
    asepJ1IntegerHorizon m*(asepJ1PrefixTime (asepJ1HorizonFraction n m h) t).val.toNNReal=
      asepJ1IntegerHorizon n*t.val.toNNReal:=by
  apply NNReal.eq
  push_cast
  rw [Real.coe_toNNReal _ (asepJ1PrefixTime (asepJ1HorizonFraction n m h) t).property.1,Real.coe_toNNReal _ t.property.1]
  unfold asepJ1IntegerHorizon asepJ1PrefixTime asepJ1HorizonFraction
  push_cast
  have H:((m:ℝ)+1)≠0:=by positivity
  field_simp
def asepJ1ConsistentHorizon (x:ASEPJ1HorizonFamily):Prop:=
  ∀n m (h:n≤m),asepJ1CadlagPrefix (asepJ1HorizonFraction n m h) (x.path m)=x.path n
abbrev ASEPJ1InfiniteCadlagPath:={x:ASEPJ1HorizonFamily//asepJ1ConsistentHorizon x}
def asepJ1HorizonPrefixPack (N:ℕ)(x:ASEPJ1CadlagPath)(i:Fin N):ASEPJ1CadlagPath:=
  asepJ1CadlagPrefix (asepJ1HorizonFraction i.val N i.isLt.le) x
theorem asepJ1HorizonPrefixPackMeasurable (N:ℕ):Measurable (asepJ1HorizonPrefixPack N):=
  measurable_pi_lambda _ fun i=>asepJ1CadlagPrefixMeasurable _
theorem asepJ1HorizonPrefixPackContinuousAt (N:ℕ)(x:ASEPJ1CadlagPath)(h:∀k,Continuous (x.val.eval k)):
    ContinuousAt (asepJ1HorizonPrefixPack N) x:=by
  apply continuousAt_pi.mpr
  intro i
  exact asepJ1CadlagPrefixContinuousAt _ x h
theorem asepJ1ConsistentFinitePack (x:ASEPJ1HorizonFamily)(h:asepJ1ConsistentHorizon x)(N:ℕ):
    asepJ1HorizonFinite N x=asepJ1HorizonPrefixPack N (x.path N):=by
  funext i
  exact (h i.val N i.isLt.le).symm
#print axioms asepJ1IntegerHorizonPos
#print axioms asepJ1HorizonFractionTime
#print axioms asepJ1HorizonPrefixPackMeasurable
#print axioms asepJ1HorizonPrefixPackContinuousAt
#print axioms asepJ1ConsistentFinitePack
end
end ASEPTwoPin
