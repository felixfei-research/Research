import ASEPFiniteRangePhysicalInfiniteFCLT
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
def asepJ1NormalizeHorizonTime (T:NNReal)(n:ℕ)(h:T≤asepJ1IntegerHorizon n):ASEPBrownianInterval:=
  ⟨(T:ℝ)/(asepJ1IntegerHorizon n:ℝ),⟨by positivity,(div_le_iff₀ (by exact_mod_cast asepJ1IntegerHorizonPos n)).mpr (by simpa using (show (T:ℝ)≤(asepJ1IntegerHorizon n:ℝ) by exact_mod_cast h))⟩⟩
theorem asepJ1NormalizeHorizonTimeEval (T:NNReal)(n:ℕ)(h:T≤asepJ1IntegerHorizon n):
    asepJ1IntegerHorizon n*(asepJ1NormalizeHorizonTime T n h).val.toNNReal=T:=by
  apply NNReal.eq
  push_cast
  rw [Real.coe_toNNReal _ (asepJ1NormalizeHorizonTime T n h).property.1]
  change (asepJ1IntegerHorizon n:ℝ)*((T:ℝ)/(asepJ1IntegerHorizon n:ℝ))=_
  have hh:(asepJ1IntegerHorizon n:ℝ)≠0:=by exact_mod_cast (asepJ1IntegerHorizonPos n).ne'
  field_simp
theorem asepJ1NormalizeHorizonTimeUnique (T:NNReal)(n:ℕ)(h:T≤asepJ1IntegerHorizon n)(t:ASEPBrownianInterval)
    (H:asepJ1IntegerHorizon n*t.val.toNNReal=T):asepJ1NormalizeHorizonTime T n h=t:=by
  have hh:asepJ1IntegerHorizon n≠0:=(asepJ1IntegerHorizonPos n).ne'
  have he:asepJ1IntegerHorizon n*(asepJ1NormalizeHorizonTime T n h).val.toNNReal=asepJ1IntegerHorizon n*t.val.toNNReal:=by rw [asepJ1NormalizeHorizonTimeEval,H]
  have hnn:=mul_left_cancel₀ hh he
  apply Subtype.ext
  have hc:=congrArg ((↑):NNReal→ℝ) hnn
  simpa only [Real.coe_toNNReal _ (asepJ1NormalizeHorizonTime T n h).property.1,Real.coe_toNNReal _ t.property.1] using hc
theorem asepJ1NormalizeHorizonTimeRestrict (T:NNReal)(n m:ℕ)(h:n≤m)(hn:T≤asepJ1IntegerHorizon n)(hm:T≤asepJ1IntegerHorizon m):
    asepJ1PrefixTime (asepJ1HorizonFraction n m h) (asepJ1NormalizeHorizonTime T n hn)=asepJ1NormalizeHorizonTime T m hm:=by
  symm
  apply asepJ1NormalizeHorizonTimeUnique
  rw [asepJ1HorizonFractionTime,asepJ1NormalizeHorizonTimeEval]
theorem asepJ1IntegerHorizonMonotone:Monotone asepJ1IntegerHorizon:=by
  intro a b hab
  unfold asepJ1IntegerHorizon
  exact_mod_cast Nat.succ_le_succ hab
theorem asepJ1CeilHorizonBound (T:NNReal):T≤asepJ1IntegerHorizon ⌈(T:ℝ)⌉₊:=by
  have h: (T:ℝ)≤(⌈(T:ℝ)⌉₊:ℝ):=Nat.le_ceil _
  apply NNReal.coe_le_coe.mp
  unfold asepJ1IntegerHorizon
  push_cast
  linarith
def asepJ1InfiniteEval (x:ASEPJ1InfiniteCadlagPath)(k:Fin 2)(T:NNReal):ℝ:=
  (x.val.path ⌈(T:ℝ)⌉₊).val.eval k (asepJ1NormalizeHorizonTime T _ (asepJ1CeilHorizonBound T))
theorem asepJ1InfiniteEvalHorizonComparison (x:ASEPJ1InfiniteCadlagPath)(k:Fin 2)(T:NNReal)(n m:ℕ)(h:n≤m)
    (hn:T≤asepJ1IntegerHorizon n)(hm:T≤asepJ1IntegerHorizon m):
    (x.val.path n).val.eval k (asepJ1NormalizeHorizonTime T n hn)=(x.val.path m).val.eval k (asepJ1NormalizeHorizonTime T m hm):=by
  have he:=congrArg (fun y:ASEPJ1CadlagPath=>y.val.eval k (asepJ1NormalizeHorizonTime T n hn)) (x.property n m h)
  change (x.val.path m).val.eval k (asepJ1PrefixTime (asepJ1HorizonFraction n m h) (asepJ1NormalizeHorizonTime T n hn))=_ at he
  rw [asepJ1NormalizeHorizonTimeRestrict T n m h hn hm] at he
  exact he.symm
theorem asepJ1InfiniteEvalAtHorizon (x:ASEPJ1InfiniteCadlagPath)(k:Fin 2)(T:NNReal)(n:ℕ)(h:T≤asepJ1IntegerHorizon n):
    asepJ1InfiniteEval x k T=(x.val.path n).val.eval k (asepJ1NormalizeHorizonTime T n h):=by
  unfold asepJ1InfiniteEval
  let m:=max n ⌈(T:ℝ)⌉₊
  have h1:n≤m:=le_max_left _ _
  have h2:⌈(T:ℝ)⌉₊≤m:=le_max_right _ _
  have hm:T≤asepJ1IntegerHorizon m:=h.trans (asepJ1IntegerHorizonMonotone h1)
  rw [asepJ1InfiniteEvalHorizonComparison x k T _ m h2 _ hm,asepJ1InfiniteEvalHorizonComparison x k T n m h1 h hm]
theorem asepJ1InfiniteEvalHorizon (x:ASEPJ1InfiniteCadlagPath)(k:Fin 2)(n:ℕ)(t:ASEPBrownianInterval):
    asepJ1InfiniteEval x k (asepJ1IntegerHorizon n*t.val.toNNReal)=(x.val.path n).val.eval k t:=by
  have h:t.val.toNNReal≤1:=by
    apply NNReal.coe_le_coe.mp
    rw [Real.coe_toNNReal _ t.property.1]
    exact t.property.2
  have hh:asepJ1IntegerHorizon n*t.val.toNNReal≤asepJ1IntegerHorizon n:=by simpa using mul_le_mul_left' h (asepJ1IntegerHorizon n)
  rw [asepJ1InfiniteEvalAtHorizon x k _ n hh,asepJ1NormalizeHorizonTimeUnique _ n hh t rfl]
theorem asepJ1InfiniteEvalInjective:Function.Injective (fun x:ASEPJ1InfiniteCadlagPath=>asepJ1InfiniteEval x):=by
  intro x y h
  change asepJ1InfiniteEval x=asepJ1InfiniteEval y at h
  apply Subtype.ext
  cases hx:x.val with
  | mk X => cases hy:y.val with
    | mk Y =>
      congr 1
      funext n
      apply Subtype.ext
      apply asepJ1PathExt
      intro k t
      have h1:=asepJ1InfiniteEvalHorizon x k n t
      have h2:=asepJ1InfiniteEvalHorizon y k n t
      rw [h,hx] at h1
      rw [hy] at h2
      exact h1.symm.trans h2
theorem asepJ1InfiniteEvalMeasurable (k:Fin 2)(T:NNReal):Measurable (fun x:ASEPJ1InfiniteCadlagPath=>asepJ1InfiniteEval x k T):=
  (asepJ1CadlagEvalMeasurable k _).comp ((asepJ1HorizonCoordinateLipschitz _).continuous.measurable.comp measurable_subtype_coe)
#print axioms asepJ1NormalizeHorizonTimeEval
#print axioms asepJ1NormalizeHorizonTimeUnique
#print axioms asepJ1NormalizeHorizonTimeRestrict
#print axioms asepJ1CeilHorizonBound
#print axioms asepJ1InfiniteEvalAtHorizon
#print axioms asepJ1InfiniteEvalHorizon
#print axioms asepJ1InfiniteEvalInjective
#print axioms asepJ1InfiniteEvalMeasurable
end
end ASEPTwoPin
