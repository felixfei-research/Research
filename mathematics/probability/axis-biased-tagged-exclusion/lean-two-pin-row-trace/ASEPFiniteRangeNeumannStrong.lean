import ASEPFiniteRangeSymmetricCushion
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem asepNeumannIterateBound {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A:E→L[ℂ] E) (b:E) (n:ℕ):
    ‖(A: E→E)^[n] b‖≤‖A‖^n*‖b‖:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [Function.iterate_succ_apply']
    exact (A.le_opNorm _).trans (by
      rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left ih (norm_nonneg A)])

theorem asepNeumannSummable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (A:E→L[ℂ] E) (hA:‖A‖<1) (b:E):
    Summable (fun n:ℕ=>(A:E→E)^[n] b):=by
  apply Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg A) hA).mul_right ‖b‖)
  exact asepNeumannIterateBound A b

theorem asepNeumannFixedPoint {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (A:E→L[ℂ] E) (hA:‖A‖<1) (b:E):
    ∃x:E,x=b+A x:=by
  refine ⟨∑'n:ℕ,(A:E→E)^[n] b,?_⟩
  rw [A.map_tsum (asepNeumannSummable A hA b),tsum_eq_zero_add (asepNeumannSummable A hA b)]
  simp only [Function.iterate_zero_apply,Function.iterate_succ_apply']

theorem asepNeumannFixedPointUnique {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A:E→L[ℂ] E) (hA:‖A‖<1) (b x y:E) (hx:x=b+A x) (hy:y=b+A y):x=y:=by
  have he:x-y=A (x-y):=by rw [map_sub];nth_rw 1 [hx,hy];abel
  have H:‖x-y‖≤‖A‖*‖x-y‖:=(congrArg norm he).le.trans (A.le_opNorm _)
  have hz:‖x-y‖=0:=by
    by_contra h
    have hp:0<‖x-y‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
    linarith [mul_lt_mul_of_pos_right hA hp]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

theorem asepNeumannStrongFixedPointFamily {I E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (l:Filter I) [NeBot l] (A:I→E→L[ℂ] E) (A₀:E→L[ℂ] E)
    (b x:I→E) (b₀:E) (q:ℝ) (hq:q<1) (hA₀:‖A₀‖<1)
    (hA:∀ᶠi in l,‖A i‖≤q)
    (hx:∀ᶠi in l,x i=b i+A i (x i))
    (hb:Tendsto b l (𝓝 b₀))
    (hAx:∀y,Tendsto (fun i=>A i y) l (𝓝 (A₀ y))):
    ∃x₀:E,x₀=b₀+A₀ x₀∧Tendsto x l (𝓝 x₀):=by
  obtain ⟨x₀,hx₀⟩:=asepNeumannFixedPoint A₀ hA₀ b₀
  exact ⟨x₀,hx₀,asepUniformContractionFixedPointStrong l A A₀ b x b₀ x₀ q hq hA hx hx₀ hb (hAx x₀)⟩

#print axioms asepNeumannIterateBound
#print axioms asepNeumannSummable
#print axioms asepNeumannFixedPoint
#print axioms asepNeumannFixedPointUnique
#print axioms asepNeumannStrongFixedPointFamily
end
end ASEPTwoPin
