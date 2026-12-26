import LondonActualC6FormInverse
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I]
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- One actual near-optimal compact odd/odd trial gives a uniform
family over every physical separation orientation by a true
orthogonal change of variables. All supports, physical L² norms,
form values and source readouts are transported exactly; the
variational upper bound at every orientation follows by rotating
back. Only the identified complete form-space/core embedding
inputs at a single orientation are used. -/
theorem actual_london_c6_uniform_compact_odd_trials (hDim:Module.finrank ℝ E=3)
    (b:OrthonormalBasis I ℝ E)(e:E)(he:‖e‖=1)
    (J:H→L[ℝ] Lp ℝ 2 (μ.prod μ))(embed:LondonCompactOddPair E→H)
    (hDense:DenseRange embed)
    (hForm:∀ψ,‖embed ψ‖^2=londonPairAtomicForm μ b ψ.wave)
    (hEmbed:∀ψ,J (embed ψ)=londonCorePairLp μ hDim b ψ):
    let C6:=londonC6FormCoefficient μ hDim e he J
    (∀(v:E),‖v‖=1→∀ψ:LondonCompactOddPair E,
       2*(∫p:E×E,londonC6Source μ v p*ψ.wave p.1 p.2 ∂μ.prod μ)-londonPairAtomicForm μ b ψ.wave≤C6) ∧
    ∀ε:ℝ,0<ε→∃L K:ℝ,0≤L ∧ 0≤K ∧ ∀v:E,‖v‖=1→∃ψ:LondonCompactOddPair E,
      ψ.radius=L ∧ (∫p:E×E,(ψ.wave p.1 p.2)^2 ∂μ.prod μ)=K ∧
      C6-ε≤2*(∫p:E×E,londonC6Source μ v p*ψ.wave p.1 p.2 ∂μ.prod μ)-londonPairAtomicForm μ b ψ.wave:=by
  intro C6
  obtain ⟨hUpper,hNear⟩:=actual_london_c6_compact_core_near_optimizer μ hDim b e he J embed hDense hForm hEmbed
  change (∀ψ:LondonCompactOddPair E,2*(∫p:E×E,londonC6Source μ e p*ψ.wave p.1 p.2 ∂μ.prod μ)-londonPairAtomicForm μ b ψ.wave≤C6) at hUpper
  change ∀ε:ℝ,0<ε→∃ψ:LondonCompactOddPair E,C6-ε≤2*(∫p:E×E,londonC6Source μ e p*ψ.wave p.1 p.2 ∂μ.prod μ)-londonPairAtomicForm μ b ψ.wave at hNear
  have hRotate:∀(v w:E),‖v‖=‖w‖→∀ψ:LondonCompactOddPair E,∃η:LondonCompactOddPair E,
      η.radius=ψ.radius ∧
      (∫p:E×E,(η.wave p.1 p.2)^2 ∂μ.prod μ)=(∫p:E×E,(ψ.wave p.1 p.2)^2 ∂μ.prod μ) ∧
      (2*(∫p:E×E,londonC6Source μ w p*η.wave p.1 p.2 ∂μ.prod μ)-londonPairAtomicForm μ b η.wave)=
      (2*(∫p:E×E,londonC6Source μ v p*ψ.wave p.1 p.2 ∂μ.prod μ)-londonPairAtomicForm μ b ψ.wave):=by
    intro v w hnorm ψ
    let u:E≃ₗᵢ[ℝ] E:=(Submodule.span ℝ {v-w})ᗮ.reflection
    have hU:u v=w:=Submodule.reflection_sub hnorm
    obtain ⟨hη,hL,hR,hSL,hSR,hNorm,hQ,hRead⟩:=actual_london_c6_pair_rotation μ b ψ.wave ψ.smooth ψ.oddLeft ψ.oddRight
      ψ.radius ψ.suppL ψ.suppR u v
    let η:LondonCompactOddPair E:={
      wave:=londonRotatePair u ψ.wave
      smooth:=hη
      oddLeft:=hL
      oddRight:=hR
      radius:=ψ.radius
      radius_nonneg:=ψ.radius_nonneg
      suppL:=hSL
      suppR:=hSR }
    refine ⟨η,rfl,hNorm,?_⟩
    change 2*(∫p:E×E,londonC6Source μ w p*londonRotatePair u ψ.wave p.1 p.2 ∂μ.prod μ)-
      londonPairAtomicForm μ b (londonRotatePair u ψ.wave)=_
    rw [←hU,hRead,hQ]
  refine ⟨?_,?_⟩
  · intro v hv ψ
    obtain ⟨η,_,_,H⟩:=hRotate v e (hv.trans he.symm) ψ
    rw [←H]
    exact hUpper η
  · intro ε hε
    obtain ⟨ψ,hψ⟩:=hNear ε hε
    let K:=∫p:E×E,(ψ.wave p.1 p.2)^2 ∂μ.prod μ
    refine ⟨ψ.radius,K,ψ.radius_nonneg,integral_nonneg (fun _=>sq_nonneg _),?_⟩
    intro v hv
    obtain ⟨η,hRadius,hNorm,hEq⟩:=hRotate e v (he.trans hv.symm) ψ
    exact ⟨η,hRadius,hNorm,hEq ▸ hψ⟩

#print axioms actual_london_c6_uniform_compact_odd_trials
end
end LondonLower
