import ASEPGenericBrownianInfiniteCharacteristic
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
def asepJ1CadlagGrid (n:ℕ)(x:ASEPJ1CadlagPath)(i:Fin (2^n+1)×Fin 2):ℝ:=
  x.val.eval i.2 (asepDyadicNode n i.1.val (Nat.le_of_lt_succ i.1.isLt))
theorem asepJ1CadlagGridMeasurable (n:ℕ):Measurable (asepJ1CadlagGrid n):=
  measurable_pi_lambda _ (fun i=>asepJ1CadlagEvalMeasurable i.2 _)
theorem asepJ1CadlagLawExtByGrid (μ ν:ProbabilityMeasure ASEPJ1CadlagPath)
    (H:∀n,Measure.map (asepJ1CadlagGrid n) (μ:Measure ASEPJ1CadlagPath)=Measure.map (asepJ1CadlagGrid n) (ν:Measure ASEPJ1CadlagPath)):
    μ=ν:=by
  have h:Tendsto (fun _:ℕ=>μ) atTop (𝓝 ν):=by
    apply asepGenericProbabilityWeakFromBL
    intro f L hL B hB hf
    obtain ⟨g,hg,hgB,hEq⟩:=asepGenericBoundedLipschitzSubtypeExtension {x|asepJ1Cadlag x}
      ⟨asepJ1ContinuousPath (0:ASEPBrownianVectorPath),asepJ1ContinuousPathCadlag _⟩ f L hL B hB hf
    have hlim(σ:ProbabilityMeasure ASEPJ1CadlagPath):
        Tendsto (fun n:ℕ=>∫x,g (asepJ1FloorStep n x.val) ∂(σ:Measure ASEPJ1CadlagPath)) atTop
          (𝓝 (∫x,f x ∂(σ:Measure ASEPJ1CadlagPath))):=by
      apply tendsto_integral_of_dominated_convergence (fun _=>B)
      · intro n;exact hg.continuous.measurable.comp (asepJ1FloorStepMeasurable _ (fun k t=>asepJ1CadlagEvalMeasurable k t) n) |>.aestronglyMeasurable
      · exact integrable_const B
      · intro n;exact Eventually.of_forall fun x=>by simpa [Real.norm_eq_abs] using hgB (asepJ1FloorStep n x.val)
      · exact Eventually.of_forall fun x=>by rw [←hEq x];exact hg.continuous.continuousAt.tendsto.comp (asepJ1CadlagDyadicStepLimit x)
    have heq(n:ℕ):(∫x,g (asepJ1FloorStep n x.val) ∂(μ:Measure ASEPJ1CadlagPath))=
        ∫x,g (asepJ1FloorStep n x.val) ∂(ν:Measure ASEPJ1CadlagPath):=by
      have hme:Measurable (fun z:Fin (2^n+1)×Fin 2→ℝ=>g (asepJ1FiniteGridMap n z)):=
        hg.continuous.measurable.comp (asepJ1FiniteGridMapLipschitz n).continuous.measurable
      have hmap(σ:ProbabilityMeasure ASEPJ1CadlagPath):
        (∫x,g (asepJ1FloorStep n x.val) ∂(σ:Measure ASEPJ1CadlagPath))=
        ∫x,g (asepJ1FiniteGridMap n x) ∂Measure.map (asepJ1CadlagGrid n) (σ:Measure ASEPJ1CadlagPath):=
        (integral_map (asepJ1CadlagGridMeasurable n).aemeasurable hme.aestronglyMeasurable).symm
      rw [hmap μ,hmap ν,H n]
    have hμ:=hlim μ
    simp_rw [heq] at hμ
    rw [tendsto_nhds_unique hμ (hlim ν)]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique tendsto_const_nhds h
#print axioms asepJ1CadlagGridMeasurable
#print axioms asepJ1CadlagLawExtByGrid
end
end ASEPTwoPin
