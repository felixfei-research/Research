import ASEP1DWeakL1ClipRecovery
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1200000
theorem jointWeakL1ThreeHilbertSubsequence {α H G I:Type*} [MeasurableSpace α]
    (μ:Measure α) [IsProbabilityMeasure μ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup I] [InnerProductSpace ℝ I] [CompleteSpace I]
    (U:ℕ→Lp ℝ 2 μ) (X:ℕ→H) (Y:ℕ→G) (Z:ℕ→I)
    (K A B C:ℝ) (hK:0≤K) (hA:0≤A) (hB:0≤B) (hC:0≤C)
    (hU:∀n,(∫x,|U n x|^(3/2:ℝ)∂μ)≤K)
    (hX:∀n,‖X n‖≤A) (hY:∀n,‖Y n‖≤B) (hZ:∀n,‖Z n‖≤C):
    ∃d:Lp ℝ 1 μ,∃x:H,∃y:G,∃z:I,∃φ:ℕ→ℕ,StrictMono φ∧
      (∀f:α→ℝ,Measurable f→∀F:ℝ,(∀a,|f a|≤F)→ Tendsto (fun n=>∫a,f a*U (φ n) a∂μ) atTop (𝓝 (∫a,f a*d a∂μ)))∧
      (∀v,Tendsto (fun n=>inner ℝ v (X (φ n))) atTop (𝓝 (inner ℝ v x)))∧
      (∀v,Tendsto (fun n=>inner ℝ v (Y (φ n))) atTop (𝓝 (inner ℝ v y)))∧
      (∀v,Tendsto (fun n=>inner ℝ v (Z (φ n))) atTop (𝓝 (inner ℝ v z))):=by
  obtain ⟨d,ψ,hψ,hd⟩:=L2_uniform_rpow_weakL1_subsequence μ U K hK hU
  obtain ⟨x,φ₁,h₁,hxB,hx⟩:=realHilbert_boundedWeakSubsequence (X ∘ ψ) A hA (fun n=>hX _)
  obtain ⟨y,φ₂,h₂,hyB,hy⟩:=realHilbert_boundedWeakSubsequence (Y ∘ ψ ∘ φ₁) B hB (fun n=>hY _)
  obtain ⟨z,φ₃,h₃,hzB,hz⟩:=realHilbert_boundedWeakSubsequence (Z ∘ ψ ∘ φ₁ ∘ φ₂) C hC (fun n=>hZ _)
  refine ⟨d,x,y,z,ψ ∘ φ₁ ∘ φ₂ ∘ φ₃,hψ.comp (h₁.comp (h₂.comp h₃)),?_,?_,?_,hz⟩
  · intro f hf F hF
    exact (hd f hf F hF).comp ((h₁.comp (h₂.comp h₃)).tendsto_atTop)
  · intro v
    exact (hx v).comp ((h₂.comp h₃).tendsto_atTop)
  · intro v
    exact (hy v).comp h₃.tendsto_atTop
#print axioms jointWeakL1ThreeHilbertSubsequence
end
end ASEP1D
