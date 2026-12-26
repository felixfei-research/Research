import LondonActualUnifiedLocalGalerkin
import LondonActualFinitePhysicalC6Lower
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 28000000
set_option linter.unusedSectionVars false
universe v w
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

/-- Uniform, simultaneous local spectral family construction at arbitrarily
many neutral sites. Each chosen family contains any prescribed finite list
of actual local graph vectors. The lower bound's local spectral parameters
are supplied by actual radial-shell Dirichlet variational theory. -/
theorem actual_london_unified_dependent_galerkin (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis (Fin 3) ℝ E):
    ∃γ:ℝ,0<γ ∧ ∀C:ℝ,0≤C→∀ε:ℝ,0<ε→
      ∃L0:ℝ,0<L0 ∧ ∀(S:Type v)[Fintype S],∀(J:S→Type w)[∀s,Fintype (J s)],
        ∀(L:S→ℝ),(∀s,L0≤L s)→∀(W:S→E→ℝ),∀hW:∀s,Measurable (W s),
        ∀hB:∀s x,0≤W s x ∧ W s x≤C/(L s)^2,
        (∀s x,‖x‖≤L s/2→W s x=0)→
        (∀s (A:E≃ₗᵢ[ℝ] E)(x:E),W s (A x)=W s x)→
        ∀(f:(s:S)→J s→LondonAtomicH1Graph μ),(∀s j,f s j∈londonAtomicDirichlet μ (L s))→
        ∃(nE nO:S→ℕ)(u:(s:S)→Option (Fin (nE s) ⊕ Fin (nO s))→LondonAtomicH1Graph μ)
          (a:(s:S)→Fin (nE s) ⊕ Fin (nO s)→ℝ),
          (∀s i,u s i∈londonAtomicDirichlet μ (L s)) ∧
          (∀s (T:E≃ₗᵢ[ℝ] E),londonAtomicRotateGraph μ T (u s none)=u s none) ∧
          (∀s i,londonAtomicReflection μ (u s (some i))=u s (some i) ∨ londonAtomicReflection μ (u s (some i))= -(u s (some i))) ∧
          (∀s i,γ≤a s i) ∧
          (∀s,londonNeutralShellEnergy μ (W s) (u s none)=londonNeutralDirichletInf μ (W s) (L s)) ∧
          (∀s,|londonNeutralDirichletInf μ (W s) (L s)|<ε) ∧ (∀s,C/(L s)^2<ε) ∧
          (∀s,londonWeightedSecondMoment μ (fun x:E=>(u s none).1 x-(londonAtomicGroundL2 μ hDim) x)<ε) ∧
          (∀s i j,⟪(u s i).1,(u s j).1⟫_ℝ=if i=j then 1 else 0) ∧
          (∀s i j,londonNeutralBilinear μ (W s) (hW s) ((hB s 0).1.trans (hB s 0).2) (hB s) (u s i) (u s j)-
            londonNeutralDirichletInf μ (W s) (L s)*⟪(u s i).1,(u s j).1⟫_ℝ=if i=j then i.elim 0 (a s) else 0) ∧
          (∀s j,∃c:Option (Fin (nE s) ⊕ Fin (nO s))→ℝ,f s j=∑i,c i•u s i):=by
  classical
  obtain ⟨γ,hγ,hG⟩:=actual_london_unified_local_galerkin μ hDim b
  refine ⟨γ,hγ,?_⟩
  intro C hC ε hε
  obtain ⟨L0,hL0,hF⟩:=hG C hC ε hε
  refine ⟨L0,hL0,?_⟩
  intro S _ J _ L hL W hW hB hS hR f hf
  have H(s:S):=hF (L s) (hL s) (W s) (hW s) (hB s) (hS s) (hR s) (J s) (f s) (hf s)
  choose nE nO u a hU hRot hPar hGap hEnergy hE hShell hMoment hOrtho hDiag hSpan using H
  exact ⟨nE,nO,u,a,hU,hRot,hPar,hGap,hEnergy,hE,hShell,hMoment,hOrtho,hDiag,hSpan⟩
#print axioms actual_london_unified_dependent_galerkin
end
end LondonLower
