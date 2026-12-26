import LondonActualUnifiedDependentGalerkin
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 28000000
set_option linter.unusedSectionVars false
universe v w
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

/-- The actual finite physical London C6 lower bound now applies to a
spectral family containing any prescribed collection of local graph
vectors. No local eigenbasis, orbital convergence, parity, energy gap
or local diagonalization is assumed. Quantifiers are uniform in all
finite sites and all finite lists. Fourier and product-core density
remain separate, explicitly not claimed. -/
theorem actual_london_physical_C6_arbitrary_local_span (hDim:Module.finrank ℝ E=3)
    (b:OrthonormalBasis (Fin 3) ℝ E)(e₀:E)(he₀:‖e₀‖=1)(ε:ℝ)(hε:0<ε):
    ∃g:ℝ,0<g ∧ ∀C₀:ℝ,0≤C₀→∃L₀:ℝ,0<L₀ ∧
      ∀(S:Type v)[Fintype S][DecidableEq S],∀(J:S→Type w)[∀s,Fintype (J s)],
      ∀(y:S→E)(s:S→ℝ)(ζ:E→ℝ){A R α θ:ℝ},
      (0≤A)→(1≤R)→(∀i,R≤s i)→(1/2≤α)→
      (∀i j,i≠j→s i≤dist (y i) (y j))→
      (∀i,L₀≤A*Real.log (s i))→
      (∀i j,i≠j→A*Real.log (s i)≤dist (y i) (y j)/10)→
      (∀z,1≤‖z‖→ζ z=0)→Integrable (fun x=>(ζ x)^2) μ→
      LondonPhysicalDipoleInputs μ (fun x k=>⟪b k,x⟫_ℝ) ζ y s→
      ∀(W:S→E→ℝ),∀hW:∀i,Measurable (W i),
      ∀hB:∀i x,0≤W i x ∧ W i x≤C₀/(A*Real.log (s i))^2,
      (∀i x,‖x‖≤(A*Real.log (s i))/2→W i x=0)→
      (∀i (T:E≃ₗᵢ[ℝ] E) x,W i (T x)=W i x)→
      ∀(f:(i:S)→J i→LondonAtomicH1Graph μ),(∀i j,f i j∈londonAtomicDirichlet μ (A*Real.log (s i)))→
      let C:=256*Real.pi*(∫x,(ζ x)^2 ∂μ)
      let κ:=12*C*A^2/R^2
      let η:=42*C*A^2/(g*R^2)
      let M:=165888*A^3
      let r:=768*M*R^(-7/2:ℝ)
      let C6:=londonActualCanonicalC6 μ hDim b e₀ he₀
      let W6:=londonWeight (fun i j=>dist (y i) (y j))
      (1+((κ+r)/(2*g))^2)*α≤1-η-7*r/g-θ →
      ∃(nE nO:S→ℕ)(u:(i:S)→Option (Fin (nE i) ⊕ Fin (nO i))→LondonAtomicH1Graph μ)
        (a:(i:S)→Fin (nE i) ⊕ Fin (nO i)→ℝ),
      (∀i j,∃c:Option (Fin (nE i) ⊕ Fin (nO i))→ℝ,f i j=∑k,c k•u i k) ∧
      (∀i j,u i j∈londonAtomicDirichlet μ (A*Real.log (s i))) ∧
      (∀i, londonNeutralShellEnergy μ (W i) (u i none)=londonNeutralDirichletInf μ (W i) (A*Real.log (s i))) ∧
      (∀i j k,⟪(u i j).1,(u i k).1⟫_ℝ=if j=k then 1 else 0) ∧
      (∀i j k,londonNeutralBilinear μ (W i) (hW i) ((hB i 0).1.trans (hB i 0).2) (hB i) (u i j) (u i k)-
        londonNeutralDirichletInf μ (W i) (A*Real.log (s i))*⟪(u i j).1,(u i k).1⟫_ℝ=if j=k then j.elim 0 (a i) else 0) ∧
      (∀v:LondonTensorH (fun i=>Fin (nE i) ⊕ Fin (nO i)),
      -‖v‖^2*W6*(((1+ε)*(C6+ε)+(1+ε⁻¹)*M^2/(2*g*R))/α)≤
        (1-θ)*londonTensorFreeEnergy (fun i=>Fin (nE i) ⊕ Fin (nO i)) a v+
        londonTensorPhysicalCoulombEnergy μ (fun i=>Fin (nE i) ⊕ Fin (nO i)) (fun i t=>(u i t).1) y v):=by
  obtain ⟨γ,hγ,hG⟩:=actual_london_unified_dependent_galerkin μ hDim b
  obtain ⟨L₁,β,hL₁,hβ,hLower⟩:=actual_london_finite_physical_C6_lower μ hDim b e₀ he₀ ε hε
  refine ⟨γ/2,by positivity,?_⟩
  intro C₀ hC₀
  obtain ⟨L₂,hL₂,hF⟩:=hG C₀ hC₀ β hβ
  refine ⟨max L₁ L₂,hL₁.trans_le (le_max_left _ _),?_⟩
  intro S _ _ J _ y s ζ A R α θ hA hR hS hα hSep hEll hSmall hζ hInt hAnal W hW hB hSupp hRot f hf C κ η M r C6 W6 hBudget
  let L:=fun i:S=>A*Real.log (s i)
  obtain ⟨nE,nO,u,a,hU,hURot,hParity,hGap,hEnergy,hE,hShell,hMoment,hOrtho,hDiag,hSpan⟩:=
    hF S J L (fun i=>(le_max_right _ _).trans (hEll i)) W hW hB hSupp hRot f hf
  let I:=fun i:S=>Fin (nE i) ⊕ Fin (nO i)
  let g:=γ/2
  let d:=fun i:S=>C₀/(L i)^2
  have hg:0<g:=by unfold g;positivity
  have hα0:0<α:=(by norm_num:0<(1/2:ℝ)).trans_le hα
  have hda:∀i,0≤d i:=fun i=>(hB i 0).1.trans (hB i 0).2
  let e:=fun i=>londonNeutralDirichletInf μ (W i) (L i)
  have hg1(i:S)(j:I i):g≤a i j:=(show g≤γ by unfold g;linarith only [hγ]).trans (hGap i j)
  have hg2(i:S)(j:I i):g≤α*a i j:=by
    have h:=mul_le_mul hα (hGap i j) hγ.le hα0.le
    exact (show g=(1/2:ℝ)*γ by unfold g;ring) ▸ h
  refine ⟨nE,nO,u,a,hSpan,hU,hEnergy,hOrtho,hDiag,?_⟩
  intro v
  exact hLower S I y s ζ hA hR hS hg hα0 hSep (fun i=>(le_max_left _ _).trans (hEll i)) hSmall hζ hInt hAnal
    u hU hURot hParity (fun i=>(hMoment i).le) a hg1 hg2 hOrtho W hW d hda (fun i=>(hShell i).le) hB e
    (fun i=>(hE i).le) hDiag hBudget v
#print axioms actual_london_physical_C6_arbitrary_local_span
end
end LondonLower
