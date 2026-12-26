import LondonActualTensorNeutralCoulombReadout
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 25000000
set_option linter.unusedSectionVars false
universe v w
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

/-- Finite physical Dirichlet-neutral Coulomb lower bound at the true
isotropic London C6 coefficient. All site/mode counts are quantified
after the common local response thresholds. The whole untruncated
neutral Coulomb energy is used, and a positive fraction of free
energy may be reserved. The explicitly identified Fourier input
and actual local spectral-family hypotheses remain visible. -/
theorem actual_london_finite_physical_C6_lower (hDim:Module.finrank ℝ E=3)
    (b:OrthonormalBasis (Fin 3) ℝ E)(e₀:E)(he₀:‖e₀‖=1)(ε:ℝ)(hε:0<ε):
    ∃L₀ β:ℝ,0<L₀ ∧ 0<β ∧
      ∀(S:Type v) [Fintype S] [DecidableEq S],∀(I:S→Type w) [∀s,Fintype (I s)] [∀s,DecidableEq (I s)],
      ∀(y:S→E)(s:S→ℝ)(ζ:E→ℝ){A R g α θ:ℝ},
      (0≤A)→(1≤R)→(∀i,R≤s i)→(0<g)→(0<α)→
      (∀i j,i≠j→s i≤dist (y i) (y j))→
      (∀i,L₀≤A*Real.log (s i))→
      (∀i j,i≠j→A*Real.log (s i)≤dist (y i) (y j)/10)→
      (∀z,1≤‖z‖→ζ z=0)→Integrable (fun x=>(ζ x)^2) μ→
      LondonPhysicalDipoleInputs μ (fun x k=>⟪b k,x⟫_ℝ) ζ y s→
      ∀(u:(s:S)→Option (I s)→LondonAtomicH1Graph μ),
      (∀i j,u i j∈londonAtomicDirichlet μ (A*Real.log (s i)))→
      (∀i:S,∀T:E≃ₗᵢ[ℝ] E,londonAtomicRotateGraph μ T (u i none)=u i none)→
      (∀s i,londonAtomicReflection μ (u s (some i))=u s (some i) ∨ londonAtomicReflection μ (u s (some i))= -(u s (some i)))→
      (∀s,londonWeightedSecondMoment μ (fun x:E=>(u s none).1 x-(londonAtomicGroundL2 μ hDim) x)≤β)→
      ∀(a:(s:S)→I s→ℝ),(∀s i,g≤a s i)→(∀s i,g≤α*a s i)→
      (∀s i j,⟪(u s i).1,(u s j).1⟫_ℝ=if i=j then 1 else 0)→
      ∀(W:S→E→ℝ),∀hW:∀s,Measurable (W s),∀d:S→ℝ,∀hd:∀s,0≤d s,
      (∀s,d s≤β)→∀hWB:∀s x,0≤W s x ∧ W s x≤d s,
      ∀e:S→ℝ,(∀s,|e s|≤β)→
      (∀s i j,londonNeutralBilinear μ (W s) (hW s) (hd s) (hWB s) (u s i) (u s j)-
        e s*⟪(u s i).1,(u s j).1⟫_ℝ=if i=j then i.elim 0 (a s) else 0)→
      let C:=256*Real.pi*(∫x,(ζ x)^2 ∂μ)
      let κ:=12*C*A^2/R^2
      let η:=42*C*A^2/(g*R^2)
      let M:=165888*A^3
      let r:=768*M*R^(-7/2:ℝ)
      let C6:=londonActualCanonicalC6 μ hDim b e₀ he₀
      let W6:=londonWeight (fun i j=>dist (y i) (y j))
      (1+((κ+r)/(2*g))^2)*α≤1-η-7*r/g-θ →
      ∀v:LondonTensorH I,
      -‖v‖^2*W6*(((1+ε)*(C6+ε)+(1+ε⁻¹)*M^2/(2*g*R))/α)≤
        (1-θ)*londonTensorFreeEnergy I a v+
        londonTensorPhysicalCoulombEnergy μ I (fun s t=>(u s t).1) y v:=by
  obtain ⟨L₀,β,hL₀,hβ,hResponse⟩:=actual_london_uniform_dependent_dipole_trace μ hDim b e₀ he₀ ε hε
  refine ⟨L₀,β,hL₀,hβ,?_⟩
  intro S _ _ I _ _ y s ζ A R g α θ hA hR hS hg hα hSep hEll hSmall hζ hInt hAnalytic u hSupp hRot hParity hMoment a hGap ha hOrtho W hW d hd hdβ hWB e he hDiag C κ η M r C6 W6 hBudget v
  let ell:=fun i=>A*Real.log (s i)
  have hE:∀i,0<ell i:=fun i=>hL₀.trans_le (hEll i)
  have hDist(i j:S)(h:i≠j):0<dist (y i) (y j):=(zero_lt_one.trans_le hR).trans_le ((hS i).trans (hSep i j h))
  have hEven(i:S):londonAtomicReflection μ (u i none)=u i none:=hRot i (LinearIsometryEquiv.neg ℝ)
  have ha0(i:S)(j:I i):0≤a i j:=hg.le.trans (hGap i j)
  have hT:=hResponse S I y ell hEll hE hDist u hSupp hEven hParity hMoment a (fun i j=>hg.trans_le (hGap i j))
    hOrtho W hW d hd hdβ hWB e he hDiag
  have hW6: (∑i:S,∑j:S,if i=j then (0:ℝ) else (dist (y i) (y j)^6)⁻¹)=2*W6:=by
    unfold W6 londonWeight orderedPairWeight
    rw [←mul_assoc]
    norm_num
    apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro j _
    by_cases h:i=j
    · subst j;simp
    · simp [h]
  dsimp only at hT
  rw [hW6] at hT
  let B:=(C6+ε)*(2*W6)
  have hLower:=actual_london_finite_physical_coulomb_lower μ I hDim b ζ y s
    (B:=B) hA hR hS hg hSep hζ hInt hAnalytic u hOrtho hRot (fun i=>hSupp i none) hSmall a ha0 hGap ha hα hε v hT hBudget
  have hRead:=actual_london_tensor_neutral_coulomb_readout μ I b u hOrtho y s hA hR hS hSep hSmall hSupp v
  rw [add_assoc,←hRead] at hLower
  have hCoeff: -‖v‖^2*W6*(((1+ε)*(C6+ε)+(1+ε⁻¹)*M^2/(2*g*R))/α)=
      -‖v‖^2*(((1+ε)*B+(1+ε⁻¹)*(2*M^2/R*W6)/(2*g))/(2*α)):=by
    unfold B
    ring
  rw [hCoeff]
  exact hLower

#print axioms actual_london_finite_physical_C6_lower
end
end LondonLower
