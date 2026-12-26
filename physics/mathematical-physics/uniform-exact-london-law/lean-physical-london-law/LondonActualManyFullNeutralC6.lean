import LondonActualManyDirichletSupport
import LondonActualManyTensorSpanBasis
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

/-- The real-space sharp C6 lower bound holds throughout the actual
many-body localized neutral Dirichlet covariant H¹ graph, for arbitrary
finite site count and centers. No supplied Galerkin family, finite-rank
wavefunction, tensor density, Coulomb cutoff, or form readout remains
in the conclusion. The external scalar parameter budget is unchanged.
The intersite Coulomb orientation is the literal one in
londonPhysicalCoulombPotential (see the neutral decomposition). -/
theorem actual_london_real_space_C6_full_neutral_graph (hDim:Module.finrank ℝ E=3)
    (hVolume:μ.real (ball (0:E) 1)=4*Real.pi/3)
    (b:OrthonormalBasis (Fin 3) ℝ E)(e₀:E)(he₀:‖e₀‖=1)(ε:ℝ)(hε:0<ε):
    ∃g:ℝ,0<g ∧ ∀C₀:ℝ,0≤C₀→∃L₀:ℝ,0<L₀ ∧
      ∀(S:Type v)[Fintype S][DecidableEq S],
      ∀(y:S→E)(s:S→ℝ)(ζ:E→ℝ){A R α θ:ℝ},
      (0≤A)→(1≤R)→(∀i,R≤s i)→(1/2≤α)→
      (∀i j,i≠j→s i≤dist (y i) (y j))→
      (∀i,L₀≤A*Real.log (s i))→
      (∀i j,i≠j→A*Real.log (s i)≤dist (y i) (y j)/10)→
      ContDiff ℝ 2 ζ→(∫x,ζ x ∂μ)=1→(∀z,0≤ζ z)→
      (∀z:E,1/2≤‖z‖→ζ z=0)→(∀z w:E,‖z‖=‖w‖→ζ z=ζ w)→
      ∀(W:S→E→ℝ),∀hW:∀i,Measurable (W i),
      ∀hB:∀i x,0≤W i x ∧ W i x≤C₀/(A*Real.log (s i))^2,
      (∀i x,‖x‖≤(A*Real.log (s i))/2→W i x=0)→
      (∀i (T:E≃ₗᵢ[ℝ] E) x,W i (T x)=W i x)→
      let C:=256*Real.pi*(∫x,(ζ x)^2 ∂μ)
      let κ:=12*C*A^2/R^2
      let η:=42*C*A^2/(g*R^2)
      let M:=165888*A^3
      let r:=768*M*R^(-7/2:ℝ)
      let C6:=londonActualCanonicalC6 μ hDim b e₀ he₀
      let W6:=londonWeight (fun i j=>dist (y i) (y j))
      let ℓ:=fun i=>A*Real.log (s i)
      let d:=fun i=>C₀/(ℓ i)^2
      let e:=fun i=>londonNeutralDirichletInf μ (W i) (ℓ i)
      (1+((κ+r)/(2*g))^2)*α≤1-η-7*r/g-θ →
      ∀G:LondonManyCovariantGraph μ S,G∈londonManyDirichlet μ ℓ →
      -‖G.1‖^2*W6*(((1+ε)*(C6+ε)+(1+ε⁻¹)*M^2/(2*g*R))/α)≤
        (1-θ)*londonManyNeutralBilinear μ W hW d (fun i=>(hB i 0).1.trans (hB i 0).2) hB e G G+
        (1/2:ℝ)*(∑i:S,∑j:S,if i=j then 0 else
          ∫x:S→E,londonNeutralPairPotential (y j-y i) (x i) (x j)*(G.1 x)^2 ∂londonManyMeasure μ S):=by
  obtain ⟨g,hg,hFinite⟩:=actual_london_real_space_C6_arbitrary_local_span μ hDim hVolume b e₀ he₀ ε hε
  refine ⟨g,hg,?_⟩
  intro C₀ hC₀
  obtain ⟨L₀,hL₀,hL⟩:=hFinite C₀ hC₀
  refine ⟨L₀,hL₀,?_⟩
  intro S _ _ y s ζ A R α θ hA hR hS hα hSep hEll hSmall hζC hζM hζP hζS hζRad W hW hB hSupp hRot C κ η M r C6 W6 ℓ d e hBudget G hG
  let Y:=fun i:S=>-y i
  have hDist(i j:S):dist (Y i) (Y j)=dist (y i) (y j):=dist_neg_neg _ _
  have hSepY:∀i j,i≠j→s i≤dist (Y i) (Y j):=fun i j hij=>by rw [hDist];exact hSep i j hij
  have hSmallY:∀i j,i≠j→ℓ i≤dist (Y i) (Y j)/10:=fun i j hij=>by rw [hDist];exact hSmall i j hij
  have hPos:∀i j,i≠j→0<dist (Y i) (Y j):=fun i j hij=>(zero_lt_one.trans_le hR).trans_le ((hS i).trans (hSepY i j hij))
  have hd:∀i,0≤d i:=fun i=>(hB i 0).1.trans (hB i 0).2
  let B:=fun u:LondonManyCovariantGraph μ S=>londonManyNeutralBilinear μ W hW d hd hB e u u
  let V:=fun u:LondonManyCovariantGraph μ S=>londonManyNeutralCoulomb μ Y ℓ hPos hSmallY u.1
  let K:=(((1+ε)*(C6+ε)+(1+ε⁻¹)*M^2/(2*g*R))/α)
  let P:Set (LondonManyCovariantGraph μ S):={u|-‖u.1‖^2*W6*K≤(1-θ)*B u+V u}
  have hP:IsClosed P:=by
    apply isClosed_le
    · exact (((continuous_norm.comp continuous_fst).pow 2).neg.mul continuous_const).mul continuous_const
    · exact (continuous_const.mul (actual_london_many_neutral_diagonal_continuous μ W hW d hd hB e)).add
        ((actual_london_many_neutral_coulomb_continuous μ Y ℓ hPos hSmallY).comp continuous_fst)
  have hT:(londonManyTensorDirichletSpan μ ℓ:Set (LondonManyCovariantGraph μ S))⊆P:=by
    intro H hH
    obtain ⟨n,p,c,hLocal,hSum⟩:=actual_london_many_tensor_span_finite_list μ ℓ H hH
    obtain ⟨nE,nO,u,a,hSpan,hU,hE,hOrtho,hDiag,hLower⟩:=
      hL S (fun _=>Fin n) Y s ζ hA hR hS hα hSepY hEll hSmallY hζC hζM hζP hζS hζRad W hW hB hSupp hRot p hLocal hBudget
    let I:=fun i:S=>Fin (nE i) ⊕ Fin (nO i)
    obtain ⟨v,hv⟩:=actual_london_many_tensor_span_basis μ I p u c hSpan
    have hEq:H=londonManyFiniteTensorGraph μ I u v:=hSum.trans hv
    obtain ⟨hMass,hFree,hWave⟩:=actual_london_many_neutral_finite_readout μ I W hW d hd hB e u a hOrtho hDiag v
    have hCoul:=actual_london_many_finite_coulomb_readout μ I Y ℓ hPos hSmallY u hU v hWave
    change -‖H.1‖^2*W6*K≤(1-θ)*B H+V H
    rw [hEq]
    unfold B V
    rw [hMass,hFree,hCoul]
    have hW6:londonWeight (fun i j=>dist (Y i) (Y j))=W6:=by
      unfold W6
      exact congrArg londonWeight (funext (fun i=>funext (fun j=>hDist i j)))
    have H:=hLower v
    rw [hW6] at H
    exact H
  have hEx:=actual_london_many_dirichlet_tensor_exhaustion μ ℓ hG
  have H:G∈P:=closure_minimal hT hP hEx
  have hExt:=actual_london_many_dirichlet_zero_exterior μ ℓ G hG
  have hRead:=actual_london_many_neutral_coulomb_readout μ Y ℓ hPos hSmallY G.1 hExt
  change -‖G.1‖^2*W6*K≤(1-θ)*B G+V G at H
  unfold V at H
  rw [hRead] at H
  simp only [Y,neg_sub_neg] at H
  exact H

#print axioms actual_london_real_space_C6_full_neutral_graph
end
end LondonLower
