import ScottWeakCutoffLaplacian

namespace ScottFourier
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology BigOperators NNReal

variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable {κ:Type*} [Fintype κ]

/-- Uncut physical local graph and mass scale. The cutoffs, inner/outer graph
memberships, spectator identities, positive unshifted equation and scaled
nuclear potential conditions are explicit. The cutoff equation and its
uniform force estimate are consequences. -/
structure LocalPhysicalForceWitness (G T A W:Space→V)(K M:ℝ) : Prop where
  witness : ∃ (U TU Ta A0 W0:Space→V)(seq:ℕ→Space→V)(P:Fin 3→Space→V)
      (a b:Space→ℝ)(C Da Db L:ℝ)(z:κ→ℝ)(c:κ→Space),
    TagCutoff a Da ∧ TagCutoff b Db ∧ 0≤C ∧ 0≤L ∧ NestedDerivativeCutoffs a b ∧
    (∀ x,|tagLaplacian b x|≤L) ∧ (∀ x,x∉ball (0:Space) 4→tagLaplacian b x=0) ∧
    TagGraphApprox U TU seq ∧
    TagGraphApprox (fun x=>a x • U x) Ta (fun n x=>a x • seq n x) ∧
    TagGraphApprox (fun x=>b x • U x) T (fun n x=>b x • seq n x) ∧
    TagGradientApprox P seq ∧
    (∀ j,0≤z j) ∧
    (∀ᵐ x ∂volume,TU x+A0 x+W0 x=tagNuclearPotential z c x • U x) ∧
    (∀ᵐ x ∂volume,0≤⟪U x,A0 x⟫_ℝ) ∧
    (∀ᵐ x ∂volume,0≤⟪U x,W0 x⟫_ℝ) ∧
    ((∑ j,z j)≤C ∨ ∀ x∈ball (0:Space) 4, |tagNuclearPotential z c x|≤C) ∧
    G=(fun x=>b x • U x) ∧
    (∀ᵐ x ∂volume,A x=b x • A0 x) ∧
    (∀ᵐ x ∂volume,W x=b x • W0 x) ∧
    tagLocalMass U≤M ∧ 1≤K ∧ tagUniformForceCoeff C Da Db L≤K

theorem actual_local_force_from_witness (G T A W:Space→V){K M:ℝ}
    (data:LocalPhysicalForceWitness (κ:=κ) G T A W K M) :
    ∃ F:Space→V, MemLp F 2 volume ∧
      (∀ᵐ x ∂volume,T x+A x+W x=F x) ∧
      (∫ x:Space,‖G x‖^2)≤K*M ∧ (∫ x:Space,‖F x‖^2)≤K*M :=by
  obtain ⟨U,TU,Ta,A0,W0,seq,P,a,b,C,Da,Db,L,z,c,ha,hb,hC,hL,hn,hLb,hLs,
    h,hoa,hob,hP,hz,hEq,hApos,hWpos,hCoulomb,hG,hAb,hWb,hM,hK,hCoeff⟩:=data.witness
  have hM0:0≤M:=(tagLocalMass_nonneg U).trans hM
  obtain ⟨hMass,hFL,hForce⟩:=actual_uniform_inner_force U TU Ta T A0 W0 seq P a b ha hb hC hL hn hLb hLs
    h hoa hob hP z c hz hEq hApos hWpos hCoulomb
  have hEquation:=actual_inner_force_equation U TU T A0 W0 A W seq P b (tagNuclearPotential z c) hb hL hLb
    h hob hP hEq hAb hWb
  refine ⟨physicalInnerForce U b (tagNuclearPotential z c) P,hFL,hEquation,?_,?_⟩
  · rw [hG]
    exact hMass.trans (hM.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hK) hM0]))
  · exact hForce.trans ((mul_le_mul_of_nonneg_right hCoeff (tagLocalMass_nonneg U)).trans
      (mul_le_mul_of_nonneg_left hM (by linarith)))

end
end ScottFourier
#print axioms ScottFourier.actual_local_force_from_witness
