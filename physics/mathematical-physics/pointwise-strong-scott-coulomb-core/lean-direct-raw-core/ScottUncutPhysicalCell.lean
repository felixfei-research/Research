import ScottUncutGraphL1Bridge

namespace ScottFourier
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology BigOperators NNReal

variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable {κ:Type*} [Fintype κ]

/-- Physical uncut inputs for the local force. Only one uncut strong
graph is supplied, with the exact multiplication of its approximants by
the inner cutoff used for the tag L¹ approximation. The cutoff gradient
and Laplacian graph approximations are derived. -/
structure UncutPhysicalForceWitness (G T A W:Space→V)(seqTag:ℕ→Space→V)(K M:ℝ):Prop where
  witness : ∃ (U TU A0 W0:Space→V)(seq:ℕ→Space→V)
      (a b:Space→ℝ)(C Da Db La L:ℝ)(z:κ→ℝ)(c:κ→Space),
    TagCutoff a Da ∧ TagCutoff b Db ∧ 0≤C ∧ 0≤La ∧ 0≤L ∧ NestedDerivativeCutoffs a b ∧
    (∀ x,|tagLaplacian a x|≤La) ∧
    (∀ x,|tagLaplacian b x|≤L) ∧ (∀ x,x∉ball (0:Space) 4→tagLaplacian b x=0) ∧
    TagGraphApprox U TU seq ∧
    (∀ j,0≤z j) ∧
    (∀ᵐ x ∂volume,TU x+A0 x+W0 x=tagNuclearPotential z c x • U x) ∧
    (∀ᵐ x ∂volume,0≤⟪U x,A0 x⟫_ℝ) ∧
    (∀ᵐ x ∂volume,0≤⟪U x,W0 x⟫_ℝ) ∧
    ((∑ j,z j)≤C ∨ ∀ x∈ball (0:Space) 4, |tagNuclearPotential z c x|≤C) ∧
    G=(fun x=>b x • U x) ∧ seqTag=(fun n x=>b x • seq n x) ∧
    (∀ᵐ x ∂volume,A x=b x • A0 x) ∧
    (∀ᵐ x ∂volume,W x=b x • W0 x) ∧
    tagLocalMass U≤M ∧ 1≤K ∧ tagUniformForceCoeff C Da Db L≤K

theorem actual_local_witness_from_uncut_graph (G T A W:Space→V)
    (seqTag:ℕ→Space→V){K M:ℝ}(hTI:Integrable T)
    (hL1:Tendsto (fun n=>∫ x:Space,‖realNegLap (seqTag n) x-T x‖) atTop (𝓝 0))
    (d:UncutPhysicalForceWitness (κ:=κ) G T A W seqTag K M):
    LocalPhysicalForceWitness (κ:=κ) G T A W K M :=by
  obtain ⟨U,TU,A0,W0,seq,a,b,C,Da,Db,La,L,z,c,ha,hb,hC,hLa,hL,hn,hLaB,hLb,hLs,h,
    hz,hEq,hApos,hWpos,hCoulomb,hG,hSeq,hAb,hWb,hM,hK,hCoeff⟩:=d.witness
  obtain ⟨P,Ta,Tb,hP,hoa,hob,hTa,hTb,hEqb,hMass,hFL,hForce⟩:=
    actual_uniform_force_from_uncut_graph U TU A0 W0 seq a b ha hb hC hLa hL hn hLaB hLb hLs h
      z c hz hEq hApos hWpos hCoulomb
  rw [hSeq] at hL1
  have hT:=actual_graph_l1_l2_laplacian_identification _ Tb T _ hob hTI hL1
  have hob2:=actual_graph_congr_laplacian _ Tb T _ hob hT
  exact ⟨U,TU,Ta,A0,W0,seq,P,a,b,C,Da,Db,L,z,c,ha,hb,hC,hL,hn,hLb,hLs,h,hoa,hob2,hP,
    hz,hEq,hApos,hWpos,hCoulomb,hG,hAb,hWb,hM,hK,hCoeff⟩

end
end ScottFourier
#print axioms ScottFourier.actual_local_witness_from_uncut_graph
