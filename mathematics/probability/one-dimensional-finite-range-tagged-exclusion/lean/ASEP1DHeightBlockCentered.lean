import ASEP1DHeightBlockWeights
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
def heightMovingBlockCentered (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (N ell:ℕ) (y c:ℝ) (T:NNReal) (z:ℤ) (t:NNReal):LineCylinderSpace:=
  labWeightedBlockCentered ρ hρ hρ1 (heightAffineClipBox N y c T) (fun x=>x-(ell:ℤ)) (fun x=>x+ell) id (fun x=>x+z)
    (heightBoxWeight N (heightAffineClip y c T t))
theorem heightMovingBlockCentered_maximal (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤) (K:ℤ) (hK:1≤K) (hZ:∀z∈S,|z|≤K):
    ∃C:ℝ,0<C∧∀(N ell:ℕ) (hN:0<N) (hell:0<ell) (y c:ℝ) (T:NNReal) (z:ℤ) (hz:z≠0) (hzell:|z|≤(ell:ℤ)) (ε:ℝ) (hε:0<ε),
      ENNReal.ofReal ρ*(pathLaw S ρ hρ hρ1 p hp)
      {a|∃t:NNReal,t≤T∧ε < |∫v in 0..(t:ℝ),(heightMovingBlockCentered ρ hρ hρ1 N ell y c T z v.toNNReal).1 (actualLabOccupation S a v.toNNReal)|}≤
        ENNReal.ofReal (C*(T:ℝ)*(ρ*(1-ρ))^2*(ell:ℝ)^2/(N:ℝ)/ε^2):=by
  obtain ⟨C,hC,H⟩:=labGeneratingMovingBlock_physicalMaximal S hS hSym ρ hρ hρ1 p hp hpos hgen K hK hZ
  refine ⟨4*C,by positivity,?_⟩
  intro N ell hN hell y c T z hz hzell ε hε
  let V:=heightAffineClipBox N y c T
  have h:=H V (heightBlockEdgeUnion ell V) (fun x=>x-(ell:ℤ)) (fun x=>x+ell) id (fun x=>x+z)
    (fun t=>heightBoxWeight N (heightAffineClip y c T t))
    (fun x hx=>(heightBlock_pairMem ell x z hzell).1) (fun x hx=>(heightBlock_pairMem ell x z hzell).2)
    (fun x hx=>by dsimp;omega)
    (fun x hx=>by change 2≤(heightBlock ell x).card;rw [heightBlock_card];omega)
    (fun x hx k hk=>Finset.mem_biUnion.mpr ⟨x,hx,hk⟩) (2*ell) (2*ell)
    (fun x hx=>le_of_eq (heightBlockEdges_card ell x))
    (fun u hu=>heightBlockEdges_overlap ell V u)
    (fun _=>2*|c|/(N:ℝ)) (fun _=>by positivity)
    (fun x hx s t=>heightMovingBoxWeight_lipschitz N y c T s t x)
    (fun x hx=>heightMovingBoxWeight_measurable N y c T x)
    (1/(N:ℝ)) (by positivity) (heightMovingBoxWeight_squareMass N hN y c T) T ε hε
  unfold heightMovingBlockCentered
  apply h.trans
  apply ENNReal.ofReal_le_ofReal
  push_cast
  ring_nf
  exact le_rfl
theorem heightMovingBlockCentered_terminalL2 (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤) (K:ℤ) (hK:1≤K) (hZ:∀z∈S,|z|≤K):
    ∃C:ℝ,0<C∧∀(N ell:ℕ) (hN:0<N) (hell:0<ell) (y c:ℝ) (T:NNReal) (z:ℤ) (hz:z≠0) (hzell:|z|≤(ell:ℤ)),
      ρ*(∫a,(∫v in 0..(T:ℝ),(heightMovingBlockCentered ρ hρ hρ1 N ell y c T z v.toNNReal).1 (actualLabOccupation S a v.toNNReal))^2∂pathLaw S ρ hρ hρ1 p hp)≤
        C*(T:ℝ)*(ρ*(1-ρ))^2*(ell:ℝ)^2/(N:ℝ):=by
  obtain ⟨C,hC,H⟩:=labGeneratingMovingBlock_terminalL2 S hS hSym ρ hρ hρ1 p hp hpos hgen K hK hZ
  refine ⟨4*C,by positivity,?_⟩
  intro N ell hN hell y c T z hz hzell
  let V:=heightAffineClipBox N y c T
  have h:=H V (heightBlockEdgeUnion ell V) (fun x=>x-(ell:ℤ)) (fun x=>x+ell) id (fun x=>x+z)
    (fun t=>heightBoxWeight N (heightAffineClip y c T t))
    (fun x hx=>(heightBlock_pairMem ell x z hzell).1) (fun x hx=>(heightBlock_pairMem ell x z hzell).2)
    (fun x hx=>by dsimp;omega)
    (fun x hx=>by change 2≤(heightBlock ell x).card;rw [heightBlock_card];omega)
    (fun x hx k hk=>Finset.mem_biUnion.mpr ⟨x,hx,hk⟩) (2*ell) (2*ell)
    (fun x hx=>le_of_eq (heightBlockEdges_card ell x))
    (fun u hu=>heightBlockEdges_overlap ell V u)
    (fun _=>2*|c|/(N:ℝ)) (fun _=>by positivity)
    (fun x hx s t=>heightMovingBoxWeight_lipschitz N y c T s t x)
    (fun x hx=>heightMovingBoxWeight_measurable N y c T x)
    (1/(N:ℝ)) (by positivity) (heightMovingBoxWeight_squareMass N hN y c T) T
  unfold heightMovingBlockCentered
  apply h.trans
  push_cast
  ring_nf
  exact le_rfl
#print axioms heightMovingBlockCentered_maximal
#print axioms heightMovingBlockCentered_terminalL2
end
end ASEP1D
