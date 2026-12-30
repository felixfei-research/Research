import ASEP1DHeightAffineTransport
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
namespace ASEP1D
noncomputable section
def heightBlock (ell:ℕ) (x:ℤ):Finset ℤ:=Finset.Icc (x-(ell:ℤ)) (x+ell)
def heightBlockEdges (ell:ℕ) (x:ℤ):Finset ℤ:=Finset.Ico (x-(ell:ℤ)) (x+ell)
def heightBlockEdgeUnion (ell:ℕ) (V:Finset ℤ):Finset ℤ:=V.biUnion (heightBlockEdges ell)
theorem heightBlock_card (ell:ℕ) (x:ℤ):(heightBlock ell x).card=2*ell+1:=by
  unfold heightBlock
  rw [Int.card_Icc]
  omega
theorem heightBlockEdges_card (ell:ℕ) (x:ℤ):(heightBlockEdges ell x).card=2*ell:=by
  unfold heightBlockEdges
  rw [Int.card_Ico]
  omega
theorem heightBlock_pairMem (ell:ℕ) (x z:ℤ) (hz:|z|≤(ell:ℤ)):
    x∈heightBlock ell x ∧ x+z∈heightBlock ell x:=by
  have h:=abs_le.mp hz
  constructor <;> apply Finset.mem_Icc.mpr <;> constructor <;> omega
theorem heightBlockEdges_overlap (ell:ℕ) (V:Finset ℤ) (u:ℤ):
    (V.filter (fun x=>u∈heightBlockEdges ell x)).card≤2*ell:=by
  have hsub:V.filter (fun x=>u∈heightBlockEdges ell x)⊆Finset.Ioc (u-(ell:ℤ)) (u+ell):=by
    intro x hx
    have h: x-(ell:ℤ)≤u∧u<x+ell:=Finset.mem_Ico.mp (Finset.mem_filter.mp hx).2
    exact Finset.mem_Ioc.mpr ⟨by omega,by omega⟩
  apply (Finset.card_le_card hsub).trans
  rw [Int.card_Ioc]
  omega
theorem heightBlock_overlap (ell:ℕ) (V:Finset ℤ) (x:ℤ):
    (V.filter (fun y=>¬Disjoint (heightBlock ell x) (heightBlock ell y))).card≤4*ell+1:=by
  have hsub:V.filter (fun y=>¬Disjoint (heightBlock ell x) (heightBlock ell y))⊆Finset.Icc (x-2*(ell:ℤ)) (x+2*ell):=by
    intro y hy
    have hd:¬Disjoint (heightBlock ell x) (heightBlock ell y):=(Finset.mem_filter.mp hy).2
    have h:∃k,k∈heightBlock ell x∧k∈heightBlock ell y:=by
      by_contra H
      apply hd
      apply Finset.disjoint_left.mpr
      intro k hx hy
      exact H ⟨k,hx,hy⟩
    obtain ⟨k,hx,hy⟩:=h
    have h1:=Finset.mem_Icc.mp hx
    have h2:=Finset.mem_Icc.mp hy
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  apply (Finset.card_le_card hsub).trans
  rw [Int.card_Icc]
  omega
#print axioms heightBlock_pairMem
#print axioms heightBlockEdges_overlap
#print axioms heightBlock_overlap
end
end ASEP1D
