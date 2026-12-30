import ASEP1DOrderClampArrow
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
def gapClampArrowOrigins (V:Finset ℤ) (N L:ℤ) (η:ℤ→Bool):Finset ℤ:=
  gapCylinderArrowOrigins V (orderClamp N η) L ∪
    (Finset.Icc (-L) L ∪ (Finset.Icc (N-L) (N+L) ∪ Finset.Icc (-N-L) (-N+L)))
theorem gapClampArrowOrigins_far (V:Finset ℤ) (N L:ℤ) (hN:0≤N) (η:ℤ→Bool) (u z:ℤ) (hz:|z|≤L)
    (hu:u∉gapClampArrowOrigins V N L η) (F:(ℤ→ℕ)→ℝ) (hF:gapCylinderSupport V F):
    F (gapSequence (orderClamp N (orderArrowUpdate η u z)))=F (gapSequence (orderClamp N η)):=by
  unfold gapClampArrowOrigins at hu
  simp only [Finset.mem_union,not_or] at hu
  have hfar:|z| < |u|:=by
    have H:=hu.2.1
    rw [Finset.mem_Icc,←abs_le,not_le] at H
    exact lt_of_le_of_lt hz H
  have hL:0≤L:=(abs_nonneg _).trans hz
  have hZ:=abs_le.mp hz
  have H1:=hu.2.2.1
  have H2:=hu.2.2.2
  simp only [Finset.mem_Icc,not_and_or,not_le] at H1 H2
  by_cases hU:|u|≤N
  · have hV:|u+z|≤N:=by
      rw [abs_le] at hU ⊢
      rcases H1 with h|h<;>rcases H2 with h'|h'<;>omega
    rw [orderClamp_arrow_inside N η u z hfar hU hV]
    exact gapCylinderArrowOrigins_far V (orderClamp N η) (orderClamp_twoSided N η) L u z hz hu.1 F hF
  · have hV:N < |u+z|:=by
      rw [abs_le,not_and_or,not_le] at hU
      by_contra! hh
      rw [abs_le] at hh
      rcases hU with h|h<;>rcases H1 with h1|h1<;>rcases H2 with h2|h2<;>omega
    rw [orderClamp_arrow_outside N η u z hfar (lt_of_not_ge hU) hV]
theorem gapClampArrowOrigins_card (V:Finset ℤ) (N L:ℤ) (η:ℤ→Bool):
    (gapClampArrowOrigins V N L η).card≤(2*V.card+3)*(2*L+1).toNat:=by
  unfold gapClampArrowOrigins
  apply (Finset.card_union_le _ _).trans
  have H1:=gapCylinderArrowOrigins_card V (orderClamp N η) L
  have H2:=Finset.card_union_le (Finset.Icc (-L) L) (Finset.Icc (N-L) (N+L) ∪ Finset.Icc (-N-L) (-N+L))
  have H3:=Finset.card_union_le (Finset.Icc (N-L) (N+L)) (Finset.Icc (-N-L) (-N+L))
  rw [Int.card_Icc,show L+1- -L=2*L+1 by ring] at H2
  rw [Int.card_Icc,Int.card_Icc,show N+L+1-(N-L)=2*L+1 by ring,show -N+L+1-(-N-L)=2*L+1 by ring] at H3
  nlinarith
#print axioms gapClampArrowOrigins_far
#print axioms gapClampArrowOrigins_card
end
end ASEP1D
