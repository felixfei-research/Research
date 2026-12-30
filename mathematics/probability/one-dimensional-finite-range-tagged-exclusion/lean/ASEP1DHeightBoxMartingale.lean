import ASEP1DHeightBoxMovingField
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
theorem heightKernelSecondMoment_embedded (S:Finset ℤ) (p:ℤ→ℝ):
    (∑i:{z:Site//z∈embeddedSupport S},p i.val.1*(i.val.1.natAbs:ℝ)^2)=heightKernelSecondMoment S p:=by
  unfold heightKernelSecondMoment
  rw [Finset.sum_coe_sort (embeddedSupport S) (fun z:Site=>p z.1*(z.1.natAbs:ℝ)^2),embeddedSupport,Finset.sum_map]
  rfl
theorem heightMovingField_energy (S V:Finset ℤ) (N:ℕ) (hN:0<N) (y:NNReal→ℝ)
    (hV:∀t,Finset.Icc ⌊y t⌋ (⌊y t⌋+(N:ℤ))⊆V) (p:ℤ→ℝ) (hp:∀z,0≤p z) (t:NNReal):
    labFieldSquareRateBound S (labCurrentSupport S V) p (heightMovingField S V N y t)≤heightKernelSecondMoment S p/N:=by
  rw [←heightKernelSecondMoment_embedded]
  exact heightArrow_boxFieldEnergy N hN (y t) S V _ (hV t) p hp
theorem heightMovingField_maximal (S V:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (N:ℕ) (hN:0<N) (y:NNReal→ℝ) (L:ℝ) (hL:0≤L)
    (hy:∀s t,|y s-y t|≤L*|(s:ℝ)-(t:ℝ)|)
    (hV:∀t,Finset.Icc ⌊y t⌋ (⌊y t⌋+(N:ℤ))⊆V) (T:NNReal) (ε:ℝ) (hε:0<ε):
    (pathLaw S ρ hρ hρ1 p hp) {a|∃t:NNReal,t≤T∧ε < |labMovingFieldMartingale S (labCurrentSupport S V) p (heightMovingField S V N y) t a|}≤
      ENNReal.ofReal (4*(T:ℝ)*heightKernelSecondMoment S p/N/ε^2):=by
  have H:=labMovingFieldMartingale_maximal S (labCurrentSupport S V) hS ρ hρ hρ1 p hp hpos (heightMovingField S V N y)
    (fun t=>labCurrentField_support S V (heightBoxWeight N (y t))) 1 (by norm_num)
    (heightMovingField_uniformBound S V N hN y hV) (heightMovingField_measurable S V N y L hL hy)
    ((V.card:ℝ)*2*L/N) (by positivity) (heightMovingField_lipschitz S V N y L hL hy)
    (heightKernelSecondMoment S p/N) (heightMovingField_energy S V N hN y hV p hp) T ε hε
  convert H using 1 <;> ring
theorem heightMovingField_terminalL2 (S V:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (N:ℕ) (hN:0<N) (y:NNReal→ℝ) (L:ℝ) (hL:0≤L)
    (hy:∀s t,|y s-y t|≤L*|(s:ℝ)-(t:ℝ)|)
    (hV:∀t,Finset.Icc ⌊y t⌋ (⌊y t⌋+(N:ℤ))⊆V) (T:NNReal):
    MemLp (labMovingFieldMartingale S (labCurrentSupport S V) p (heightMovingField S V N y) T) 2 (pathLaw S ρ hρ hρ1 p hp)∧
      (∫a,(labMovingFieldMartingale S (labCurrentSupport S V) p (heightMovingField S V N y) T a)^2∂pathLaw S ρ hρ hρ1 p hp)≤(T:ℝ)*heightKernelSecondMoment S p/N:=by
  have H:=labMovingFieldMartingale_terminalL2 S (labCurrentSupport S V) hS ρ hρ hρ1 p hp hpos (heightMovingField S V N y)
    (fun t=>labCurrentField_support S V (heightBoxWeight N (y t))) 1 (by norm_num)
    (heightMovingField_uniformBound S V N hN y hV) (heightMovingField_measurable S V N y L hL hy)
    ((V.card:ℝ)*2*L/N) (by positivity) (heightMovingField_lipschitz S V N y L hL hy)
    (heightKernelSecondMoment S p/N) (heightMovingField_energy S V N hN y hV p hp) T
  refine ⟨H.1,?_⟩
  convert H.2 using 1 <;> ring
#print axioms heightMovingField_energy
#print axioms heightMovingField_maximal
#print axioms heightMovingField_terminalL2
end
end ASEP1D
