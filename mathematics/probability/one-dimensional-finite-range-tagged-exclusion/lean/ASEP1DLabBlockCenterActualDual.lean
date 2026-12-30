import ASEP1DLabNearestEnergySum
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000

theorem labWeightedBlockCentered_actualDual (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:LineCylinderSpace)
    (V U:Finset ℤ) (a b i j:ℤ→ℤ) (w:ℤ→ℝ)
    (hi:∀x∈V,i x∈Finset.Icc (a x) (b x)) (hj:∀x∈V,j x∈Finset.Icc (a x) (b x))
    (hij:∀x∈V,i x≠j x) (hV:∀x∈V,2≤(Finset.Icc (a x) (b x)).card)
    (hW:∀x∈V,Finset.Ico (a x) (b x)⊆U) (L M:ℕ)
    (hL:∀x∈V,(Finset.Ico (a x) (b x)).card≤L)
    (hM:∀z∈U,(V.filter (fun x=>z∈Finset.Ico (a x) (b x))).card≤M)
    (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hplus:(1:ℤ)∈S) (hminus:(-1:ℤ)∈S)
    (δ:ℝ) (hδ:0<δ) (hplusδ:δ≤p 1) (hminusδ:δ≤p (-1))
    (R K:ℤ) (hR:0≤R) (hK:0≤K) (hZ:∀z∈S,|z|≤K) (hSupport:labPhysicalSupport R F.1)
    (hU:U⊆Finset.Icc (-(R+K)) (R+K)) (hU':∀x∈U,x+1∈Finset.Icc (-(R+K)) (R+K)):
    δ*(inner ℝ (lineCylinderToLp ρ hρ hρ1 (labWeightedBlockCentered ρ hρ hρ1 V a b i j w))
      (lineCylinderToLp ρ hρ hρ1 F))^2≤
        16*(ρ*(1-ρ))^2*(L:ℝ)*(M:ℝ)*(∑x∈V,w x^2)*(-2*(∫η,F.1 η*labEnvGenerator S p R K F.1 η ∂palmMeasure ρ hρ hρ1)):=by
  let D:=16*(ρ*(1-ρ))^2*(L:ℝ)*(M:ℝ)*(∑x∈V,w x^2)
  have hD:0≤D:=by unfold D;positivity
  have H:=labWeightedBlockCentered_dualSq ρ hρ hρ1 F V U a b i j w hi hj hij hV hW L M hL hM
  have E:=labNearestEnergy_sum ρ hρ hρ1 F S p hp hplus hminus δ hδ hplusδ hminusδ R K U hU hU'
  obtain ⟨hFM,⟨C,hC⟩,_⟩:=F.2
  rw [labGenerator_energyIdentity ρ hρ hρ1 S hS p hp R K hR hK hZ F.1 hSupport hFM C hC] at E
  apply (mul_le_mul_of_nonneg_left H hδ.le).trans
  change δ*(D*(∑z∈U,labAdjacentDistance ρ hρ hρ1 F z ^ 2))≤_
  rw [mul_left_comm δ D]
  exact mul_le_mul_of_nonneg_left E hD
#print axioms labWeightedBlockCentered_actualDual
end
end ASEP1D
