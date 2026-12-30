import ASEP1DLabDualMaximal
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem labGeneratingBlock_physicalMaximal (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤)
    (K:ℤ) (hK:1≤K) (hZ:∀z∈S,|z|≤K):
    ∃C:ℝ,0<C∧∀(V U:Finset ℤ) (a b i j:ℤ→ℤ) (w:ℤ→ℝ)
    (hi:∀x∈V,i x∈Finset.Icc (a x) (b x)) (hj:∀x∈V,j x∈Finset.Icc (a x) (b x))
    (hij:∀x∈V,i x≠j x) (hV:∀x∈V,2≤(Finset.Icc (a x) (b x)).card)
    (hW:∀x∈V,Finset.Ico (a x) (b x)⊆U) (L M:ℕ)
    (hL:∀x∈V,(Finset.Ico (a x) (b x)).card≤L)
    (hM:∀z∈U,(V.filter (fun x=>z∈Finset.Ico (a x) (b x))).card≤M)
    (T:NNReal) (ε:ℝ) (hε:0<ε),
    ENNReal.ofReal ρ*(pathLaw S ρ hρ hρ1 p hp) {ω|∃t:NNReal,t≤T∧ε < |labCylinderIntegral S (labWeightedBlockCentered ρ hρ hρ1 V a b i j w) t ω|}≤
      ENNReal.ofReal (C*(T:ℝ)*(ρ*(1-ρ))^2*(L:ℝ)*(M:ℝ)*(∑x∈V,w x^2)/ε^2):=by
  obtain ⟨C,hC,hDual⟩:=labGeneratingBlockActualDual ρ hρ hρ1 S hS p hp hgen
  refine ⟨192*C,by positivity,?_⟩
  intro V U a b i j w hi hj hij hV hW L M hL hM T ε hε
  let B:=C*(ρ*(1-ρ))^2*(L:ℝ)*(M:ℝ)*(∑x∈V,w x^2)
  have hB:0≤B:=by unfold B;positivity
  let F:=labWeightedBlockCentered ρ hρ hρ1 V a b i j w
  have hF:∀G:LineCylinderSpace,(inner ℝ (lineCylinderToLp ρ hρ hρ1 F) (lineCylinderToLp ρ hρ hρ1 G))^2≤(Real.sqrt B)^2*labCylinderEnergy S p K ρ hρ hρ1 G:=by
    intro G
    let R:=physicalCylinderRadius G
    have hR:0≤R:=(physicalCylinderRadius_spec G).1
    have hSup:labPhysicalSupport R G.1:=orderSupport_to_labSupport _ _ (physicalCylinderRadius_spec G).2
    obtain ⟨hGM,⟨J,hJ⟩,_⟩:=G.2
    have H:=hDual G V U a b i j w hi hj hij hV hW L M hL hM R K hR (by omega) hZ hSup
    rw [Real.sq_sqrt hB]
    unfold labCylinderEnergy
    rw [labGenerator_energyIdentity ρ hρ hρ1 S hS p hp R K hR (by omega) hZ G.1 hSup hGM J hJ]
    exact H
  have H:=labDual_physicalMaximal S hS hSym ρ hρ hρ1 p hp hpos K hK hZ F (Real.sqrt B) (Real.sqrt_nonneg _) hF T ε hε
  rw [Real.sq_sqrt hB] at H
  apply H.trans
  apply ENNReal.ofReal_le_ofReal
  unfold B
  ring_nf
  exact le_rfl
#print axioms labGeneratingBlock_physicalMaximal
end
end ASEP1D
