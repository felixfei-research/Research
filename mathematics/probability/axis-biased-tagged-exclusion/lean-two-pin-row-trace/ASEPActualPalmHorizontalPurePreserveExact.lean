import ASEPActualPalmVerticalPurePreserveExact
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualCloudPermutationLpFlipCoe (g:GlobalCloudL2) (B:Finset Site):
    actualCloudPermutationLp flipSite g B=g (flipCloud B):=rfl

theorem actualPureSkewConnectorFlip (ρ:ℝ) (a b:Site) (g:Finset Site→ℂ) (B:Finset Site):
    actualPureSkewConnector ρ a b (fun B=>g (flipCloud B)) B=
      actualPureSkewConnector ρ (flipSite a) (flipSite b) g (flipCloud B):=by
  have hperm:actualCloudPermutation (Equiv.swap a b) (fun B=>g (flipCloud B))=
    actualCloudPermutation flipSite (actualCloudPermutation (Equiv.swap (flipSite a) (flipSite b)) g):=by
    funext C
    unfold actualCloudPermutation
    rw [Equiv.symm_swap,Equiv.symm_swap]
    change g (flipCloud (swapSet a b C))=g (swapSet (flipSite a) (flipSite b) (flipCloud C))
    rw [flipCloud_swap]
  unfold actualPureSkewConnector
  rw [hperm,actualVacancyCloudPermutationCovariant,actualVacancyCloudPermutationCovariant]
  rfl

theorem actualHomogeneousPureBulkPairFlip (ρ:ℝ) (v:Site) (u g:GlobalCloudL2):
    actualHomogeneousPureBulkPair ρ v (actualCloudPermutationLp flipSite u) (actualCloudPermutationLp flipSite g)=
      actualHomogeneousPureBulkPair ρ (flipSite v) u g:=by
  unfold actualHomogeneousPureBulkPair actualCylinderCoefficientInner
  rw [←actualFlipCloudEquiv.tsum_eq]
  apply tsum_congr
  intro B
  simp only [actualCloudPermutationLpFlipCoe,actualFlipCloudEquiv,Equiv.coe_fn_mk,
    flipCloud_flip]
  congr 1
  rw [←flipSite.tsum_eq]
  apply tsum_congr
  intro a
  change actualPureSkewConnector ρ (flipSite a) (flipSite a+v) (fun B=>g (flipCloud B)) (flipCloud B)=_
  rw [actualPureSkewConnectorFlip,flipSite_flip,flipCloud_flip]
  have h:flipSite (flipSite a+v)=a+flipSite v:=by rcases a with ⟨x,y⟩;rcases v with ⟨z,w⟩;rfl
  rw [h]

def actualHorizontalCollectiveSkew (f g:GlobalCloudL2) (S:Finset (Finset Site)):ℂ:=
  (∑B∈S,star (g B)*(f (horizontalShiftCloud 1 B)-f B))-
    star (∑B∈S,star (f B)*(g (horizontalShiftCloud 1 B)-g B))

theorem actualFlipCloudTy (B:Finset Site):
    flipCloud (tyCloud (flipCloud B))=horizontalShiftCloud 1 B:=by
  unfold flipCloud tyCloud horizontalShiftCloud
  simp only [Finset.map_map]
  congr 1

theorem actualVCollectiveSkewFlip (f g:GlobalCloudL2) (S:Finset (Finset Site)):
    actualVCollectiveSkew (actualCloudPermutationLp flipSite f) (actualCloudPermutationLp flipSite g) (S.image flipCloud)=
      actualHorizontalCollectiveSkew f g S:=by
  have hi:Function.Injective flipCloud:=actualFlipCloudEquiv.injective
  unfold actualVCollectiveSkew actualVCollectiveForm actualHorizontalCollectiveSkew
  rw [Finset.sum_image hi.injOn,Finset.sum_image hi.injOn]
  simp only [actualCloudPermutationLpFlipCoe,flipCloud_flip,actualFlipCloudTy]

theorem actualHorizontalPurePreserveSectorDiscrepancy (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (n:ℕ) (f g:GlobalCloudL2)
    (S:Finset (Finset Site)) (hf:∀B∉S,f B=0) (hg:∀B∉S,g B=0)
    (hc:∀B∈S,B.card=n) (hF:∀B,B.card≠n→f B=0):
    ENNReal.ofReal (‖actualHomogeneousPureBulkPair ρ (1,0) g f+(2*(ρ:ℂ)-1)*actualHorizontalCollectiveSkew f g S‖^2)≤
      ENNReal.ofReal (‖2*(ρ:ℂ)-1‖^2)*(4*(n:ℝ≥0∞)^2*complexExchangeEnergy n f*complexExchangeEnergy n g):=by
  let F:=actualCloudPermutationLp flipSite f
  let G:=actualCloudPermutationLp flipSite g
  let T:=S.image flipCloud
  have hT:∀B∈T,B.card=n:=by
    intro B hB;obtain ⟨C,hC,rfl⟩:=Finset.mem_image.mp hB;rw [flipCloud_card,hc C hC]
  have hF':∀B∉T,F B=0:=by
    intro B hB;apply hf;intro hh
    exact hB (Finset.mem_image.mpr ⟨flipCloud B,hh,flipCloud_flip B⟩)
  have hG':∀B∉T,G B=0:=by
    intro B hB;apply hg;intro hh
    exact hB (Finset.mem_image.mpr ⟨flipCloud B,hh,flipCloud_flip B⟩)
  have hFh:∀B,B.card≠n→F B=0:=fun B h=>hF _ (by rwa [Finset.card_map])
  have H:=actualVerticalPurePreserveSectorDiscrepancy ρ hρ hρ1 n F G T hF' hG' hT hFh
  unfold F G T at H
  rw [actualHomogeneousPureBulkPairFlip,actualVCollectiveSkewFlip] at H
  change ENNReal.ofReal (‖actualHomogeneousPureBulkPair ρ (1,0) g f+(2*(ρ:ℂ)-1)*actualHorizontalCollectiveSkew f g S‖^2)≤
    ENNReal.ofReal (‖2*(ρ:ℂ)-1‖^2)*(4*(n:ℝ≥0∞)^2*complexExchangeEnergy n (fun B=>f (flipCloud B))*complexExchangeEnergy n (fun B=>g (flipCloud B))) at H
  rwa [actualGlobalEnergyFlip,actualGlobalEnergyFlip] at H

#print axioms actualHorizontalPurePreserveSectorDiscrepancy
end
end ASEPTwoPin
