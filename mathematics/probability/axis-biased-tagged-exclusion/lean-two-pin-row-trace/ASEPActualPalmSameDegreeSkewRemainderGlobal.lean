import ASEPActualPalmSameDegreeSkewCylinderRemainder
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1500000

theorem actualOrdinaryTranslationSkewPairContinuous (e:Site≃Site):
    Continuous (fun z:GlobalCloudL2×GlobalCloudL2=>actualOrdinaryTranslationSkewPair e z.1 z.2):=by
  unfold actualOrdinaryTranslationSkewPair
  have hT:Continuous (fun z:GlobalCloudL2×GlobalCloudL2=>actualCloudPermutationLp e z.1-actualCloudPermutationLp e.symm z.1):=
    ((actualCloudPermutationCLM e).continuous.comp continuous_fst).sub ((actualCloudPermutationCLM e.symm).continuous.comp continuous_fst)
  exact continuous_snd.inner hT

theorem actualPhysicalPinnedAnchorFormJointContinuous (ρ:ℝ) (j:TaggedShiftKind):
    Continuous (fun z:GlobalCloudL2×GlobalCloudL2=>actualPhysicalPinnedAnchorForm ρ j z.1 z.2):=by
  unfold actualPhysicalPinnedAnchorForm
  dsimp only
  exact continuous_const.mul
    ((((actualPinSliceCLM _).continuous.comp continuous_snd).inner ((actualPinnedShiftFormCLM _ _ _).continuous.comp continuous_fst)).sub
     (((actualPinSliceCLM _).continuous.comp continuous_snd).inner ((actualPinnedShiftFormCLM _ _ _).continuous.comp continuous_fst)))

theorem actualPalmSameDegreeNonStripRemainderContinuous (ρ:ℝ) (p:Fin 4→ℝ) (n:ℕ):
    Continuous (fun z:GlobalCloudL2×GlobalCloudL2=>actualPalmSameDegreeNonStripRemainder ρ p n z.1 z.2):=by
  unfold actualPalmSameDegreeNonStripRemainder actualMeanConveyorRemainderForm
  exact (continuous_const.mul ((actualFlatBulkPreserveDiscrepancyContinuous ρ n (1,0) (horizontalShiftEquiv 1)).add
    (actualPhysicalPinnedAnchorFormJointContinuous ρ .horizontalForward))).add
    (continuous_const.mul (((actualFlatBulkPreserveDiscrepancyContinuous ρ n (0,1) tyEquiv).add
      (actualPhysicalPinnedAnchorFormJointContinuous ρ .verticalForward)).add
      (continuous_const.mul ((actualOrdinaryTranslationSkewPairContinuous _).sub (actualOrdinaryTranslationSkewPairContinuous tyEquiv)))))

theorem actualPalmMergedDriftPairContinuous (ρ:ℝ) (v:Fin 2→ℝ):
    Continuous (fun z:GlobalCloudL2×GlobalCloudL2=>inner ℂ z.2 (actualPalmMergedOrdinaryDriftCloud ρ v z.1)):=by
  simp_rw [actualPalmMergedDriftSkewPair]
  exact (continuous_const.mul (actualOrdinaryTranslationSkewPairContinuous _)).add (continuous_const.mul (actualOrdinaryTranslationSkewPairContinuous _))

theorem actualHomogeneousTruncationCylinderSupport (f:GlobalCloudL2) (S:Finset (Finset Site)):
    ∀B,¬B⊆S.biUnion id→actualHomogeneousTruncation f S B=0:=by
  classical
  intro B hB
  unfold actualHomogeneousTruncation
  have h:(∑A∈S,lp.single 2 A (f A):GlobalCloudL2) B=∑A∈S,(lp.single 2 A (f A):GlobalCloudL2) B:=by
    change actualPalmL2CoeffEval B (∑A∈S,lp.single 2 A (f A))=_
    rw [map_sum];rfl
  rw [h]
  apply Finset.sum_eq_zero
  intro A hA
  have hn:A≠B:=by intro he;subst A;exact hB (fun x hx=>Finset.mem_biUnion.mpr ⟨B,hA,hx⟩)
  rw [lp.single_apply,Pi.single_eq_of_ne (Ne.symm hn)]

theorem actualHomogeneousTruncationDegree (n:ℕ) (f:GlobalCloudL2) (hf:∀B,B.card≠n→f B=0) (S:Finset (Finset Site)):
    ∀B,B.card≠n→actualHomogeneousTruncation f S B=0:=by
  intro B hB
  exact actualHomogeneousTruncationSupport n f hf S B (fun h=>hB (Finset.mem_filter.mp h).2)

theorem actualHomogeneousPairDensityEquality (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (n k:ℕ)
    (P Q:GlobalCloudL2→GlobalCloudL2→ℂ) (c:ℂ)
    (hP:Continuous (fun z:GlobalCloudL2×GlobalCloudL2=>P z.1 z.2))
    (hQ:Continuous (fun z:GlobalCloudL2×GlobalCloudL2=>Q z.1 z.2))
    (hFinite:∀(V:Finset Site)(u w:GlobalCloudL2),(∀B,B.card≠n→u B=0)→(∀B,B.card≠k→w B=0)→
      (∀B,¬B⊆V→u B=0)→(∀B,¬B⊆V→w B=0)→P u w=Q u w+c*actualStripCyclePair ρ hρ hρ1 w u)
    (f g:GlobalCloudL2) (hf:∀B,B.card≠n→f B=0) (hg:∀B,B.card≠k→g B=0):
    P f g=Q f g+c*actualStripCyclePair ρ hρ hρ1 g f:=by
  let F:=fun S:Finset (Finset Site)=>actualHomogeneousTruncation f S
  let G:=fun S:Finset (Finset Site)=>actualHomogeneousTruncation g S
  have hF:Tendsto F atTop (𝓝 f):=lp.hasSum_single (by norm_num) f
  have hG:Tendsto G atTop (𝓝 g):=lp.hasSum_single (by norm_num) g
  have hFG:Tendsto (fun S=>(F S,G S)) atTop (𝓝 (f,g)):=hF.prodMk_nhds hG
  have hFc:∀S,∀B,B.card≠n→F S B=0:=actualHomogeneousTruncationDegree n f hf
  have hGc:∀S,∀B,B.card≠k→G S B=0:=actualHomogeneousTruncationDegree k g hg
  have hPl:Tendsto (fun S=>P (F S) (G S)) atTop (𝓝 (P f g)):=(hP.tendsto (f,g)).comp hFG
  have hQl:Tendsto (fun S=>Q (F S) (G S)) atTop (𝓝 (Q f g)):=(hQ.tendsto (f,g)).comp hFG
  have hS:=actualStripCyclePairFiniteDegreeTendsto ρ hρ hρ1 k n g f (fun B hB=>hg B (by omega)) (fun B hB=>hf B (by omega))
    atTop G F (fun S B hB=>hGc S B (by omega)) (fun S B hB=>hFc S B (by omega)) hG hF
  have hExact:∀S,P (F S) (G S)=Q (F S) (G S)+c*actualStripCyclePair ρ hρ hρ1 (G S) (F S):=fun S=>
    hFinite (S.biUnion id) (F S) (G S) (hFc S) (hGc S) (actualHomogeneousTruncationCylinderSupport f S) (actualHomogeneousTruncationCylinderSupport g S)
  exact tendsto_nhds_unique hPl ((hQl.add (tendsto_const_nhds.mul hS)).congr (fun S=>(hExact S).symm))

theorem actualPalmSameDegreeSkewRemainderGlobalExact (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (m n:ℕ) (hn:n≤m) (f g:GlobalCloudL2)
    (hf:∀B,B.card≠n→f B=0) (hg:∀B,B.card≠n→g B=0):
    actualPalmGraphSkewPair (actualPalmHomogeneousGeneratorPair ρ hρ hρ1 p hp hpos m n g hn)
      (actualPalmHomogeneousGeneratorPair ρ hρ hρ1 p hp hpos m n f hn)-
      inner ℂ g (actualPalmMergedOrdinaryDriftCloud ρ (actualPalmTaggedVelocity p) f)=
      actualPalmSameDegreeNonStripRemainder ρ p n f g+((actualPalmTaggedVelocity p 1:ℝ):ℂ)/2*actualStripCyclePair ρ hρ.le hρ1.le g f:=by
  let P:=fun (u w:GlobalCloudL2)=>actualPalmGraphSkewPair (actualPalmHomogeneousGeneratorPair ρ hρ hρ1 p hp hpos m n w hn)
      (actualPalmHomogeneousGeneratorPair ρ hρ hρ1 p hp hpos m n u hn)-inner ℂ w (actualPalmMergedOrdinaryDriftCloud ρ (actualPalmTaggedVelocity p) u)
  have hP:Continuous (fun z:GlobalCloudL2×GlobalCloudL2=>P z.1 z.2):=by
    unfold P
    exact ((actualPalmHomogeneousSkewPairContinuous ρ hρ hρ1 p hp hpos m n n hn hn).comp (continuous_snd.prodMk continuous_fst)).sub
      (actualPalmMergedDriftPairContinuous ρ (actualPalmTaggedVelocity p))
  apply actualHomogeneousPairDensityEquality ρ hρ.le hρ1.le n n P (actualPalmSameDegreeNonStripRemainder ρ p n) _ hP
    (actualPalmSameDegreeNonStripRemainderContinuous ρ p n) _ f g hf hg
  intro V u w hu hw hU hW
  unfold P
  rw [actualPalmHomogeneousGraphCylinderExact ρ hρ hρ1 p hp hpos m n hn V u hu hU,
    actualPalmHomogeneousGraphCylinderExact ρ hρ hρ1 p hp hpos m n hn V w hw hW]
  exact actualPalmSameDegreeSkewCylinderRemainderExact ρ hρ hρ1 p n V V u w hu hw hU hW

#print axioms actualOrdinaryTranslationSkewPairContinuous
#print axioms actualPhysicalPinnedAnchorFormJointContinuous
#print axioms actualPalmSameDegreeNonStripRemainderContinuous
#print axioms actualPalmMergedDriftPairContinuous
#print axioms actualHomogeneousTruncationCylinderSupport
#print axioms actualHomogeneousTruncationDegree
#print axioms actualHomogeneousPairDensityEquality
#print axioms actualPalmSameDegreeSkewRemainderGlobalExact
end
end ASEPTwoPin
