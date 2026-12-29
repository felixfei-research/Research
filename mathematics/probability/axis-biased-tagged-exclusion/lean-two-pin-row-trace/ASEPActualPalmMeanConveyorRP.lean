import ASEPActualPalmPhysicalMeanTransport
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
local instance : MeasurableSpace (Finset Site) := ⊤

theorem actualOrdinaryTranslationSkewPairConjugate (e d:Equiv.Perm Site) (f g:GlobalCloudL2):
    actualOrdinaryTranslationSkewPair e (actualCloudPermutationLp d.symm f) (actualCloudPermutationLp d.symm g)=
      actualOrdinaryTranslationSkewPair (d*e*d⁻¹) f g:=by
  unfold actualOrdinaryTranslationSkewPair
  rw [inner_sub_right,inner_sub_right]
  rw [←actualCloudPermutationLpAdjoint d,←actualCloudPermutationLpAdjoint d]
  simp only [actualCloudPermutationLpComp, mul_assoc]
  congr 1

theorem actualRPFormL2OrdinarySkew (f g:GlobalCloudL2):
    actualRPFormL2 f g=
      -(actualOrdinaryTranslationSkewPair (tyEquiv.trans successorEquiv) f g-
        actualOrdinaryTranslationSkewPair tyEquiv f g):=by
  have hf:Summable fun B:Finset Site=>‖f B‖^2:=by simpa using (lp.memℓp f).summable (by norm_num)
  have hg:Summable fun B:Finset Site=>‖g B‖^2:=by simpa using (lp.memℓp g).summable (by norm_num)
  have H (u v:GlobalCloudL2) (hu:Summable fun B:Finset Site=>‖u B‖^2)
      (hv:Summable fun B:Finset Site=>‖v B‖^2):
      (∫ B,translatedFormTerm u v B ∂Measure.count)=
        inner ℂ v (actualCloudPermutationLp (tyEquiv.trans successorEquiv).symm u)-
        inner ℂ v (actualCloudPermutationLp tyEquiv.symm u):=by
    rw [count_integral_eq_tsum _ (translatedTerm_integrable u v hu hv),←inner_sub_right,actualGlobalCloudInnerExact]
    unfold actualCylinderCoefficientInner
    apply tsum_congr;intro B
    unfold translatedFormTerm
    congr 1
    rw [lp.coeFn_sub]
    change u (successorCloud (tyCloud B))-u (tyCloud B)=
      u (B.map (tyEquiv.trans successorEquiv).toEmbedding)-u (B.map tyEquiv.toEmbedding)
    unfold successorCloud tyCloud
    rw [Finset.map_map]
    rfl
  unfold actualRPFormL2
  rw [H f g hf hg,H g f hg,star_sub]
  unfold actualOrdinaryTranslationSkewPair
  rw [inner_sub_right,inner_sub_right]
  rw [show star (inner ℂ f (actualCloudPermutationLp (tyEquiv.trans successorEquiv).symm g))=
      inner ℂ (actualCloudPermutationLp (tyEquiv.trans successorEquiv).symm g) f from inner_conj_symm (𝕜:=ℂ) _ _,
      ←actualCloudPermutationLpAdjoint (tyEquiv.trans successorEquiv) g f,
      show star (inner ℂ f (actualCloudPermutationLp tyEquiv.symm g))=
      inner ℂ (actualCloudPermutationLp tyEquiv.symm g) f from inner_conj_symm (𝕜:=ℂ) _ _,
      ←actualCloudPermutationLpAdjoint tyEquiv g f]
  ring
  exact hf

theorem actualPalmVerticalMeanConveyorRP (f g:GlobalCloudL2):
    actualOrdinaryTranslationSkewPair (actualPalmSiteEquiv .verticalForward) f g=
      actualOrdinaryTranslationSkewPair tyEquiv f g-
      actualRPFormL2 (actualCloudPermutationLp tyEquiv.symm f) (actualCloudPermutationLp tyEquiv.symm g):=by
  rw [actualRPFormL2OrdinarySkew,actualOrdinaryTranslationSkewPairConjugate,
    actualOrdinaryTranslationSkewPairConjugate]
  have h1:tyEquiv*(tyEquiv.trans successorEquiv)*tyEquiv⁻¹=actualPalmSiteEquiv .verticalForward:=by
    apply Equiv.ext;intro a
    change tyEquiv (successorEquiv (tyEquiv (tyEquiv.symm a)))=tyEquiv (successorEquiv a)
    rw [Equiv.apply_symm_apply]
  rw [h1]
  have h2:tyEquiv*tyEquiv*tyEquiv⁻¹=tyEquiv:=by group
  rw [h2]
  ring

#print axioms actualPalmVerticalMeanConveyorRP
end
end ASEPTwoPin
