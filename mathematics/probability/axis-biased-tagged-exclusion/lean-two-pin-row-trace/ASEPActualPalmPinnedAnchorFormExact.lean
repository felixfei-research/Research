import ASEPActualPalmPinnedPreservingContinuous
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualPhysicalPinnedAnchorForm (ρ:ℝ) (j:TaggedShiftKind) (u v:GlobalCloudL2):ℂ:=
  let a:=squeezeSite (-actualPalmDirection j)
  let b:=squeezeSite (actualPalmDirection j)
  let e:=actualPalmSiteEquiv j
  (2*(ρ:ℂ)-1)*
    (inner ℂ (actualPinSliceCLM b v) (actualPinnedShiftFormCLM a e (Equiv.refl Site) u)-
      inner ℂ (actualPinSliceCLM a v) (actualPinnedShiftFormCLM b e.symm (Equiv.refl Site) u))

theorem actualPhysicalPinnedAnchorFormExact (ρ:ℝ) (j:TaggedShiftKind) (n:ℕ) (u v:GlobalCloudL2)
    (hU:∀B,B.card≠n→u B=0) (hV:∀B,B.card≠n→v B=0):
    actualPhysicalPinnedAnchorForm ρ j u v=
      actualCylinderCoefficientInner v (fun B=>actualPalmRemovedConnectorAnchor ρ j u B-
        (1-(ρ:ℂ))*(actualCloudPermutation (actualPalmSiteEquiv j) u B-
          actualCloudPermutation (actualPalmSiteEquiv j).symm u B)):=by
  let a:=squeezeSite (-actualPalmDirection j)
  let b:=squeezeSite (actualPalmDirection j)
  let e:=actualPalmSiteEquiv j
  unfold actualPhysicalPinnedAnchorForm
  dsimp only
  rw [actualPinnedShiftFormCLMPair,actualPinnedShiftFormCLMPair]
  let F:=fun B=>actualPinCreation b (fun A=>actualCloudPermutation e (pinSlice a u) A-pinSlice a u A) B
  let G:=fun B=>actualPinCreation a (fun A=>actualCloudPermutation e.symm (pinSlice b u) A-pinSlice b u A) B
  have hRefl (g:Finset Site→ℂ) (B:Finset Site):actualCloudPermutation (Equiv.refl Site) g B=g B:=by simp [actualCloudPermutation]
  simp_rw [hRefl]
  unfold actualCylinderCoefficientInner
  change (2*(ρ:ℂ)-1)*((∑'B,star (v B)*F B)-∑'B,star (v B)*G B)=_
  have hu:Summable fun B:Finset Site=>‖u B‖^2:=by simpa using (lp.memℓp u).summable (by norm_num)
  have hv:Summable fun B:Finset Site=>‖v B‖^2:=by simpa using (lp.memℓp v).summable (by norm_num)
  have hu1:=pinSlice_l2 u a hu
  have hu2:=pinSlice_l2 u b hu
  have hF:Summable fun B=>‖F B‖^2:=actualPinCreation_l2 b _ (actualL2_sub _ _ (hu1.comp_injective (actualCylinderCloudEquiv e.symm).injective) hu1)
  have hG:Summable fun B=>‖G B‖^2:=actualPinCreation_l2 a _ (actualL2_sub _ _ (hu2.comp_injective (actualCylinderCloudEquiv e).injective) hu2)
  rw [←(actualCountableComplexPairCauchy F v hF hv).1.tsum_sub (actualCountableComplexPairCauchy G v hG hv).1,←tsum_mul_left]
  apply tsum_congr;intro B
  by_cases hB:B.card=n
  · dsimp only;rw [actualPalmRemovedConnectorAnchorPreserve ρ j n u hU B hB]
    change (2*(ρ:ℂ)-1)*(star (v B)*F B-star (v B)*G B)=star (v B)*((1-(ρ:ℂ))*_+
      (2*(ρ:ℂ)-1)*(F B-G B)-(1-(ρ:ℂ))*_)
    ring
  · simp [hV B hB]

theorem actualPhysicalPinnedAnchorFormSub (ρ:ℝ) (j:TaggedShiftKind) (u w v:GlobalCloudL2):
    actualPhysicalPinnedAnchorForm ρ j (u-w) v=actualPhysicalPinnedAnchorForm ρ j u v-actualPhysicalPinnedAnchorForm ρ j w v:=by
  unfold actualPhysicalPinnedAnchorForm
  dsimp only
  simp only [map_sub,inner_sub_right]
  ring

theorem actualPhysicalPinnedAnchorFormScale (ρ:ℝ) (j:TaggedShiftKind) (s:ℂ) (u v:GlobalCloudL2):
    actualPhysicalPinnedAnchorForm ρ j (s • u) v=s*actualPhysicalPinnedAnchorForm ρ j u v:=by
  unfold actualPhysicalPinnedAnchorForm
  dsimp only
  simp only [map_smul,inner_smul_right]
  ring

theorem actualPhysicalPinnedAnchorFormContinuous (ρ:ℝ) (j:TaggedShiftKind) (v:GlobalCloudL2):
    Continuous (fun u:GlobalCloudL2=>actualPhysicalPinnedAnchorForm ρ j u v):=by
  unfold actualPhysicalPinnedAnchorForm
  dsimp only
  exact continuous_const.mul ((continuous_const.inner (ContinuousLinearMap.continuous _)).sub (continuous_const.inner (ContinuousLinearMap.continuous _)))

theorem actualPhysicalPinnedAnchorFormDiagonal (ρ:ℝ) (j:TaggedShiftKind) (m:ℕ) (u:GlobalCloudL2)
    (hU:∀B,B.card≠m+1→u B=0) (hj:j=.horizontalForward∨j=.verticalForward):
    (actualPhysicalPinnedAnchorForm ρ j u u).re=0:=by
  rw [actualPhysicalPinnedAnchorFormExact ρ j (m+1) u u hU hU]
  have hu:Summable fun B:Finset Site=>‖u B‖^2:=by simpa using (lp.memℓp u).summable (by norm_num)
  rcases hj with rfl|rfl
  · exact actualHorizontalAnchorPreserveSkew ρ m u hu hU
  · exact actualVerticalAnchorPreserveSkew ρ m u hu hU

#print axioms actualPhysicalPinnedAnchorFormExact
#print axioms actualPhysicalPinnedAnchorFormContinuous
#print axioms actualPhysicalPinnedAnchorFormDiagonal
end
end ASEPTwoPin
