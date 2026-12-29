import ASEPActualPalmPinnedPreservingSkew
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualPinSliceLp (a:Site) (u:GlobalCloudL2):GlobalCloudL2:=
  ⟨pinSlice a u,memℓp_gen (by simpa using pinSlice_l2 u a (by simpa using (lp.memℓp u).summable (by norm_num)))⟩

theorem actualPinSliceLpNorm (a:Site) (u:GlobalCloudL2):
    ‖actualPinSliceLp a u‖≤‖u‖:=by
  have h:‖actualPinSliceLp a u‖^2=∑'B,‖actualPinSliceLp a u B‖^2:=by
    simpa using lp.norm_rpow_eq_tsum (by norm_num:0<(2:ℝ≥0∞).toReal) (actualPinSliceLp a u)
  have h':‖u‖^2=∑'B,‖u B‖^2:=by simpa using lp.norm_rpow_eq_tsum (by norm_num:0<(2:ℝ≥0∞).toReal) u
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp
  rw [h,h',ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) (by simpa using (lp.memℓp (actualPinSliceLp a u)).summable (by norm_num)),
    ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) (by simpa using (lp.memℓp u).summable (by norm_num))]
  let F:=fun B=>ENNReal.ofReal (‖pinSlice a u B‖^2)
  have hF:Function.support F⊆{B|a∉B}:=by
    intro B hB;by_contra hn
    have ha:a∈B:=by simpa using hn
    exact hB (by simp [F,pinSlice,ha])
  change (∑'B,F B)≤_
  rw [←tsum_subtype_eq_of_support_subset hF]
  apply le_trans _ (ENNReal.tsum_comp_le_tsum_of_injective (insert_injective_away a) _)
  apply ENNReal.tsum_le_tsum;intro B
  unfold F pinSlice
  rw [if_neg B.property]

def actualPinSliceCLM (a:Site):GlobalCloudL2→L[ℂ]GlobalCloudL2:=
  (LinearMap.mkContinuous {
    toFun:=actualPinSliceLp a
    map_add':=by
      intro u v;apply lp.ext;funext B
      change pinSlice a (u+v:GlobalCloudL2) B=(actualPinSliceLp a u+actualPinSliceLp a v:GlobalCloudL2) B
      rw [lp.coeFn_add]
      unfold pinSlice
      split_ifs <;> simp [*, actualPinSliceLp,pinSlice]
    map_smul':=by
      intro c u;apply lp.ext;funext B
      change pinSlice a (c • u:GlobalCloudL2) B=(c • actualPinSliceLp a u:GlobalCloudL2) B
      rw [lp.coeFn_smul]
      unfold pinSlice
      split_ifs <;> simp [*, actualPinSliceLp,lp.coeFn_smul,pinSlice] } 1 (by intro u;rw [one_mul];exact actualPinSliceLpNorm a u))

def actualCloudPermutationCLM (e:Site≃Site):GlobalCloudL2→L[ℂ]GlobalCloudL2:=
  (LinearMap.mkContinuous {
    toFun:=actualCloudPermutationLp e
    map_add':=by intro u v;apply lp.ext;funext B;rfl
    map_smul':=by intro c u;apply lp.ext;funext B;rfl} 1 (by intro u;change ‖actualCloudPermutationLp e u‖≤1*‖u‖;rw [one_mul,actualCloudPermutationLpNorm]))

def actualPinnedShiftFormCLM (a:Site) (e d:Site≃Site):GlobalCloudL2→L[ℂ]GlobalCloudL2:=
  ((actualCloudPermutationCLM e)-(actualCloudPermutationCLM d)).comp (actualPinSliceCLM a)

theorem actualPinnedShiftFormCLMCoe (a:Site) (e d:Site≃Site) (u:GlobalCloudL2) (B:Finset Site):
    actualPinnedShiftFormCLM a e d u B=
      actualCloudPermutation e (pinSlice a u) B-actualCloudPermutation d (pinSlice a u) B:=by
  change (actualCloudPermutationLp e (actualPinSliceLp a u)-actualCloudPermutationLp d (actualPinSliceLp a u):GlobalCloudL2) B=_
  rfl

theorem actualPinnedShiftFormCLMPair (a b:Site) (e d:Site≃Site) (u v:GlobalCloudL2):
    inner ℂ (actualPinSliceCLM b v) (actualPinnedShiftFormCLM a e d u)=
      actualCylinderCoefficientInner v (actualPinCreation b (fun B=>actualCloudPermutation e (pinSlice a u) B-
        actualCloudPermutation d (pinSlice a u) B)):=by
  rw [actualGlobalCloudInnerExact]
  have h1:((actualPinnedShiftFormCLM a e d u:GlobalCloudL2):Finset Site→ℂ)=
      fun B=>actualCloudPermutation e (pinSlice a u) B-actualCloudPermutation d (pinSlice a u) B:=
    funext (actualPinnedShiftFormCLMCoe a e d u)
  have h2:((actualPinSliceCLM b v:GlobalCloudL2):Finset Site→ℂ)=pinSlice b v:=rfl
  rw [h1,h2]
  symm
  apply actualPinCreationCoefficientAdjoint
  · exact actualL2_sub _ _ ((pinSlice_l2 u a (by simpa using (lp.memℓp u).summable (by norm_num))).comp_injective (actualCylinderCloudEquiv e.symm).injective)
      ((pinSlice_l2 u a (by simpa using (lp.memℓp u).summable (by norm_num))).comp_injective (actualCylinderCloudEquiv d.symm).injective)
  · simpa using (lp.memℓp v).summable (by norm_num)

#print axioms actualPinSliceCLM
#print axioms actualPinnedShiftFormCLMPair
end
end ASEPTwoPin
