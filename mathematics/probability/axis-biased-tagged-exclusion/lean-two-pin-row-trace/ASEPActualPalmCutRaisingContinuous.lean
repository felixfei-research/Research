import ASEPActualPalmCutRaisingBothLow
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1000000

theorem actualCutPinNumberL2 (a:Site) (u:GlobalCloudL2):
    Summable fun B=>‖actualPinNumberCoeff a u B‖^2:=by
  have hu:Summable fun B:Finset Site=>‖u B‖^2:=by simpa using (lp.memℓp u).summable (by norm_num)
  apply Summable.of_nonneg_of_le (fun _=>sq_nonneg _) _ hu
  intro B
  unfold actualPinNumberCoeff
  split_ifs <;> simp

def actualCutPinLp (a b:Site) (u:GlobalCloudL2):GlobalCloudL2:=
  actualCloudPack (actualPinCreation b (actualPinNumberCoeff a u))
    (actualPinCreation_l2 b _ (actualCutPinNumberL2 a u))

theorem actualCutPinLpNorm (a b:Site) (u:GlobalCloudL2):‖actualCutPinLp a b u‖≤‖u‖:=by
  have hu:Summable fun B:Finset Site=>‖u B‖^2:=by simpa using (lp.memℓp u).summable (by norm_num)
  have hf:Summable fun B:Finset Site=>‖actualCutPinLp a b u B‖^2:=by simpa using (lp.memℓp (actualCutPinLp a b u)).summable (by norm_num)
  have h:‖actualCutPinLp a b u‖^2=∑'B,‖actualCutPinLp a b u B‖^2:=by simpa using lp.norm_rpow_eq_tsum (by norm_num:0<(2:ℝ≥0∞).toReal) (actualCutPinLp a b u)
  have h':‖u‖^2=∑'B,‖u B‖^2:=by simpa using lp.norm_rpow_eq_tsum (by norm_num:0<(2:ℝ≥0∞).toReal) u
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp
  rw [h,h',ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hf,ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hu]
  let F:=fun B=>ENNReal.ofReal (‖actualPinCreation b (actualPinNumberCoeff a u) B‖^2)
  change (∑'B,F B)≤_
  have hsub:Function.support F⊆{B:Finset Site|b∈B}:=by
    intro B hB;by_contra hh;change b∉B at hh;exact hB (by simp [F,actualPinCreation,hh])
  rw [←tsum_subtype_eq_of_support_subset hsub]
  apply le_trans _ (ENNReal.tsum_comp_le_tsum_of_injective (actualEraseInjective b) _)
  apply ENNReal.tsum_le_tsum
  intro B
  unfold F actualPinCreation
  rw [if_pos (show b∈B.val from B.property)]
  unfold actualPinNumberCoeff
  split_ifs <;> simp

def actualCutPinCLM (a b:Site):GlobalCloudL2→L[ℂ]GlobalCloudL2:=
  (LinearMap.mkContinuous {
    toFun:=actualCutPinLp a b
    map_add':=by
      intro u v;apply lp.ext;funext B
      change actualPinCreation b (actualPinNumberCoeff a (u+v:GlobalCloudL2)) B=(actualCutPinLp a b u+actualCutPinLp a b v:GlobalCloudL2) B
      rw [lp.coeFn_add]
      change actualPinCreation b (actualPinNumberCoeff a (u+v:GlobalCloudL2)) B=actualPinCreation b (actualPinNumberCoeff a u) B+actualPinCreation b (actualPinNumberCoeff a v) B
      unfold actualPinCreation actualPinNumberCoeff
      split_ifs <;> simp [*,actualCutPinLp,actualPinCreation,actualPinNumberCoeff]
    map_smul':=by
      intro c u;apply lp.ext;funext B
      change actualPinCreation b (actualPinNumberCoeff a (c • u:GlobalCloudL2)) B=(c • actualCutPinLp a b u:GlobalCloudL2) B
      rw [lp.coeFn_smul]
      change actualPinCreation b (actualPinNumberCoeff a (c • u:GlobalCloudL2)) B=c*actualPinCreation b (actualPinNumberCoeff a u) B
      unfold actualPinCreation actualPinNumberCoeff
      split_ifs <;> simp [*,actualCutPinLp,actualPinCreation,actualPinNumberCoeff,lp.coeFn_smul] } 1 (by intro u;rw [one_mul];exact actualCutPinLpNorm a b u))

def actualPalmCutRaiseCLM (j:TaggedShiftKind):GlobalCloudL2→L[ℂ]GlobalCloudL2:=
  actualCutPinCLM (squeezeSite (-actualPalmDirection j)) (squeezeSite (actualPalmDirection j))-
    actualCutPinCLM (squeezeSite (actualPalmDirection j)) (squeezeSite (-actualPalmDirection j))

theorem actualPalmCutRaiseFormInner (j:TaggedShiftKind) (u v:GlobalCloudL2):
    actualPalmCutRaiseForm j u v=inner ℂ v (actualPalmCutRaiseCLM j u):=by
  rw [actualGlobalCloudInnerExact]
  rfl

theorem actualPalmCutRaiseFormContinuous (j:TaggedShiftKind):
    Continuous (fun q:GlobalCloudL2×GlobalCloudL2=>actualPalmCutRaiseForm j q.1 q.2):=by
  simp_rw [actualPalmCutRaiseFormInner]
  exact continuous_snd.inner ((actualPalmCutRaiseCLM j).continuous.comp continuous_fst)

#print axioms actualPalmCutRaiseFormInner
#print axioms actualPalmCutRaiseFormContinuous
end
end ASEPTwoPin
