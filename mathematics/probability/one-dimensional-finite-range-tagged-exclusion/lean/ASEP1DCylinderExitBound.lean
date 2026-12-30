import ASEP1DActualRankMartingaleBracket
import ASEPFiniteRangeMarkedEnvironmentKernel
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def localCylinderExitBound (D V:Finset Site) (p:Site→ℝ) (t:ℝ):ℝ:=
  t*((2*(V.card:ℝ)+1)*(∑z∈D,p z))+((8*(∑z∈D,p z))*t)^2*actualPalmMarkedTaylorTailConstant V.card
theorem localCylinderExitBound_nonneg (D V:Finset Site) (p:Site→ℝ) (hp:∀z,0≤p z) (t:ℝ) (ht:0≤t):
    0≤localCylinderExitBound D V p t:=by unfold localCylinderExitBound;exact add_nonneg (mul_nonneg ht (mul_nonneg (by positivity) (Finset.sum_nonneg fun z _=>hp z))) (mul_nonneg (sq_nonneg _) (actualPalmMarkedTaylorTailConstantNonneg _))
theorem localCylinderExitBound_kernel (D V:Finset Site) (p:Site→ℝ) (hp:∀z,0≤p z)
    (A:Set ActualPalmConfig) (hA:∀η ξ:ActualPalmConfig,(∀x∈V,η x=ξ x)→(η∈A↔ξ∈A))
    (η:ActualPalmConfig) (hη:η∈A) (t:ℝ) (ht:0≤t) (hsmall:(8*(∑z∈D,p z))*t≤1/2):
    asepFiniteRangeEnvironmentKernel D p hp t ht η Aᶜ≤ENNReal.ofReal (localCylinderExitBound D V p t):=by
  let B:Set (ASEPFiniteRangeMarkedState D):=Prod.fst ⁻¹' Aᶜ
  have hB:ASEPFiniteRangeMarkedCylinderSet D B:=⟨V,fun a b c h=>by unfold B;simpa using not_congr (hA a b h)⟩
  let F:=asepFiniteRangeMarkedSetIndicator D B hB
  let u:ASEPFiniteRangeMarkedState D:=(η,fun _=>0)
  have hF:asepFiniteRangeMarkedSupport D V F.1:=by
    intro a b c h;repeat rw [asepFiniteRangeMarkedSetIndicatorApply]
    have H:=hA a b h
    have he:((a,c):ASEPFiniteRangeMarkedState D)∈B↔((b,c):ASEPFiniteRangeMarkedState D)∈B:=by unfold B;simpa using not_congr H
    rw [he]
  have hf:∀v,‖F.1 v‖≤1:=by intro v;rw [asepFiniteRangeMarkedSetIndicatorApply];split_ifs <;> simp
  have hFn:‖F‖≤1:=lp.norm_le_of_forall_le (by norm_num) hf
  have hu:F.1 u=0:=by rw [asepFiniteRangeMarkedSetIndicatorApply];unfold B u;simp [hη]
  have H:=asepFiniteRangeMarkedFiniteSupportSemigroupTaylorError D p hp V.card V (by omega) F hF t ht hsmall u
  dsimp only at H
  rw [hu,sub_zero] at H
  let L:=asepFiniteRangeMarkedLocalGeneratorLinear D p (fun z=>actualPalmBulkAffectedSites V z) F.1 u
  let R:=asepFiniteRangeFiniteArrowRate D p (fun z=>actualPalmBulkAffectedSites V z)
  have hL:‖L‖≤R:=by
    change ‖asepFiniteRangeMarkedLocalGenerator D p (fun z=>actualPalmBulkAffectedSites V z) F.1 u‖≤_
    unfold asepFiniteRangeMarkedLocalGenerator
    rw [hu,mul_zero,sub_zero]
    simpa only [mul_one] using asepFiniteRangeMarkedArrowSumBound D p hp _ F.1 1 hf u
  have hR:R≤(2*(V.card:ℝ)+1)*(∑z∈D,p z):=by
    unfold R asepFiniteRangeFiniteArrowRate
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum;intro z _
    rw [mul_comm (2*(V.card:ℝ)+1)]
    apply mul_le_mul_of_nonneg_left _ (hp z)
    have H:=actualPalmBulkAffectedCardBound V z
    exact_mod_cast Nat.add_le_add_right H 1
  let P:ℂ:=(asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht F).1 u
  have hP:‖P‖≤localCylinderExitBound D V p t:=by
    have he:P=(P-(t:ℂ)*L)+(t:ℂ)*L:=by ring
    calc
      _≤‖P-(t:ℂ)*L‖+‖(t:ℂ)*L‖:=by nth_rw 1 [he]; exact norm_add_le _ _
      _≤‖F‖*((8*(∑z∈D,p z))*t)^2*actualPalmMarkedTaylorTailConstant V.card+t*R:=by
        apply add_le_add H
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
        exact mul_le_mul_of_nonneg_left hL ht
      _≤_:=by
        unfold localCylinderExitBound
        have hh:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hFn (sq_nonneg ((8*(∑z∈D,p z))*t))) (actualPalmMarkedTaylorTailConstantNonneg V.card)
        linarith [mul_le_mul_of_nonneg_left hR ht]
  change Measure.map Prod.fst (asepFiniteRangeMarkedTransitionMeasure D p hp t ht u) Aᶜ≤_
  have hAm:MeasurableSet A:=(actualPalmCylinderSetMeasurable ⟨V,hA⟩)
  rw [Measure.map_apply measurable_fst hAm.compl,asepFiniteRangeMarkedTransitionCylinder D p hp t ht u B hB]
  exact ENNReal.ofReal_le_ofReal ((Complex.re_le_norm P).trans hP)
#print axioms localCylinderExitBound_nonneg
#print axioms localCylinderExitBound_kernel
end
end ASEP1D
