import ASEPActualVacancyFullCommutatorUniform
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 2300000

theorem actualPalmVacancyCommutatorUniformBound (χ1 χ2:ℝ→ℝ)
    (hm1:Measurable χ1) (hm2:Measurable χ2) (M1 M2:ℝ) (hM1:0≤M1) (hM2:0≤M2)
    (hLip1:∀x y,|χ1 x-χ1 y|≤M1*|x-y|) (hLip2:∀x y,|χ2 x-χ2 y|≤M2*|x-y|)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (γ c C ρ:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C) (hρ0:0≤ρ) (hρ:ρ<1)
    (j:TaggedShiftKind) (a:Site)
    (r:ℕ→ℝ) (hr:∀n,0≤r n) (hrtail:∃ N:ℕ,∀n≥N,r n≤C*actualVacancyCutoffDelta γ c n)
    (hhigh:∀n,C*actualVacancyCutoffDelta γ c n≤r n):
    ∃ K:ℝ≥0∞,K≠⊤ ∧ ∀ (u:ℕ→Finset Site→ℂ) (hu:∀n,Summable fun B=>‖u n B‖^2)
      (hcard:∀n B,B.card≠n→u n B=0) (hE:(∑'n,complexExchangeEnergy n (u n))≠⊤)
      (hW:Summable fun B:Finset Site=>‖actualVacancyBlock ρ a (actualPalmFullTaggedCoefficients j u) B‖^2)
      (R:ℝ) (hR:1≤R),
      let p:=fun n=>actualCutoffTorusSymbol χ1 χ2 γ c C R n
      let hp:=fun n=>actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C R n
      let hb:=fun n=>actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C R n
      let V:=fun n=>actualPalmTaggedDifference j (u n)
      let hV:=fun n=>actualPalmTaggedDifference_l2 j (u n) (hu n)
      (∑'n,homogeneousSqMass n (actualDegreeVacancyCommutator ρ a V hV p hp hb n))≤
        K*((∑'n,complexExchangeEnergy n (u n))+∑' B:Finset Site,ENNReal.ofReal (‖actualVacancyBlock ρ a (actualPalmFullTaggedCoefficients j u) B‖^2)):=by
  let k:=actualPalmConjugation j
  let j':=actualPalmConjugateKind j
  let a':=jointSiteShiftEquiv (-k) a
  obtain ⟨K,hK,hKb⟩:=actualVacancyFullCommutatorUniformBound χ1 χ2 hm1 hm2 M1 M2 hM1 hM2 hLip1 hLip2 hb1 hb2
    γ c C ρ hγ hγ1 hc hC hρ0 hρ j' a' r hr hrtail hhigh
  refine ⟨K,hK,?_⟩
  intro u hu hcard hE hW R hR p hp hb V hV
  let g:=fun n=>actualDiagonalCloudTranslate (-k) (u n)
  let hg:=fun n=>actualDiagonalCloudTranslate_l2 (-k) (u n) (hu n)
  have hgc:∀n B,B.card≠n→g n B=0:=by
    intro n B hB
    unfold g actualDiagonalCloudTranslate
    exact hcard n _ (by rwa [jointShiftCloud_card])
  have hGE:(∑'n,complexExchangeEnergy n (g n))≠⊤:=by
    unfold g;simp_rw [actualCloudTranslateEnergy];exact hE
  have hWG:Summable fun B:Finset Site=>‖actualVacancyBlock ρ a' (actualFullTaggedCoefficients j' g) B‖^2:=by
    have hh:=hW.comp_injective (actualJointShiftCloudInjective k)
    simp_rw [actualPalmFullVacancyTranslate] at hh
    change Summable (fun B:Finset Site=>‖actualDiagonalCloudTranslate k (actualVacancyBlock ρ a' (actualFullTaggedCoefficients j' g))
      (jointShiftCloud k B)‖^2) at hh
    unfold actualDiagonalCloudTranslate at hh
    simp_rw [jointShiftCloud_add,add_neg_cancel,jointShiftCloud_zero'] at hh
    exact hh
  have hlim:=hKb g hg hgc hGE hWG R hR
  let U:=fun n=>actualTaggedDifference j' (g n)
  let hU:=fun n=>actualTaggedDifference_l2 j' (g n) (hg n)
  have hVU:V=fun n=>actualDiagonalCloudTranslate k (U n):=by
    funext n
    exact actualPalmTaggedTranslate j (u n)
  have hEq (n:ℕ):actualDegreeVacancyCommutator ρ a V hV p hp hb n=
      actualDegreeVacancyCommutator ρ a (fun m=>actualDiagonalCloudTranslate k (U m))
        (fun m=>actualDiagonalCloudTranslate_l2 k (U m) (hU m)) p hp hb n:=by
    congr 1
  have hmm (n:ℕ):homogeneousSqMass n (actualDegreeVacancyCommutator ρ a V hV p hp hb n)=
      homogeneousSqMass n (actualDegreeVacancyCommutator ρ a' U hU p hp hb n):=by
    rw [hEq,actualDegreeVacancyCommutatorTranslate,actualDiagonalCloudTranslateMass]
  simp_rw [hmm]
  have hEeq:(∑'n,complexExchangeEnergy n (g n))=∑'n,complexExchangeEnergy n (u n):=by
    unfold g;simp_rw [actualCloudTranslateEnergy]
  have hWeq:(∑'B:Finset Site,ENNReal.ofReal (‖actualVacancyBlock ρ a (actualPalmFullTaggedCoefficients j u) B‖^2))=
      ∑'B:Finset Site,ENNReal.ofReal (‖actualVacancyBlock ρ a' (actualFullTaggedCoefficients j' g) B‖^2):=by
    rw [actualPalmFullVacancyTranslate]
    let e:Finset Site≃Finset Site:=⟨jointShiftCloud (-k),jointShiftCloud k,by intro B;rw [jointShiftCloud_add,neg_add_cancel,jointShiftCloud_zero'],by intro B;rw [jointShiftCloud_add,add_neg_cancel,jointShiftCloud_zero']⟩
    change (∑'B:Finset Site,ENNReal.ofReal (‖actualVacancyBlock ρ a' (actualFullTaggedCoefficients j' g) (jointShiftCloud (-k) B)‖^2))=_
    exact e.tsum_eq (fun B=>ENNReal.ofReal (‖actualVacancyBlock ρ a' (actualFullTaggedCoefficients j' g) B‖^2))
  rw [hWeq,←hEeq]
  exact hlim

#print axioms actualPalmVacancyCommutatorUniformBound
end
end ASEPTwoPin
