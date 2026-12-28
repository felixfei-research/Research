import ASEPActualPalmTaggedTranslate
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 2300000

theorem actualPalmVacancyCommutatorStrong (χ1 χ2:ℝ→ℝ) (h1:ContinuousAt χ1 0) (h2:ContinuousAt χ2 0)
    (hm1:Measurable χ1) (hm2:Measurable χ2) (M1 M2:ℝ) (hM1:0≤M1) (hM2:0≤M2)
    (hLip1:∀x y,|χ1 x-χ1 y|≤M1*|x-y|) (hLip2:∀x y,|χ2 x-χ2 y|≤M2*|x-y|) (hχ1:χ1 0=1) (hχ2:χ2 0=1)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (γ c C ρ:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C) (hρ0:0≤ρ) (hρ:ρ<1)
    (j:TaggedShiftKind) (a:Site) (u:ℕ→Finset Site→ℂ) (hu:∀n,Summable fun B=>‖u n B‖^2)
    (hcard:∀n B,B.card≠n→u n B=0) (hE:(∑'n,complexExchangeEnergy n (u n))≠⊤)
    (hW:Summable fun B:Finset Site=>‖actualVacancyBlock ρ a (actualPalmFullTaggedCoefficients j u) B‖^2)
    (r:ℕ→ℝ) (hr:∀n,0≤r n) (hrtail:∃ N:ℕ,∀n≥N,r n≤C*actualVacancyCutoffDelta γ c n)
    (hhigh:∀n,C*actualVacancyCutoffDelta γ c n≤r n):
    let p:=fun (i n:ℕ)=>actualCutoffTorusSymbol χ1 χ2 γ c C (i:ℝ) n
    let hp:=fun (i n:ℕ)=>actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C (i:ℝ) n
    let hb:=fun (i n:ℕ)=>actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C (i:ℝ) n
    let V:=fun n=>actualPalmTaggedDifference j (u n)
    let hV:=fun n=>actualPalmTaggedDifference_l2 j (u n) (hu n)
    Tendsto (fun i=>∑'n,homogeneousSqMass n (actualDegreeVacancyCommutator ρ a V hV (p i) (hp i) (hb i) n)) atTop (𝓝 0):=by
  intro p hp hb V hV
  let k:=actualPalmConjugation j
  let j':=actualPalmConjugateKind j
  let a':=jointSiteShiftEquiv (-k) a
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
  have hlim:=actualVacancyFullCommutatorStrong χ1 χ2 h1 h2 hm1 hm2 M1 M2 hM1 hM2 hLip1 hLip2 hχ1 hχ2 hb1 hb2
    γ c C ρ hγ hγ1 hc hC hρ0 hρ j' a' g hg hgc hGE hWG r hr hrtail hhigh
  let U:=fun n=>actualTaggedDifference j' (g n)
  let hU:=fun n=>actualTaggedDifference_l2 j' (g n) (hg n)
  have hVU:V=fun n=>actualDiagonalCloudTranslate k (U n):=by
    funext n
    exact actualPalmTaggedTranslate j (u n)
  have hEq (i n:ℕ):actualDegreeVacancyCommutator ρ a V hV (p i) (hp i) (hb i) n=
      actualDegreeVacancyCommutator ρ a (fun m=>actualDiagonalCloudTranslate k (U m))
        (fun m=>actualDiagonalCloudTranslate_l2 k (U m) (hU m)) (p i) (hp i) (hb i) n:=by
    congr 1
  have hmm (i n:ℕ):homogeneousSqMass n (actualDegreeVacancyCommutator ρ a V hV (p i) (hp i) (hb i) n)=
      homogeneousSqMass n (actualDegreeVacancyCommutator ρ a' U hU (p i) (hp i) (hb i) n):=by
    rw [hEq,actualDegreeVacancyCommutatorTranslate,actualDiagonalCloudTranslateMass]
  simp_rw [hmm]
  exact hlim

#print axioms actualPalmVacancyCommutatorStrong
end
end ASEPTwoPin
