import ASEPActualPalmShiftCommutatorUniform
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 1600000

theorem actualPalmTaggedDifferenceSub (j:TaggedShiftKind) (f g:Finset Site→ℂ):
    actualPalmTaggedDifference j (fun B=>f B-g B)=(fun B=>actualPalmTaggedDifference j f B-actualPalmTaggedDifference j g B):=by
  funext B
  simp_rw [actualPalmTaggedDifferenceExact,actualCloudPermutation]
  ring

theorem actualPalmVacancyCutoffTrueConvergence (χ1 χ2:ℝ→ℝ) (h1:ContinuousAt χ1 0) (h2:ContinuousAt χ2 0)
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
    let Fu:=fun i n=>actualDegreeBoundedCutoff n (p i n) (hp i n) (hb i n) (u n) (hu n)
    Tendsto (fun i=>∑' B:Finset Site,ENNReal.ofReal (‖actualVacancyBlock ρ a (actualPalmFullTaggedCoefficients j (fun n B=>Fu i n B-u n B)) B‖^2)) atTop (𝓝 0):=by
  intro p hp hb Fu
  let V:=fun n=>actualPalmTaggedDifference j (u n)
  let hV:=fun n=>actualPalmTaggedDifference_l2 j (u n) (hu n)
  let FV:=fun i n=>actualDegreeBoundedCutoff n (p i n) (hp i n) (hb i n) (V n) (hV n)
  let M:=actualVacancyDegreeOutput ρ a
  let MV:=M V
  let hMV:=fun n=>actualVacancyDegreeOutput_l2 ρ a V hV n
  let FMV:=fun i n=>actualDegreeBoundedCutoff n (p i n) (hp i n) (hb i n) (MV n) (hMV n)
  let Q:=fun i n B=>actualPalmTaggedDifference j (Fu i n) B-FV i n B
  let A:=fun i n=>M (Q i) n
  let B:=fun i n X=>M (FV i) n X-FMV i n X
  let D:=fun i n X=>FMV i n X-MV n X
  have hQ:Tendsto (fun i=>∑'n,homogeneousSqMass n (Q i n)) atTop (𝓝 0):=
    actualPalmTaggedShiftCommutatorGlobalStrong χ1 χ2 hm1 hm2 h1 h2 hχ1 hχ2 hb1 hb2 γ c C hγ hγ1 hc hC r hr hrtail hhigh j u hu hcard hE
  have hA:Tendsto (fun i=>∑'n,homogeneousSqMass n (A i n)) atTop (𝓝 0):=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hQ (fun _=>zero_le _) (fun i=>actualVacancyDegreeMassContract ρ hρ0 hρ.le a (Q i))
  have hB:Tendsto (fun i=>∑'n,homogeneousSqMass n (B i n)) atTop (𝓝 0):=
    actualPalmVacancyCommutatorStrong χ1 χ2 h1 h2 hm1 hm2 M1 M2 hM1 hM2 hLip1 hLip2 hχ1 hχ2 hb1 hb2 γ c C ρ hγ hγ1 hc hC hρ0 hρ j a u hu hcard hE hW r hr hrtail hhigh
  have hMVsum:(∑'n,homogeneousSqMass n (MV n))≠⊤:=by
    change (∑'n,homogeneousSqMass n (actualVacancyDegreeOutput ρ a V n))≠⊤
    rw [actualVacancyOutputMassDisintegration]
    change (∑'X:Finset Site,ENNReal.ofReal (‖actualVacancyBlock ρ a (actualPalmFullTaggedCoefficients j u) X‖^2))≠⊤
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hW]
    exact ENNReal.ofReal_ne_top
  have hD:Tendsto (fun i=>∑'n,homogeneousSqMass n (D i n)) atTop (𝓝 0):=
    actualGlobalDegreeBoundedCutoffStrong p hp hb (fun n=>actualCutoffTorusSymbol_tendsto_ae χ1 χ2 h1 h2 hχ1 hχ2 γ c C n) MV hMV hMVsum
  have ht:Tendsto (fun i=>2*(2*((∑'n,homogeneousSqMass n (A i n))+(∑'n,homogeneousSqMass n (B i n)))+(∑'n,homogeneousSqMass n (D i n)))) atTop (𝓝 0):=by
    have hh:=hA.add hB
    have hh':Tendsto (fun i=>2*((∑'n,homogeneousSqMass n (A i n))+(∑'n,homogeneousSqMass n (B i n)))) atTop (𝓝 0):=by
      simpa only [add_zero,mul_zero] using ENNReal.Tendsto.mul (a:=2) (b:=0) tendsto_const_nhds (Or.inr (by simp)) (by simpa only [add_zero] using hh) (Or.inr (by finiteness))
    have hh'' := hh'.add hD
    simpa only [add_zero,mul_zero] using ENNReal.Tendsto.mul (a:=2) (b:=0) tendsto_const_nhds (Or.inr (by simp)) (by simpa only [add_zero] using hh'') (Or.inr (by finiteness))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _=>zero_le _)
  intro i
  let Vd:=fun n=>actualPalmTaggedDifference j (fun X=>Fu i n X-u n X)
  change (∑' X:Finset Site,ENNReal.ofReal (‖actualVacancyBlock ρ a (fun Y=>Vd Y.card Y) X‖^2))≤_
  rw [←actualVacancyOutputMassDisintegration]
  dsimp only
  rw [←ENNReal.tsum_add,←ENNReal.tsum_mul_left,←ENNReal.tsum_add,←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro n
  have he:M Vd n=(fun X=>(A i n X+B i n X)+D i n X):=by
    unfold Vd
    simp_rw [actualPalmTaggedDifferenceSub]
    unfold A B D Q MV M
    rw [actualDegreeOutputSub,actualDegreeOutputSub]
    funext X;ring
  change homogeneousSqMass n (M Vd n)≤_
  rw [he]
  apply (homogeneousSqMass_add n _ _).trans
  exact mul_le_mul_left' (add_le_add_right (homogeneousSqMass_add n _ _) _) _

#print axioms actualPalmTaggedDifferenceSub
#print axioms actualPalmVacancyCutoffTrueConvergence
end
end ASEPTwoPin
