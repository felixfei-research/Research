import ASEPActualPalmVacancyCutoffTrueConvergence
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 1600000

theorem actualPalmVacancyCutoffTrueUniform (χ1 χ2:ℝ→ℝ) 
    (hm1:Measurable χ1) (hm2:Measurable χ2) (M1 M2:ℝ) (hM1:0≤M1) (hM2:0≤M2)
    (hLip1:∀x y,|χ1 x-χ1 y|≤M1*|x-y|) (hLip2:∀x y,|χ2 x-χ2 y|≤M2*|x-y|) 
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (γ c C ρ:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C) (hρ0:0≤ρ) (hρ:ρ<1)
    (j:TaggedShiftKind) (a:Site)
    (r:ℕ→ℝ) (hr:∀n,0≤r n) (hrtail:∃ N:ℕ,∀n≥N,r n≤C*actualVacancyCutoffDelta γ c n)
    (hhigh:∀n,C*actualVacancyCutoffDelta γ c n≤r n):
    ∃K:ℝ≥0∞,K≠⊤ ∧ ∀ (u:ℕ→Finset Site→ℂ) (hu:∀n,Summable fun B=>‖u n B‖^2)
    (hcard:∀n B,B.card≠n→u n B=0) (hE:(∑'n,complexExchangeEnergy n (u n))≠⊤)
    (hW:Summable fun B:Finset Site=>‖actualVacancyBlock ρ a (actualPalmFullTaggedCoefficients j u) B‖^2)
    (i:ℕ) (hi : (1:ℕ) ≤ i),
    let p:=fun n=>actualCutoffTorusSymbol χ1 χ2 γ c C (i:ℝ) n
    let hp:=fun n=>actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C (i:ℝ) n
    let hb:=fun n=>actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C (i:ℝ) n
    let Fu:=fun n=>actualDegreeBoundedCutoff n (p n) (hp n) (hb n) (u n) (hu n)
    (∑' B:Finset Site,ENNReal.ofReal (‖actualVacancyBlock ρ a (actualPalmFullTaggedCoefficients j (fun n B=>Fu n B-u n B)) B‖^2))≤
      K*((∑'n,complexExchangeEnergy n (u n))+∑' B:Finset Site,ENNReal.ofReal (‖actualVacancyBlock ρ a (actualPalmFullTaggedCoefficients j u) B‖^2)):=by
  obtain ⟨Kq,hKq,hqb⟩:=actualPalmTaggedShiftCommutatorUniformBound χ1 χ2 hm1 hm2 hb1 hb2 γ c C hγ hγ1 hc hC r hr hrtail hhigh
  obtain ⟨Kb,hKb,hbb⟩:=actualPalmVacancyCommutatorUniformBound χ1 χ2 hm1 hm2 M1 M2 hM1 hM2 hLip1 hLip2 hb1 hb2 γ c C ρ hγ hγ1 hc hC hρ0 hρ j a r hr hrtail hhigh
  refine ⟨2*(2*(Kq+Kb)+4),by finiteness,?_⟩
  intro u hu hcard hE hW i hi p hp hb Fu
  let V:=fun n=>actualPalmTaggedDifference j (u n)
  let hV:=fun n=>actualPalmTaggedDifference_l2 j (u n) (hu n)
  let FV:=fun n=>actualDegreeBoundedCutoff n (p n) (hp n) (hb n) (V n) (hV n)
  let M:=actualVacancyDegreeOutput ρ a
  let MV:=M V
  let hMV:=fun n=>actualVacancyDegreeOutput_l2 ρ a V hV n
  let FMV:=fun n=>actualDegreeBoundedCutoff n (p n) (hp n) (hb n) (MV n) (hMV n)
  let Q:=fun n B=>actualPalmTaggedDifference j (Fu n) B-FV n B
  let A:=fun n=>M (Q) n
  let B:=fun n X=>M (FV) n X-FMV n X
  let D:=fun n X=>FMV n X-MV n X

  let E:ℝ≥0∞:=∑'n,complexExchangeEnergy n (u n)
  let W:ℝ≥0∞:=∑' X:Finset Site,ENNReal.ofReal (‖actualVacancyBlock ρ a (actualPalmFullTaggedCoefficients j u) X‖^2)
  have hQ:(∑'n,homogeneousSqMass n (Q n))≤Kq*E:=by
    unfold E
    rw [←ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum (fun n=>hqb (i:ℝ) j n (u n) (hu n) (hcard n))
  have hA:(∑'n,homogeneousSqMass n (A n))≤Kq*(E+W):=
    (actualVacancyDegreeMassContract ρ hρ0 hρ.le a Q).trans (hQ.trans (mul_le_mul_left' le_self_add _))
  have hB:(∑'n,homogeneousSqMass n (B n))≤Kb*(E+W):=
    hbb u hu hcard hE hW (i:ℝ) (by exact_mod_cast hi)
  have hD:(∑'n,homogeneousSqMass n (D n))≤4*W:=by
    have h:(∑'n,homogeneousSqMass n (MV n))=W:=actualVacancyOutputMassDisintegration ρ a V
    rw [←h,←ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro n
    apply (homogeneousSqMass_sub _ _ _).trans
    apply (mul_le_mul_left' (add_le_add_right (actualDegreeBoundedCutoffMass n (p n) (hp n) (hb n) (MV n) (hMV n)) _) 2).trans
    ring_nf
    exact le_rfl
  apply le_trans ?_ (show 2*(2*((∑'n,homogeneousSqMass n (A n))+(∑'n,homogeneousSqMass n (B n)))+(∑'n,homogeneousSqMass n (D n)))≤2*(2*(Kq+Kb)+4)*(E+W) from by
    calc
      _ ≤ 2*(2*(Kq*(E+W)+Kb*(E+W))+4*(E+W)) :=
        mul_le_mul_left' (add_le_add (mul_le_mul_left' (add_le_add hA hB) _) (hD.trans (mul_le_mul_left' le_add_self _))) _
      _ = _ := by ring)
  let Vd:=fun n=>actualPalmTaggedDifference j (fun X=>Fu n X-u n X)
  change (∑' X:Finset Site,ENNReal.ofReal (‖actualVacancyBlock ρ a (fun Y=>Vd Y.card Y) X‖^2))≤_
  rw [←actualVacancyOutputMassDisintegration]
  rw [←ENNReal.tsum_add,←ENNReal.tsum_mul_left,←ENNReal.tsum_add,←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro n
  have he:M Vd n=(fun X=>(A n X+B n X)+D n X):=by
    unfold Vd
    simp_rw [actualPalmTaggedDifferenceSub]
    unfold A B D Q MV M
    rw [actualDegreeOutputSub,actualDegreeOutputSub]
    funext X;ring
  change homogeneousSqMass n (M Vd n)≤_
  rw [he]
  apply (homogeneousSqMass_add n _ _).trans
  exact mul_le_mul_left' (add_le_add_right (homogeneousSqMass_add n _ _) _) _

#print axioms actualPalmVacancyCutoffTrueUniform
end
end ASEPTwoPin
