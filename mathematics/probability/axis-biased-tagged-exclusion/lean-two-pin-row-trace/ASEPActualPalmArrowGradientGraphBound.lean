import ASEPActualPalmArrowGradientCylinderExact
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 1000000

theorem actualPalmArrowGradientCoeffSub (ρ:ℝ) (p:Fin 4→ℝ) (f g:Finset Site→ℂ) (e:ActualPalmArrowIndex):
    actualPalmArrowGradientCoeff ρ p (f-g) e=actualPalmArrowGradientCoeff ρ p f e-actualPalmArrowGradientCoeff ρ p g e:=by
  rcases e with ⟨i,m,B⟩
  unfold actualPalmArrowGradientCoeff
  rw [←mul_sub]
  congr 1
  cases m with
  | inl x=>
    change actualPalmBulkSiteOperator ρ (actualPalmDirection (actualNearestTagKind i)) x (f-g) B=actualPalmBulkSiteOperator ρ (actualPalmDirection (actualNearestTagKind i)) x f B-actualPalmBulkSiteOperator ρ (actualPalmDirection (actualNearestTagKind i)) x g B
    unfold actualPalmBulkSiteOperator
    split_ifs
    · simp
    · unfold actualBulkDirectedMarkOperator
      let e:=Equiv.swap (squeezeSite x) (squeezeSite (x+actualPalmDirection (actualNearestTagKind i)))
      have hd:(fun C=>actualCloudPermutation e (f-g) C-(f-g) C)=
          (fun C=>(actualCloudPermutation e f C-f C)-(actualCloudPermutation e g C-g C)):=by
        funext C
        unfold actualCloudPermutation
        simp only [Pi.sub_apply]
        ring
      rw [hd]
      rw [actualBulkDirectedRateSub]
  | inr u=>
    unfold actualPalmTaggedMarkOperator
    have h:actualPalmTaggedDifference (actualNearestTagKind i) (f-g)=fun C=>actualPalmTaggedDifference (actualNearestTagKind i) f C-
      actualPalmTaggedDifference (actualNearestTagKind i) g C:=by
      funext C
      simp only [actualPalmTaggedDifferenceExact,actualCloudPermutation,Pi.sub_apply]
      ring
    rw [h,actualVacancyBlockSub]

theorem actualPalmArrowGradientCoeffContinuous (ρ:ℝ) (p:Fin 4→ℝ) (e:ActualPalmArrowIndex):
    Continuous (fun g:GlobalCloudL2=>actualPalmArrowGradientCoeff ρ p g e):=by
  rcases e with ⟨i,m,B⟩
  cases m with
  | inl x=>
    exact continuous_const.mul (actualPalmBulkOperatorRowContinuous ρ (actualPalmDirection (actualNearestTagKind i)) x B)
  | inr u=>
    exact continuous_const.mul (actualPalmTagOperatorRowContinuous ρ (actualNearestTagKind i) B)

theorem actualPalmArrowGradientClosedGraphMassUpper (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (a:GlobalCloudL2×GlobalCloudL2)
    (ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure):
    (∑'e:ActualPalmArrowIndex,ENNReal.ofReal (‖actualPalmArrowGradientCoeff ρ p a.1 e‖^2))≤
      ENNReal.ofReal (2*actualPalmGraphEnergy a):=by
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro S
  let K:Set (GlobalCloudL2×GlobalCloudL2):={q| (∑e∈S,ENNReal.ofReal (‖actualPalmArrowGradientCoeff ρ p q.1 e‖^2))≤
      ENNReal.ofReal (2*actualPalmGraphEnergy q)}
  have hK:IsClosed K:=by
    apply isClosed_le
    · apply continuous_finset_sum
      intro e _
      exact ENNReal.continuous_ofReal.comp (((actualPalmArrowGradientCoeffContinuous ρ p e).comp continuous_fst).norm.pow 2)
    · exact ENNReal.continuous_ofReal.comp (continuous_const.mul (Complex.continuous_re.comp (continuous_fst.inner continuous_snd)).neg)
  have hsub:(↑(actualPalmCylinderGraph ρ p):Set (GlobalCloudL2×GlobalCloudL2))⊆K:=by
    intro q hq
    obtain ⟨V,g,hG,rfl⟩:=actualPalmCylinderGraphExactPair ρ hρ hρ1 p hp hpos q hq
    change (∑e∈S,ENNReal.ofReal (‖actualPalmArrowGradientCoeff ρ p g e‖^2))≤ _
    apply (ENNReal.sum_le_tsum _).trans
    rw [actualPalmArrowGradientCylinderMass ρ hρ hρ1 p hp V g hG]
    unfold actualPalmGraphEnergy
    simp
  exact closure_minimal hsub hK (by simpa only [←Submodule.topologicalClosure_coe] using ha)

#print axioms actualPalmArrowGradientCoeffSub
#print axioms actualPalmArrowGradientCoeffContinuous
#print axioms actualPalmArrowGradientClosedGraphMassUpper
end
end ASEPTwoPin
