import ASEPFiniteRangeArrowGradientCylinderExact
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 1000000

theorem asepFiniteRangeArrowGradientCoeffSub (ρ:ℝ) (D:Finset Site) (p:Site→ℝ) (f g:Finset Site→ℂ) (e:ASEPFiniteRangeArrowIndex D):
    asepFiniteRangeArrowGradientCoeff ρ D p (f-g) e=asepFiniteRangeArrowGradientCoeff ρ D p f e-asepFiniteRangeArrowGradientCoeff ρ D p g e:=by
  rcases e with ⟨i,m,B⟩
  unfold asepFiniteRangeArrowGradientCoeff
  rw [←mul_sub]
  congr 1
  cases m with
  | inl x=>
    change actualPalmBulkSiteOperator ρ i.val x (f-g) B=actualPalmBulkSiteOperator ρ i.val x f B-actualPalmBulkSiteOperator ρ i.val x g B
    unfold actualPalmBulkSiteOperator
    split_ifs
    · simp
    · unfold actualBulkDirectedMarkOperator
      let e:=Equiv.swap (squeezeSite x) (squeezeSite (x+i.val))
      have hd:(fun C=>actualCloudPermutation e (f-g) C-(f-g) C)=
          (fun C=>(actualCloudPermutation e f C-f C)-(actualCloudPermutation e g C-g C)):=by
        funext C
        unfold actualCloudPermutation
        simp only [Pi.sub_apply]
        ring
      rw [hd]
      rw [actualBulkDirectedRateSub]
  | inr u=>
    unfold asepFiniteRangeTagMark
    have h:actualCylinderPermutationDifference (asepFiniteRangePalmEquiv i.val) (f-g)=fun C=>actualCylinderPermutationDifference (asepFiniteRangePalmEquiv i.val) f C-
      actualCylinderPermutationDifference (asepFiniteRangePalmEquiv i.val) g C:=by
      funext C
      simp only [actualCylinderPermutationDifference,actualCloudPermutation,Pi.sub_apply]
      ring
    rw [h,actualVacancyBlockSub]

theorem asepFiniteRangeTagOperatorRowContinuous (ρ:ℝ) (z:Site) (B:Finset Site):
    Continuous (fun f:GlobalCloudL2=>asepFiniteRangeTagMark ρ z f B):=by
  unfold asepFiniteRangeTagMark
  apply actualPalmVacancyRowContinuous (B:=(0,0))
  intro C
  unfold actualCylinderPermutationDifference actualCloudPermutation
  exact ((actualPalmL2CoeffEval _).continuous).sub ((actualPalmL2CoeffEval _).continuous)

theorem asepFiniteRangeArrowGradientCoeffContinuous (ρ:ℝ) (D:Finset Site) (p:Site→ℝ) (e:ASEPFiniteRangeArrowIndex D):
    Continuous (fun g:GlobalCloudL2=>asepFiniteRangeArrowGradientCoeff ρ D p g e):=by
  rcases e with ⟨i,m,B⟩
  cases m with
  | inl x=>
    exact continuous_const.mul (actualPalmBulkOperatorRowContinuous ρ i.val x B)
  | inr u=>
    exact continuous_const.mul (asepFiniteRangeTagOperatorRowContinuous ρ i.val B)

theorem asepFiniteRangeArrowGradientClosedGraphMassUpper (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (a:GlobalCloudL2×GlobalCloudL2)
    (ha:a∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure):
    (∑'e:ASEPFiniteRangeArrowIndex D,ENNReal.ofReal (‖asepFiniteRangeArrowGradientCoeff ρ D p a.1 e‖^2))≤
      ENNReal.ofReal (2*actualPalmGraphEnergy a):=by
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro S
  let K:Set (GlobalCloudL2×GlobalCloudL2):={q| (∑e∈S,ENNReal.ofReal (‖asepFiniteRangeArrowGradientCoeff ρ D p q.1 e‖^2))≤
      ENNReal.ofReal (2*actualPalmGraphEnergy q)}
  have hK:IsClosed K:=by
    apply isClosed_le
    · apply continuous_finset_sum
      intro e _
      exact ENNReal.continuous_ofReal.comp (((asepFiniteRangeArrowGradientCoeffContinuous ρ D p e).comp continuous_fst).norm.pow 2)
    · exact ENNReal.continuous_ofReal.comp (continuous_const.mul (Complex.continuous_re.comp (continuous_fst.inner continuous_snd)).neg)
  have hsub:(↑(asepFiniteRangeCylinderGraph ρ D p):Set (GlobalCloudL2×GlobalCloudL2))⊆K:=by
    intro q hq
    obtain ⟨V,g,hG,rfl⟩:=asepFiniteRangeCylinderGraphExactPair ρ hρ hρ1 D hD p hp hpos q hq
    change (∑e∈S,ENNReal.ofReal (‖asepFiniteRangeArrowGradientCoeff ρ D p g e‖^2))≤ _
    apply (ENNReal.sum_le_tsum _).trans
    rw [asepFiniteRangeArrowGradientCylinderMass ρ hρ hρ1 D hD p hp V g hG]
    unfold actualPalmGraphEnergy
    simp
  exact closure_minimal hsub hK (by simpa only [←Submodule.topologicalClosure_coe] using ha)

#print axioms asepFiniteRangeArrowGradientCoeffSub
#print axioms asepFiniteRangeArrowGradientCoeffContinuous
#print axioms asepFiniteRangeArrowGradientClosedGraphMassUpper
end
end ASEPTwoPin
