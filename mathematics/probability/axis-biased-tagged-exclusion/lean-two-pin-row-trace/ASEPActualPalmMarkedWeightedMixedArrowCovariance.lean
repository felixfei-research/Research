import ASEPActualPalmMarkedMixedTagCoefficientMean
import ASEPActualPalmWeightedRawTagArrowField
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem actualPalmWeightedRawTagGradientInner (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (hG:∀B,¬B⊆V→g B=0)
    (ha:(actualPalmCylinderLp V g hG,actualPalmCylinderGeneratorLp ρ p V g hG)∈(actualPalmCylinderGraph ρ p).topologicalClosure):
    (inner ℂ (actualPalmWeightedRawTagArrowField ρ p k) (actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos _ ha)).re=
       ∑i:Fin 4,(k i:ℝ)*actualPalmPhysicalMixedTagMean ρ hρ hρ1 p i V g:=by
  rw [lp.inner_eq_tsum]
  change (∑' e:ActualPalmArrowIndex,inner ℂ (actualPalmWeightedRawTagArrowCoeff ρ p k e) (actualPalmArrowGradientCoeff ρ p g e)).re=_
  rw [tsum_eq_sum (s:=actualPalmWeightedRawTagArrowSupport) (fun e he=>by rw [actualPalmWeightedRawTagArrowSupportExact ρ p k e he];simp)]
  unfold actualPalmWeightedRawTagArrowSupport
  rw [Finset.sum_biUnion]
  · rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_insert (by intro h;exact (Finset.singleton_ne_empty _) (congrArg (fun e:ActualPalmArrowIndex=>e.2.2) (Finset.mem_singleton.mp h)).symm),Finset.sum_singleton]
    rw [actualPalmPhysicalMixedTagMeanCoefficient ρ hρ hρ1 p i V g hG]
    let j:=actualNearestTagKind i
    let a:=actualNearestLanding i
    let d:=actualPalmTaggedMarkOperator ρ j g
    have hId: (1-(ρ:ℂ))*d ∅-(Real.sqrt (ρ*(1-ρ)):ℂ)*d {a}=d ∅:=by
      have h:=actualVacancyBlock_idempotent ρ hρ.le hρ1.le a (actualPalmTaggedDifference j g) ∅
      have ha':a=squeezeSite (actualPalmDirection j):=actualPalmNearestLandingDirection i
      have hd:actualVacancyBlock ρ a (actualPalmTaggedDifference j g)=d:=by unfold d actualPalmTaggedMarkOperator;rw [ha']
      rw [hd] at h
      rw [actualVacancyBlock_empty ρ a d ∅ (by simp)] at h
      simpa using h
    have hre:=congrArg Complex.re hId
    simp only [Complex.sub_re,Complex.mul_re,Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_im,sub_zero,zero_mul,sub_self] at hre
    simp [actualPalmWeightedRawTagArrowCoeff,actualPalmArrowGradientCoeff,RCLike.inner_apply,Complex.mul_re]
    change Real.sqrt (p i)*(d ∅).re*(Real.sqrt (p i)*(k i:ℝ)*(1-ρ))+
      -(Real.sqrt (p i)*(d {a}).re*(Real.sqrt (p i)*(k i:ℝ)*Real.sqrt (ρ*(1-ρ))))=_
    linear_combination ((k i:ℝ)*(Real.sqrt (p i))^2)*hre+
      ((k i:ℝ)*(d ∅).re)*(Real.sq_sqrt (hp i))
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro e hi hj
    have h1:e.1=i:=by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl <;> rfl
    have h2:e.1=j:=by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hj
      rcases hj with rfl|rfl <;> rfl
    exact hij (h1.symm.trans h2)

#print axioms actualPalmWeightedRawTagGradientInner
end
end ASEPTwoPin
