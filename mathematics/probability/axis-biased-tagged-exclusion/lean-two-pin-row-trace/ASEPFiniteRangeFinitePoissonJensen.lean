import ASEPFiniteRangeInvariantSupMeanAllTime
import ASEPActualPalmFinitePoissonJensen
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem asepFiniteRangeBoundedFinitePoissonJensen (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (S:Site→Finset Site)
    (t:ℝ) (ht:0≤t) (F:ActualPalmBoundedObservable) (η:Site→Bool):
    ‖asepFiniteRangeBoundedFiniteSemigroup D p hp S t F η‖^2≤
      (asepFiniteRangeBoundedFiniteSemigroup D p hp S t (actualPalmBoundedNormSquare F) η).re:=by
  let T:=asepFiniteRangeBoundedFiniteSemigroup D p hp S t
  let c:ℂ:=T F η
  let G:ActualPalmBoundedObservable:=actualPalmBoundedNormSquare F-(star c) • F-c • actualPalmBoundedConj F+
    actualPalmBoundedConstant (‖c‖^2:ℝ)
  have hG:∀ζ,0≤(G ζ).re:=by
    intro ζ
    change 0≤((((‖F ζ‖^2:ℝ):ℂ)-star c*F ζ-c*star (F ζ))+((‖c‖^2:ℝ):ℂ)).re
    simp [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re]
    nlinarith [sq_nonneg ((F ζ).re-c.re),sq_nonneg ((F ζ).im-c.im)]
  have hpG:=asepFiniteRangeFiniteArrowPoissonReNonneg D p hp S G hG t ht η
  rw [←asepFiniteRangeBoundedFiniteSemigroupApply] at hpG
  change 0≤(T G η).re at hpG
  unfold G at hpG
  rw [map_add,map_sub,map_sub,map_smul,map_smul] at hpG
  have hcj:T (actualPalmBoundedConj F) η=star c:=by
    unfold T c
    rw [asepFiniteRangeBoundedFiniteSemigroupApply,asepFiniteRangeBoundedFiniteSemigroupApply]
    exact asepFiniteRangeFiniteArrowPoissonConj D p S F t η
  have hconst:T (actualPalmBoundedConstant (‖c‖^2:ℝ)) η=(‖c‖^2:ℝ):=by
    unfold T
    rw [asepFiniteRangeBoundedFiniteSemigroupApply]
    exact asepFiniteRangeFiniteArrowPoissonConstant D p S _ t η
  change 0≤((T (actualPalmBoundedNormSquare F) η-star c*c-c*T (actualPalmBoundedConj F) η)+
    T (actualPalmBoundedConstant (‖c‖^2:ℝ)) η).re at hpG
  rw [hcj,hconst] at hpG
  change ‖c‖^2≤(T (actualPalmBoundedNormSquare F) η).re
  simp [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re] at hpG ⊢
  linarith

theorem asepFiniteRangeInfiniteSupPoissonJensen (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (F:actualPalmCylinderSupClosure) (η:Site→Bool):
    ‖(asepFiniteRangeInfiniteSupStep ρ hρ hρ1 D p hp t ht F:ActualPalmBoundedObservable) η‖^2≤
      ((asepFiniteRangeInfiniteSupStep ρ hρ hρ1 D p hp t ht (actualPalmSupNormSquare F):ActualPalmBoundedObservable) η).re:=by
  have hF:=
    (actualPalmBoundedEval η).continuous.continuousAt.tendsto.comp (asepFiniteRangeInfiniteSupStepLimit ρ hρ hρ1 D p hp t ht F)
  have hG:=
    (actualPalmBoundedEval η).continuous.continuousAt.tendsto.comp (asepFiniteRangeInfiniteSupStepLimit ρ hρ hρ1 D p hp t ht (actualPalmSupNormSquare F))
  exact le_of_tendsto_of_tendsto (hF.norm.pow 2) (Complex.continuous_re.continuousAt.tendsto.comp hG)
    (Filter.Eventually.of_forall (fun n=>asepFiniteRangeBoundedFinitePoissonJensen D p hp (asepFiniteRangeArrowSquareCutoff n) t ht F η))

#print axioms asepFiniteRangeBoundedFinitePoissonJensen
#print axioms asepFiniteRangeInfiniteSupPoissonJensen
end
end ASEPTwoPin
