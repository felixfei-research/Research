import ASEPActualPalmFinitePoissonMarkov
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmBoundedConj (F:ActualPalmBoundedObservable):ActualPalmBoundedObservable:=
  actualPalmBoundedOf (fun η=>star (F η)) ‖F‖ (fun η=>by rw [norm_star];exact lp.norm_apply_le_norm (by simp) F η)

def actualPalmBoundedConstant (c:ℂ):ActualPalmBoundedObservable:=
  actualPalmBoundedOf (fun _=>c) ‖c‖ (fun _=>le_rfl)

theorem actualPalmBoundedFinitePoissonJensen (p:Fin 4→ℝ) (hp:∀i,0≤p i) (S:Fin 4→Finset Site)
    (t:ℝ) (ht:0≤t) (F:ActualPalmBoundedObservable) (η:Site→Bool):
    ‖actualPalmBoundedFiniteSemigroup p hp S t F η‖^2≤
      (actualPalmBoundedFiniteSemigroup p hp S t (actualPalmBoundedNormSquare F) η).re:=by
  let T:=actualPalmBoundedFiniteSemigroup p hp S t
  let c:ℂ:=T F η
  let G:ActualPalmBoundedObservable:=actualPalmBoundedNormSquare F-(star c) • F-c • actualPalmBoundedConj F+
    actualPalmBoundedConstant (‖c‖^2:ℝ)
  have hG:∀ζ,0≤(G ζ).re:=by
    intro ζ
    change 0≤((((‖F ζ‖^2:ℝ):ℂ)-star c*F ζ-c*star (F ζ))+((‖c‖^2:ℝ):ℂ)).re
    simp [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re]
    nlinarith [sq_nonneg ((F ζ).re-c.re),sq_nonneg ((F ζ).im-c.im)]
  have hpG:=actualPalmFiniteArrowPoissonReNonneg p hp S G hG t ht η
  rw [←actualPalmBoundedFiniteSemigroupApply] at hpG
  change 0≤(T G η).re at hpG
  unfold G at hpG
  rw [map_add,map_sub,map_sub,map_smul,map_smul] at hpG
  have hcj:T (actualPalmBoundedConj F) η=star c:=by
    unfold T c
    rw [actualPalmBoundedFiniteSemigroupApply,actualPalmBoundedFiniteSemigroupApply]
    exact actualPalmFiniteArrowPoissonConj p S F t η
  have hconst:T (actualPalmBoundedConstant (‖c‖^2:ℝ)) η=(‖c‖^2:ℝ):=by
    unfold T
    rw [actualPalmBoundedFiniteSemigroupApply]
    exact actualPalmFiniteArrowPoissonConstant p S _ t η
  change 0≤((T (actualPalmBoundedNormSquare F) η-star c*c-c*T (actualPalmBoundedConj F) η)+
    T (actualPalmBoundedConstant (‖c‖^2:ℝ)) η).re at hpG
  rw [hcj,hconst] at hpG
  change ‖c‖^2≤(T (actualPalmBoundedNormSquare F) η).re
  simp [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re] at hpG ⊢
  linarith

theorem actualPalmInfiniteSupPoissonJensen (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (F:actualPalmCylinderSupClosure) (η:Site→Bool):
    ‖(actualPalmInfiniteSupStep ρ hρ hρ1 p hp t ht F:ActualPalmBoundedObservable) η‖^2≤
      ((actualPalmInfiniteSupStep ρ hρ hρ1 p hp t ht (actualPalmSupNormSquare F):ActualPalmBoundedObservable) η).re:=by
  have hF:=
    (actualPalmBoundedEval η).continuous.continuousAt.tendsto.comp (actualPalmInfiniteSupStepLimit ρ hρ hρ1 p hp t ht F)
  have hG:=
    (actualPalmBoundedEval η).continuous.continuousAt.tendsto.comp (actualPalmInfiniteSupStepLimit ρ hρ hρ1 p hp t ht (actualPalmSupNormSquare F))
  exact le_of_tendsto_of_tendsto (hF.norm.pow 2) (Complex.continuous_re.continuousAt.tendsto.comp hG)
    (Filter.Eventually.of_forall (fun n=>actualPalmBoundedFinitePoissonJensen p hp (actualPalmArrowSquareCutoff n) t ht F η))

#print axioms actualPalmBoundedFinitePoissonJensen
#print axioms actualPalmInfiniteSupPoissonJensen
end
end ASEPTwoPin
