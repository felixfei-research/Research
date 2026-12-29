import ASEPFiniteRangeInfiniteSupStrongContinuity
import ASEPActualPalmHilbertSemigroupLaws
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem asepFiniteRangeHilbertSemigroupZero (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀i,0≤p i):
    asepFiniteRangeHilbertSemigroup ρ hρ hρ1 D hD p hp 0 le_rfl=1:=by
  apply ContinuousLinearMap.ext
  intro f
  refine (actualPalmSupL2RangeInclusionDense ρ hρ hρ1).induction_on (p:=fun f=>asepFiniteRangeHilbertSemigroup ρ hρ hρ1 D hD p hp 0 le_rfl f=f) f ?_ ?_
  · exact isClosed_eq (asepFiniteRangeHilbertSemigroup ρ hρ hρ1 D hD p hp 0 le_rfl).continuous continuous_id
  · intro g
    obtain ⟨F,hF⟩:=g.property
    change actualPalmSupClosureL2Map ρ hρ hρ1 F=(g:GlobalCloudL2) at hF
    change asepFiniteRangeHilbertSemigroup ρ hρ hρ1 D hD p hp 0 le_rfl (g:GlobalCloudL2)=g
    rw [←hF,asepFiniteRangeHilbertSemigroupIntertwine,asepFiniteRangeInfiniteSupSemigroupZero,ContinuousLinearMap.one_apply]

theorem asepFiniteRangeHilbertSemigroupAdd (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀i,0≤p i)
    (t u:ℝ) (ht:0≤t) (hu:0≤u):
    asepFiniteRangeHilbertSemigroup ρ hρ hρ1 D hD p hp (t+u) (add_nonneg ht hu)=
      asepFiniteRangeHilbertSemigroup ρ hρ hρ1 D hD p hp t ht * asepFiniteRangeHilbertSemigroup ρ hρ hρ1 D hD p hp u hu:=by
  apply ContinuousLinearMap.ext
  intro f
  refine (actualPalmSupL2RangeInclusionDense ρ hρ hρ1).induction_on (p:=fun f=>
    asepFiniteRangeHilbertSemigroup ρ hρ hρ1 D hD p hp (t+u) (add_nonneg ht hu) f=
      (asepFiniteRangeHilbertSemigroup ρ hρ hρ1 D hD p hp t ht*asepFiniteRangeHilbertSemigroup ρ hρ hρ1 D hD p hp u hu) f) f ?_ ?_
  · exact isClosed_eq (asepFiniteRangeHilbertSemigroup ρ hρ hρ1 D hD p hp (t+u) (add_nonneg ht hu)).continuous
      (asepFiniteRangeHilbertSemigroup ρ hρ hρ1 D hD p hp t ht*asepFiniteRangeHilbertSemigroup ρ hρ hρ1 D hD p hp u hu).continuous
  · intro g
    obtain ⟨F,hF⟩:=g.property
    change actualPalmSupClosureL2Map ρ hρ hρ1 F=(g:GlobalCloudL2) at hF
    change asepFiniteRangeHilbertSemigroup ρ hρ hρ1 D hD p hp (t+u) (add_nonneg ht hu) (g:GlobalCloudL2)=
      (asepFiniteRangeHilbertSemigroup ρ hρ hρ1 D hD p hp t ht*asepFiniteRangeHilbertSemigroup ρ hρ hρ1 D hD p hp u hu) (g:GlobalCloudL2)
    rw [←hF,ContinuousLinearMap.mul_apply,asepFiniteRangeHilbertSemigroupIntertwine,asepFiniteRangeHilbertSemigroupIntertwine,
      asepFiniteRangeHilbertSemigroupIntertwine,asepFiniteRangeInfiniteSupSemigroupAdd,ContinuousLinearMap.mul_apply]

theorem asepFiniteRangeHilbertSemigroupStrongZero (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (f:GlobalCloudL2):
    ∀ε:ℝ,0<ε→∃δ:ℝ,0<δ∧∀t:ℝ,∀ht:0≤t,t<δ→‖asepFiniteRangeHilbertSemigroup ρ hρ hρ1 D hD p hp t ht f-f‖<ε:=by
  intro ε hε
  obtain ⟨g,hfg⟩:=Metric.denseRange_iff.mp (actualPalmSupL2RangeInclusionDense ρ hρ hρ1) f (ε/4) (by positivity)
  obtain ⟨F,hF⟩:=g.property
  change actualPalmSupClosureL2Map ρ hρ hρ1 F=(g:GlobalCloudL2) at hF
  have hfg':‖f-actualPalmSupClosureL2Map ρ hρ hρ1 F‖<ε/4:=by rw [hF];exact hfg
  obtain ⟨δ,hδ,hinc⟩:=asepFiniteRangeInfiniteSupStrongContinuity ρ hρ hρ1 D p hp hpos F (ε/4) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro t ht htt
  let T:=asepFiniteRangeHilbertSemigroup ρ hρ hρ1 D hD p hp t ht
  let J:=actualPalmSupClosureL2Map ρ hρ hρ1
  have h1:‖T f-T (J F)‖≤‖f-J F‖:=by
    rw [←map_sub]
    exact asepFiniteRangeHilbertSemigroupContract ρ hρ hρ1 D hD p hp t ht _
  have h2:‖T (J F)-J F‖<ε/4:=by
    unfold T J
    rw [asepFiniteRangeHilbertSemigroupIntertwine,←map_sub]
    exact (actualPalmSupClosureL2MapContract ρ hρ hρ1 _).trans_lt (hinc t ht htt)
  have h3:‖J F-f‖=‖f-J F‖:=norm_sub_rev _ _
  have htri:=dist_triangle4 (T f) (T (J F)) (J F) f
  simp only [dist_eq_norm] at htri
  exact htri.trans_lt (by linarith)

def asepFiniteRangeHilbertSemigroupReal (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀i,0≤p i)
    (t:ℝ):GlobalCloudL2→L[ℂ]GlobalCloudL2:=
  if ht:0≤t then asepFiniteRangeHilbertSemigroup ρ hρ hρ1 D hD p hp t ht else 1

theorem asepFiniteRangeHilbertSemigroupRealEq (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t):
    asepFiniteRangeHilbertSemigroupReal ρ hρ hρ1 D hD p hp t=asepFiniteRangeHilbertSemigroup ρ hρ hρ1 D hD p hp t ht:=dif_pos ht

#print axioms asepFiniteRangeHilbertSemigroupZero
#print axioms asepFiniteRangeHilbertSemigroupAdd
#print axioms asepFiniteRangeHilbertSemigroupStrongZero
end
end ASEPTwoPin
