import ASEPActualPalmHilbertSemigroup
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmHilbertSemigroupZero (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i):
    actualPalmHilbertSemigroup ρ hρ hρ1 p hp 0 le_rfl=1:=by
  apply ContinuousLinearMap.ext
  intro f
  refine (actualPalmSupL2RangeInclusionDense ρ hρ hρ1).induction_on (p:=fun f=>actualPalmHilbertSemigroup ρ hρ hρ1 p hp 0 le_rfl f=f) f ?_ ?_
  · exact isClosed_eq (actualPalmHilbertSemigroup ρ hρ hρ1 p hp 0 le_rfl).continuous continuous_id
  · intro g
    obtain ⟨F,hF⟩:=g.property
    change actualPalmSupClosureL2Map ρ hρ hρ1 F=(g:GlobalCloudL2) at hF
    change actualPalmHilbertSemigroup ρ hρ hρ1 p hp 0 le_rfl (g:GlobalCloudL2)=g
    rw [←hF,actualPalmHilbertSemigroupIntertwine,actualPalmInfiniteSupSemigroupZero,ContinuousLinearMap.one_apply]

theorem actualPalmHilbertSemigroupAdd (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t u:ℝ) (ht:0≤t) (hu:0≤u):
    actualPalmHilbertSemigroup ρ hρ hρ1 p hp (t+u) (add_nonneg ht hu)=
      actualPalmHilbertSemigroup ρ hρ hρ1 p hp t ht * actualPalmHilbertSemigroup ρ hρ hρ1 p hp u hu:=by
  apply ContinuousLinearMap.ext
  intro f
  refine (actualPalmSupL2RangeInclusionDense ρ hρ hρ1).induction_on (p:=fun f=>
    actualPalmHilbertSemigroup ρ hρ hρ1 p hp (t+u) (add_nonneg ht hu) f=
      (actualPalmHilbertSemigroup ρ hρ hρ1 p hp t ht*actualPalmHilbertSemigroup ρ hρ hρ1 p hp u hu) f) f ?_ ?_
  · exact isClosed_eq (actualPalmHilbertSemigroup ρ hρ hρ1 p hp (t+u) (add_nonneg ht hu)).continuous
      (actualPalmHilbertSemigroup ρ hρ hρ1 p hp t ht*actualPalmHilbertSemigroup ρ hρ hρ1 p hp u hu).continuous
  · intro g
    obtain ⟨F,hF⟩:=g.property
    change actualPalmSupClosureL2Map ρ hρ hρ1 F=(g:GlobalCloudL2) at hF
    change actualPalmHilbertSemigroup ρ hρ hρ1 p hp (t+u) (add_nonneg ht hu) (g:GlobalCloudL2)=
      (actualPalmHilbertSemigroup ρ hρ hρ1 p hp t ht*actualPalmHilbertSemigroup ρ hρ hρ1 p hp u hu) (g:GlobalCloudL2)
    rw [←hF,ContinuousLinearMap.mul_apply,actualPalmHilbertSemigroupIntertwine,actualPalmHilbertSemigroupIntertwine,
      actualPalmHilbertSemigroupIntertwine,actualPalmInfiniteSupSemigroupAdd,ContinuousLinearMap.mul_apply]

theorem actualPalmHilbertSemigroupStrongZero (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (f:GlobalCloudL2):
    ∀ε:ℝ,0<ε→∃δ:ℝ,0<δ∧∀t:ℝ,∀ht:0≤t,t<δ→‖actualPalmHilbertSemigroup ρ hρ hρ1 p hp t ht f-f‖<ε:=by
  intro ε hε
  obtain ⟨g,hfg⟩:=Metric.denseRange_iff.mp (actualPalmSupL2RangeInclusionDense ρ hρ hρ1) f (ε/4) (by positivity)
  obtain ⟨F,hF⟩:=g.property
  change actualPalmSupClosureL2Map ρ hρ hρ1 F=(g:GlobalCloudL2) at hF
  have hfg':‖f-actualPalmSupClosureL2Map ρ hρ hρ1 F‖<ε/4:=by rw [hF];exact hfg
  obtain ⟨δ,hδ,hinc⟩:=actualPalmInfiniteSupStrongContinuity ρ hρ hρ1 p hp hpos F (ε/4) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro t ht htt
  let T:=actualPalmHilbertSemigroup ρ hρ hρ1 p hp t ht
  let J:=actualPalmSupClosureL2Map ρ hρ hρ1
  have h1:‖T f-T (J F)‖≤‖f-J F‖:=by
    rw [←map_sub]
    exact actualPalmHilbertSemigroupContract ρ hρ hρ1 p hp t ht _
  have h2:‖T (J F)-J F‖<ε/4:=by
    unfold T J
    rw [actualPalmHilbertSemigroupIntertwine,←map_sub]
    exact (actualPalmSupClosureL2MapContract ρ hρ hρ1 _).trans_lt (hinc t ht htt)
  have h3:‖J F-f‖=‖f-J F‖:=norm_sub_rev _ _
  have htri:=dist_triangle4 (T f) (T (J F)) (J F) f
  simp only [dist_eq_norm] at htri
  exact htri.trans_lt (by linarith)

def actualPalmHilbertSemigroupReal (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t:ℝ):GlobalCloudL2→L[ℂ]GlobalCloudL2:=
  if ht:0≤t then actualPalmHilbertSemigroup ρ hρ hρ1 p hp t ht else 1

theorem actualPalmHilbertSemigroupRealEq (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t):
    actualPalmHilbertSemigroupReal ρ hρ hρ1 p hp t=actualPalmHilbertSemigroup ρ hρ hρ1 p hp t ht:=dif_pos ht

#print axioms actualPalmHilbertSemigroupZero
#print axioms actualPalmHilbertSemigroupAdd
#print axioms actualPalmHilbertSemigroupStrongZero
end
end ASEPTwoPin
