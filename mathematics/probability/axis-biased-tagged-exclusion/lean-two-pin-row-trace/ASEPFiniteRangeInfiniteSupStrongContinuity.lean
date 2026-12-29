import ASEPFiniteRangeInfiniteSupFirstJump
import ASEPActualPalmInfiniteSupStrongContinuity
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 2000000

theorem asepFiniteRangeInfiniteSupCylinderIncrementBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (F:actualPalmCylinderSupClosure) (hF:(F:ActualPalmBoundedObservable)∈actualPalmCylinderSubmodule):
    ∃K:ℝ,0≤K∧∀t:ℝ,∀ht:0≤t,t≤1→‖asepFiniteRangeInfiniteSupSemigroup ρ hρ hρ1 D p hp t ht F-F‖≤K*t:=by
  obtain ⟨V,hV⟩:=hF
  obtain ⟨g,hG,hd,he⟩:=actualPalmBoundedCylinderRepresentation ρ hρ hρ1 F V hV
  let s:=Real.sqrt (ρ*(1-ρ))
  let V1:=asepFiniteRangeCylinderSupport D V
  let g1:=asepFiniteRangeCylinderGenerator ρ D p V g
  let V2:=asepFiniteRangeCylinderSupport D V1
  let g2:=asepFiniteRangeCylinderGenerator ρ D p V1 g1
  let M1:=actualPalmCylinderUniformBound ρ s V1 g1
  let M2:=actualPalmCylinderUniformBound ρ s V2 g2
  have hM1:0≤M1:=(norm_nonneg _).trans (actualPalmCylinderUniformBoundEval ρ s V1 g1 (fun _=>false))
  have hM2:0≤M2:=(norm_nonneg _).trans (actualPalmCylinderUniformBoundEval ρ s V2 g2 (fun _=>false))
  refine ⟨M1+M2/2,by positivity,?_⟩
  intro t ht ht1
  rw [←Submodule.norm_coe]
  apply lp.norm_le_of_forall_le (by positivity)
  intro η
  change ‖(asepFiniteRangeInfiniteSupStep ρ hρ hρ1 D p hp t ht F:ActualPalmBoundedObservable) η-(F:ActualPalmBoundedObservable) η‖≤_
  have hq:=asepFiniteRangeInfiniteSupFirstJump ρ hρ hρ1 D p hp hpos F V g hG he t ht η
  dsimp only at hq
  let q:ℂ:=(t:ℂ)*asepFiniteRangePhysicalCylinderGenerator ρ s D p V g η
  have hq1:‖q‖≤t*M1:=by
    unfold q
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
    apply mul_le_mul_of_nonneg_left _ ht
    rw [←asepFiniteRangeCylinderGeneratorEval ρ hρ hρ1 D p V g hG η]
    exact actualPalmCylinderUniformBoundEval ρ s V1 g1 η
  have hq2:‖(asepFiniteRangeInfiniteSupStep ρ hρ hρ1 D p hp t ht F:ActualPalmBoundedObservable) η-(F:ActualPalmBoundedObservable) η-q‖≤M2*t^2/2:=hq
  calc
    _≤‖(asepFiniteRangeInfiniteSupStep ρ hρ hρ1 D p hp t ht F:ActualPalmBoundedObservable) η-(F:ActualPalmBoundedObservable) η-q‖+‖q‖:=by
      simpa only [sub_add_cancel] using norm_add_le ((asepFiniteRangeInfiniteSupStep ρ hρ hρ1 D p hp t ht F:ActualPalmBoundedObservable) η-(F:ActualPalmBoundedObservable) η-q) q
    _≤(M1+M2/2)*t:=by nlinarith [mul_nonneg hM2 (mul_nonneg ht (sub_nonneg.mpr ht1))]

theorem asepFiniteRangeInfiniteSupStrongContinuity (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (F:actualPalmCylinderSupClosure):
    ∀ε:ℝ,0<ε→∃δ:ℝ,0<δ∧∀t:ℝ,∀ht:0≤t,t<δ→‖asepFiniteRangeInfiniteSupSemigroup ρ hρ hρ1 D p hp t ht F-F‖<ε:=by
  intro ε hε
  have hFc:(F:ActualPalmBoundedObservable)∈closure (↑actualPalmCylinderSubmodule:Set ActualPalmBoundedObservable):=by
    simpa only [actualPalmCylinderSupClosure,Submodule.topologicalClosure_coe] using F.property
  obtain ⟨G,hG,hFG⟩:=Metric.mem_closure_iff.mp hFc (ε/4) (by positivity)
  let G' :actualPalmCylinderSupClosure:=⟨G,actualPalmCylinderSubmodule.le_topologicalClosure hG⟩
  have hG':(G':ActualPalmBoundedObservable)∈actualPalmCylinderSubmodule:=hG
  obtain ⟨K,hK,hinc⟩:=asepFiniteRangeInfiniteSupCylinderIncrementBound ρ hρ hρ1 D p hp hpos G' hG'
  refine ⟨min 1 (ε/(4*(K+1))),lt_min (by norm_num) (by positivity),?_⟩
  intro t ht hδ
  let T:=asepFiniteRangeInfiniteSupSemigroup ρ hρ hρ1 D p hp t ht
  have hdist:‖F-G'‖<ε/4:=by simpa only [dist_eq_norm] using hFG
  have h1:‖T F-T G'‖≤‖F-G'‖:=by
    rw [←map_sub]
    exact asepFiniteRangeInfiniteSupStepContract ρ hρ hρ1 D p hp t ht _
  have ht1:t≤1:=(hδ.trans_le (min_le_left _ _)).le
  have hs:t<ε/(4*(K+1)):=hδ.trans_le (min_le_right _ _)
  have he:K*t<ε/4:=by
    have hh: t*(4*(K+1))<ε:=(lt_div_iff₀ (by positivity)).mp hs
    nlinarith
  have h2:‖T G'-G'‖≤K*t:=hinc t ht ht1
  have h3:‖G'-F‖=‖F-G'‖:=norm_sub_rev _ _
  rw [←dist_eq_norm]
  have htri:=dist_triangle4 (T F) (T G') G' F
  simp only [dist_eq_norm] at htri
  exact htri.trans_lt (by linarith)

#print axioms asepFiniteRangeInfiniteSupCylinderIncrementBound
#print axioms asepFiniteRangeInfiniteSupStrongContinuity
end
end ASEPTwoPin
