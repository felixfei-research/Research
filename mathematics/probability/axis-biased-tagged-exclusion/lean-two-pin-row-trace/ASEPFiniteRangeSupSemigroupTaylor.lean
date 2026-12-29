import ASEPFiniteRangeCylinderSupVector
import ASEPActualPalmSupSemigroupTaylor
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
local instance : IsClosed (↑actualPalmCylinderSupClosure:Set ActualPalmBoundedObservable):=
  actualPalmCylinderSubmodule.isClosed_topologicalClosure
local instance : CompleteSpace actualPalmCylinderSupClosure:=IsClosed.completeSpace_coe
set_option maxHeartbeats 1500000

theorem asepFiniteRangeSupCylinderTaylorSummable (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i)
    (V:Finset Site) (m:ℕ) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (hm:V.card≤2*m)
    (M:ℝ) (hM:∀η,‖actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η‖≤M)
    (t:ℝ) (ht:0≤t) (hsmall:(8*(∑i∈D,p i))*t<1):
    Summable (fun k:ℕ=>((t^k/(k.factorial:ℝ):ℝ):ℂ) • asepFiniteRangeSupCylinderPower ρ D p V g k):=by
  let C:=8*(∑i∈D,p i)
  have hC:0≤C:=mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _=>hp i)
  apply ((actualPalmTaylorEnvelopeSummable m (C*t) (mul_nonneg hC ht) hsmall).mul_right M).of_norm_bounded
  intro k
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity:0≤t^k/(k.factorial:ℝ))]
  calc
    _≤(t^k/(k.factorial:ℝ))*((C^k*((m+k).factorial:ℝ)/(m.factorial:ℝ))*M):=
      mul_le_mul_of_nonneg_left (asepFiniteRangeSupCylinderPowerBound ρ hρ hρ1 D p hp V m g hG hm M hM k) (by positivity)
    _=_:=by unfold actualPalmTaylorEnvelope;rw [mul_pow];ring

theorem asepFiniteRangeInfiniteSupSemigroupTaylor (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i)
    (V:Finset Site) (m:ℕ) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (hm:V.card≤2*m)
    (M:ℝ) (hM:∀η,‖actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η‖≤M)
    (t:ℝ) (ht:0≤t) (hsmall:(8*(∑i∈D,p i))*t<1):
    asepFiniteRangeInfiniteSupStep ρ hρ hρ1 D p hp t ht (actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g)=
      ∑'k:ℕ,((t^k/(k.factorial:ℝ):ℝ):ℂ) • asepFiniteRangeSupCylinderPower ρ D p V g k:=by
  let F:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g
  let a:=fun k:ℕ=>((t^k/(k.factorial:ℝ):ℝ):ℂ) • asepFiniteRangeSupCylinderPower ρ D p V g k
  have hs:=asepFiniteRangeSupCylinderTaylorSummable ρ hρ hρ1 D p hp V m g hG hm M hM t ht hsmall
  apply Subtype.ext
  apply lp.ext
  funext η
  let φ:actualPalmCylinderSupClosure→L[ℂ]ℂ:=(actualPalmBoundedEval η).comp actualPalmCylinderSupClosure.subtypeL
  change φ (asepFiniteRangeInfiniteSupStep ρ hρ hρ1 D p hp t ht F)=φ (∑'k,a k)
  rw [φ.map_tsum hs]
  have hsum: (∑'k,φ (a k))=asepFiniteRangeInfiniteLocalTaylor ρ D p V g t η:=by
    unfold asepFiniteRangeInfiniteLocalTaylor
    apply tsum_congr
    intro k
    rfl
  rw [hsum]
  have hlim:= (actualPalmBoundedEval η).continuous.continuousAt.tendsto.comp
    (asepFiniteRangeInfiniteSupStepLimit ρ hρ hρ1 D p hp t ht F)
  have hlim':Tendsto (fun n:ℕ=>asepFiniteRangeFiniteArrowPoisson D p (asepFiniteRangeArrowSquareCutoff n)
      (actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g) t η) atTop
      (𝓝 (φ (asepFiniteRangeInfiniteSupStep ρ hρ hρ1 D p hp t ht F))):=by
    apply hlim.congr'
    filter_upwards with n
    change asepFiniteRangeBoundedFiniteSemigroup D p hp (asepFiniteRangeArrowSquareCutoff n) t F η=_
    rw [asepFiniteRangeBoundedFiniteSemigroupApply]
    rfl
  have hlim2:Tendsto (fun n:ℕ=>asepFiniteRangeFiniteArrowPoisson D p (asepFiniteRangeArrowSquareCutoff n)
      (actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g) t η) atTop
      (𝓝 (asepFiniteRangeInfiniteLocalTaylor ρ D p V g t η)):=by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [asepFiniteRangeArrowCutoffUniformLimit ρ hρ hρ1 D p hp V m g hG hm M hM t ht hsmall ε hε] with n hn
    simpa only [dist_eq_norm] using hn η
  exact tendsto_nhds_unique hlim' hlim2

#print axioms asepFiniteRangeSupCylinderTaylorSummable
#print axioms asepFiniteRangeInfiniteSupSemigroupTaylor
end
end ASEPTwoPin
