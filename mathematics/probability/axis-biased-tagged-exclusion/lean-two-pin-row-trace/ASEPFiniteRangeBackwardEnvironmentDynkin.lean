import ASEPFiniteRangeReversedIntervalIntegralExact
import ASEPActualPalmBackwardEnvironmentDynkin
import ASEPFiniteRangeMarkedEnvironmentMartingaleExactEnergy
open scoped NNReal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1500000

theorem asepFiniteRangeReflectRatePositiveSum (D:Finset Site) (hSym:∀z,-z∈D↔z∈D) (p:Site→ℝ) (hpos:0<∑z∈D,p z):0<∑z∈D,p (-z):=by
  have hImage:D.image (fun z=>-z)=D:=by
    ext z
    constructor
    · rintro hz; obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz; exact (hSym x).2 hx
    · intro hz; exact Finset.mem_image.mpr ⟨-z,(hSym z).2 hz,neg_neg z⟩
  have HH:∑z∈D,p (-z)=∑z∈D,p z:=by
    calc
      _=∑z∈D.image (fun z=>-z),p z:=by rw [Finset.sum_image (fun a _ b _ he=>neg_injective he)]
      _=_:=by rw [hImage]
  simpa only [HH] using hpos

def asepFiniteRangeBackwardEnvDynkin (D:Finset Site) (ρ:ℝ) (p:Site→ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (r s:NNReal) (a:(ASEPFiniteRangeMarkedRealTimePath D)):ℝ:=
  let F:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g
  let G:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) (asepFiniteRangeCylinderSupport D V)
    (asepFiniteRangeCylinderGenerator ρ D (fun z=>p (-z)) V g)
  asepFiniteRangeMarkedEnvRealObs D F a (r-s)-asepFiniteRangeMarkedEnvRealObs D F a r-
    ∫v in ((r:ℝ)-(s:ℝ))..(r:ℝ),asepFiniteRangeMarkedEnvRealObs D G a v.toNNReal

theorem asepFiniteRangeIntervalDynkinForwardAE (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (r s:NNReal) (hs:s≤r):
    let F:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g
    let G:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)
    ∀ᵐa ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,
      actualPalmIntervalDynkin F G r s hs (asepFiniteRangeMarkedEnvIntervalPath D r a)=asepFiniteRangeMarkedEnvMartingale D ρ p V g s a:=by
  dsimp only
  filter_upwards [asepFiniteRangeActualIntervalObservableIntegralExactAE D ρ hρ hρ1 p hp hpos (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g) r s hs,
    asepFiniteRangeMarkedAdaptedEnvCylinderIntegralExactAllAE D ρ hρ hρ1 p hp hpos (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)] with a h1 h2
  unfold actualPalmIntervalDynkin asepFiniteRangeMarkedEnvMartingale
  dsimp only
  rw [h1,h2 s,asepFiniteRangeMarkedEnvCylinderEval,asepFiniteRangeMarkedEnvCylinderEval]
  congr 1
  unfold asepFiniteRangeMarkedSupIntegrated asepFiniteRangeMarkedEnvRealObs
  simp only [zero_add]
  apply intervalIntegral.integral_congr
  intro v _
  dsimp only
  rw [asepFiniteRangeMarkedEnvCylinderEval]
  rfl

theorem asepFiniteRangeIntervalDynkinBackwardAE (D:Finset Site) (hD:∀z∈D,z≠0) (hSym:∀z,-z∈D↔z∈D) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (r s:NNReal) (hs:s≤r):
    let F:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g
    let G:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) (asepFiniteRangeCylinderSupport D V)
      (asepFiniteRangeCylinderGenerator ρ D (fun z=>p (-z)) V g)
    ∀ᵐa ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,
      actualPalmIntervalDynkin F G r s hs (asepFiniteRangeMarkedEnvReversedIntervalPath D r a)=asepFiniteRangeBackwardEnvDynkin D ρ p V g r s a:=by
  dsimp only
  filter_upwards [asepFiniteRangeReversedIntervalObservableIntegralExactAE D hD hSym ρ hρ hρ1 p hp hpos (asepFiniteRangeCylinderSupport D V)
    (asepFiniteRangeCylinderGenerator ρ D (fun z=>p (-z)) V g) r s hs] with a h
  unfold actualPalmIntervalDynkin asepFiniteRangeBackwardEnvDynkin
  rw [h]
  unfold actualPalmIntervalEval asepFiniteRangeMarkedEnvReversedIntervalPath asepFiniteRangeMarkedEnvRealObs
  simp only [tsub_zero]

theorem asepFiniteRangeBackwardDynkinCountableLaw (D:Finset Site) (hD:∀z∈D,z≠0) (hSym:∀z,-z∈D↔z∈D) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (r:NNReal) (times:ℕ→NNReal) (ht:∀n,times n≤r):
    Measure.map (fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun n=>asepFiniteRangeBackwardEnvDynkin D ρ p V g r (times n) a)
      (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=
    Measure.map (fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun n=>asepFiniteRangeMarkedEnvMartingale D ρ (fun z=>p (-z)) V g (times n) a)
      (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 (fun z=>p (-z)) (fun z=>hp _)):=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let ν:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 (fun z=>p (-z)) (fun z=>hp _)
  let F:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g
  let G:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) (asepFiniteRangeCylinderSupport D V)
    (asepFiniteRangeCylinderGenerator ρ D (fun z=>p (-z)) V g)
  let H:=fun b:ActualPalmIntervalPath r=>fun n=>actualPalmIntervalDynkin F G r (times n) (ht n) b
  have hH:Measurable H:=measurable_pi_lambda _ fun n=>actualPalmIntervalDynkinMeasurable F G r _ _
  have HA:Measure.map (fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun n=>asepFiniteRangeBackwardEnvDynkin D ρ p V g r (times n) a) μ=
      Measure.map (H∘asepFiniteRangeMarkedEnvReversedIntervalPath D r) μ:=by
    apply Measure.map_congr
    have HA':∀ᵐa ∂μ,∀n:ℕ,H (asepFiniteRangeMarkedEnvReversedIntervalPath D r a) n=asepFiniteRangeBackwardEnvDynkin D ρ p V g r (times n) a:=by
      rw [ae_all_iff]
      exact fun n=>asepFiniteRangeIntervalDynkinBackwardAE D hD hSym ρ hρ hρ1 p hp hpos V g r (times n) (ht n)
    filter_upwards [HA'] with a ha
    funext n
    exact (ha n).symm
  have HB:Measure.map (fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun n=>asepFiniteRangeMarkedEnvMartingale D ρ (fun z=>p (-z)) V g (times n) a) ν=
      Measure.map (H∘asepFiniteRangeMarkedEnvIntervalPath D r) ν:=by
    apply Measure.map_congr
    have HB':∀ᵐa ∂ν,∀n:ℕ,H (asepFiniteRangeMarkedEnvIntervalPath D r a) n=asepFiniteRangeMarkedEnvMartingale D ρ (fun z=>p (-z)) V g (times n) a:=by
      rw [ae_all_iff]
      exact fun n=>asepFiniteRangeIntervalDynkinForwardAE D ρ hρ hρ1 (fun z=>p (-z)) (fun z=>hp _)
        (asepFiniteRangeReflectRatePositiveSum D hSym p hpos) V g r (times n) (ht n)
    filter_upwards [HB'] with a ha
    funext n
    exact (ha n).symm
  rw [HA,HB,←Measure.map_map hH (asepFiniteRangeMarkedEnvReversedIntervalPathMeasurable D r),
    ←Measure.map_map hH (asepFiniteRangeMarkedEnvIntervalPathMeasurable D r),asepFiniteRangeMarkedEnvIntervalTimeReversal D hD hSym ρ hρ hρ1 p hp hpos r]

#print axioms asepFiniteRangeIntervalDynkinForwardAE
#print axioms asepFiniteRangeIntervalDynkinBackwardAE
#print axioms asepFiniteRangeBackwardDynkinCountableLaw
end
end ASEPTwoPin
