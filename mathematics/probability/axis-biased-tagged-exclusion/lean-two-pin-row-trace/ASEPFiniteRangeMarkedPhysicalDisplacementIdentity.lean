import ASEPFiniteRangeMarkedTaggedKVCorrectedLimitBracketFull
import ASEPActualPalmMarkedPhysicalDisplacementIdentity
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def asepFiniteRangeMarkedAxisDisplacement (D:Finset Site) (k:Fin 2) (T:NNReal) (a:(ASEPFiniteRangeMarkedRealTimePath D)):ℝ:=
  ∑i:{z:Site // z∈D},(actualPalmSiteAxis k i.val:ℝ)*(asepFiniteRangeMarkedCountRegularization D a T i:ℝ)

def asepFiniteRangeMarkedCenteredAxisDisplacement (D:Finset Site) (ρ:ℝ) (p:Site→ℝ) (k:Fin 2) (T:NNReal) (a:(ASEPFiniteRangeMarkedRealTimePath D)):ℝ:=
  asepFiniteRangeMarkedAxisDisplacement D k T a-(T:ℝ)*(1-ρ)*asepFiniteRangeRateMean D p k

theorem asepFiniteRangeMarkedPhysicalTagRateEval (D:Finset Site) (p:Site→ℝ) (i:{z:Site // z∈D}) (u:(ASEPFiniteRangeMarkedState D)):
    asepFiniteRangeMarkedRate D p i u=p i*(1-actualBulkOccupancy (u.1 (squeezeSite i.val))):=by
  unfold asepFiniteRangeMarkedRate asepFiniteRangeArrowGate
  dsimp only
  cases h:u.1 (squeezeSite i.val) <;> simp [h,actualBulkOccupancy]

theorem asepFiniteRangeMarkedCenteredDriftCylinderEval (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (k:Fin 2) (u:(ASEPFiniteRangeMarkedState D)):
    ((asepFiniteRangeMarkedEnvCylinder D ρ (D.image squeezeSite) (asepFiniteRangeDriftCloud ρ D p k)).1 u).re=
      (∑i:{z:Site // z∈D},(actualPalmSiteAxis k i.val:ℝ)*asepFiniteRangeMarkedRate D p i u)-(1-ρ)*asepFiniteRangeRateMean D p k:=by
  rw [asepFiniteRangeMarkedEnvCylinderEval,asepFiniteRangeDriftCloudPhysicalEval ρ hρ hρ1 D p k,Complex.ofReal_re]
  congr 1
  rw [←Finset.sum_attach (s:=D),Finset.attach_eq_univ]
  apply Finset.sum_congr rfl
  intro i _
  rw [asepFiniteRangeMarkedPhysicalTagRateEval]
  ring

theorem asepFiniteRangeMarkedCenteredAxisDisplacementRawDriftAE (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (k:Fin 2):
    ∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀T:NNReal,
      asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p k T a=
      asepFiniteRangeMarkedAxisRawMartingale D p k T a+
      asepFiniteRangeMarkedSupIntegrated D (asepFiniteRangeMarkedEnvCylinder D ρ (D.image squeezeSite) (asepFiniteRangeDriftCloud ρ D p k)) 0 T a:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  have HA:∀ᵐa∂μ,∀i:{z:Site // z∈D},∀t:NNReal,asepFiniteRangeMarkedAdaptedCumulativeRate D p i t a=asepFiniteRangeMarkedIntegratedRate D p i 0 t a:=by
    rw [ae_all_iff];intro i
    exact asepFiniteRangeMarkedAdaptedCumulativeRateExactAllAE D ρ hρ hρ1 p hp i
  filter_upwards [HA] with a ha
  intro T
  let c:=fun i:{z:Site // z∈D}=>(actualPalmSiteAxis k i.val:ℝ)
  let f:=fun i:{z:Site // z∈D}=>fun v:ℝ=>asepFiniteRangeMarkedRate D p i (asepFiniteRangeMarkedJointRegularization D a (0+v.toNNReal))
  have hI:∀i,IntervalIntegrable (f i) volume 0 (T:ℝ):=by
    intro i
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (show 0≤(T:ℝ) from T.2)]
    exact Integrable.of_bound (asepFiniteRangeMarkedRateTimeMeasurable D p i 0 a).stronglyMeasurable.aestronglyMeasurable (p i)
      (Eventually.of_forall fun v=>by
        unfold f
        rw [Real.norm_eq_abs,abs_of_nonneg (asepFiniteRangeMarkedRateBounds D p hp i _).1]
        exact (asepFiniteRangeMarkedRateBounds D p hp i _).2)
  have hInt:asepFiniteRangeMarkedSupIntegrated D (asepFiniteRangeMarkedEnvCylinder D ρ (D.image squeezeSite) (asepFiniteRangeDriftCloud ρ D p k)) 0 T a=
      (∑i:{z:Site // z∈D},c i*asepFiniteRangeMarkedIntegratedRate D p i 0 T a)-(T:ℝ)*(1-ρ)*asepFiniteRangeRateMean D p k:=by
    unfold asepFiniteRangeMarkedSupIntegrated
    simp_rw [asepFiniteRangeMarkedCenteredDriftCylinderEval D ρ hρ hρ1 p k]
    change (∫v in 0..(T:ℝ),(∑i:{z:Site // z∈D},c i*f i v)-(1-ρ)*asepFiniteRangeRateMean D p k)=_
    have hS:IntervalIntegrable (fun v=>∑i:{z:Site // z∈D},c i*f i v) volume 0 (T:ℝ) :=by
      exact actualPalmIntervalIntegrableFiniteSum Finset.univ (fun i v=>c i*f i v) 0 _ (fun i _=>(hI i).const_mul _)
    rw [intervalIntegral.integral_sub hS (intervalIntegrable_const),
      intervalIntegral.integral_finset_sum (fun i _=>(hI i).const_mul _),intervalIntegral.integral_const]
    simp_rw [intervalIntegral.integral_const_mul]
    change (∑i:{z:Site // z∈D},c i*asepFiniteRangeMarkedIntegratedRate D p i 0 T a)-((T:ℝ)-0)*((1-ρ)*asepFiniteRangeRateMean D p k)=_
    ring
  rw [hInt]
  unfold asepFiniteRangeMarkedCenteredAxisDisplacement asepFiniteRangeMarkedAxisDisplacement asepFiniteRangeMarkedAxisRawMartingale asepFiniteRangeMarkedCompensatedCount
  simp_rw [ha,mul_sub,Finset.sum_sub_distrib]
  unfold c
  ring

#print axioms asepFiniteRangeMarkedPhysicalTagRateEval
#print axioms asepFiniteRangeMarkedCenteredDriftCylinderEval
#print axioms asepFiniteRangeMarkedCenteredAxisDisplacementRawDriftAE
end
end ASEPTwoPin
