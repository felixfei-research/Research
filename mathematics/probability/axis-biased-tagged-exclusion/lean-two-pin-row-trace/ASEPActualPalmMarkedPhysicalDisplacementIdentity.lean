import ASEPActualPalmMarkedTaggedKVActualMartingalePath
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def actualPalmMarkedAxisDisplacement (k:Fin 2) (T:NNReal) (a:ActualPalmMarkedRealTimePath):ℝ:=
  ∑i:Fin 4,(actualPalmSiteAxis k (actualPalmDirection (actualNearestTagKind i)):ℝ)*(actualPalmMarkedCountRegularization a T i:ℝ)

def actualPalmMarkedCenteredAxisDisplacement (ρ:ℝ) (p:Fin 4→ℝ) (k:Fin 2) (T:NNReal) (a:ActualPalmMarkedRealTimePath):ℝ:=
  actualPalmMarkedAxisDisplacement k T a-(T:ℝ)*(1-ρ)*actualPalmTaggedVelocity p k

theorem actualPalmMarkedPhysicalTagRateEval (p:Fin 4→ℝ) (i:Fin 4) (u:ActualPalmMarkedState):
    actualPalmMarkedRate p i u=p i*(1-actualBulkOccupancy (u.1 (actualNearestLanding i))):=by
  unfold actualPalmMarkedRate actualPalmArrowGate
  dsimp only
  unfold actualPalmTagGate
  rw [←actualPalmNearestLandingDirection]
  cases h:u.1 (actualNearestLanding i) <;> simp [h,actualBulkOccupancy]

theorem actualPalmMarkedCenteredDriftCylinderEval (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (k:Fin 2) (u:ActualPalmMarkedState):
    ((actualPalmMarkedEnvCylinder ρ actualPalmTaggedDriftSupport (actualPalmTaggedDriftCoeff ρ p k)).1 u).re=
      (∑i:Fin 4,(actualPalmSiteAxis k (actualPalmDirection (actualNearestTagKind i)):ℝ)*actualPalmMarkedRate p i u)-(1-ρ)*actualPalmTaggedVelocity p k:=by
  rw [actualPalmMarkedEnvCylinderEval,actualPalmTaggedCenteredDriftEval ρ hρ hρ1 p k,Complex.ofReal_re]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [actualPalmMarkedPhysicalTagRateEval]
  ring

theorem actualPalmMarkedCenteredAxisDisplacementRawDriftAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (k:Fin 2):
    ∀ᵐa∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,∀T:NNReal,
      actualPalmMarkedCenteredAxisDisplacement ρ p k T a=
      actualPalmMarkedAxisRawMartingale p k T a+
      actualPalmMarkedSupIntegrated (actualPalmMarkedEnvCylinder ρ actualPalmTaggedDriftSupport (actualPalmTaggedDriftCoeff ρ p k)) 0 T a:=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  have HA:∀ᵐa∂μ,∀i:Fin 4,∀t:NNReal,actualPalmMarkedAdaptedCumulativeRate p i t a=actualPalmMarkedIntegratedRate p i 0 t a:=by
    rw [ae_all_iff];intro i
    exact actualPalmMarkedAdaptedCumulativeRateExactAllAE ρ hρ hρ1 p hp hpos i
  filter_upwards [HA] with a ha
  intro T
  let c:=fun i:Fin 4=>(actualPalmSiteAxis k (actualPalmDirection (actualNearestTagKind i)):ℝ)
  let f:=fun i:Fin 4=>fun v:ℝ=>actualPalmMarkedRate p i (actualPalmMarkedJointRegularization a (0+v.toNNReal))
  have hI:∀i,IntervalIntegrable (f i) volume 0 (T:ℝ):=by
    intro i
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (show 0≤(T:ℝ) from T.2)]
    exact Integrable.of_bound (actualPalmMarkedRateTimeMeasurable p i 0 a).stronglyMeasurable.aestronglyMeasurable (p i)
      (Eventually.of_forall fun v=>by
        unfold f
        rw [Real.norm_eq_abs,abs_of_nonneg (actualPalmMarkedRateBounds p hp i _).1]
        exact (actualPalmMarkedRateBounds p hp i _).2)
  have hInt:actualPalmMarkedSupIntegrated (actualPalmMarkedEnvCylinder ρ actualPalmTaggedDriftSupport (actualPalmTaggedDriftCoeff ρ p k)) 0 T a=
      (∑i:Fin 4,c i*actualPalmMarkedIntegratedRate p i 0 T a)-(T:ℝ)*(1-ρ)*actualPalmTaggedVelocity p k:=by
    unfold actualPalmMarkedSupIntegrated
    simp_rw [actualPalmMarkedCenteredDriftCylinderEval ρ hρ hρ1 p k]
    change (∫v in 0..(T:ℝ),(∑i:Fin 4,c i*f i v)-(1-ρ)*actualPalmTaggedVelocity p k)=_
    have hS:IntervalIntegrable (fun v=>∑i:Fin 4,c i*f i v) volume 0 (T:ℝ) :=by
      have H:=IntervalIntegrable.sum (Finset.univ:Finset (Fin 4)) (f:=fun i v=>c i*f i v) (fun i _=>(hI i).const_mul _)
      simpa only [Finset.sum_apply] using H
    rw [intervalIntegral.integral_sub hS (intervalIntegrable_const),
      intervalIntegral.integral_finset_sum (fun i _=>(hI i).const_mul _),intervalIntegral.integral_const]
    simp_rw [intervalIntegral.integral_const_mul]
    change (∑i:Fin 4,c i*actualPalmMarkedIntegratedRate p i 0 T a)-((T:ℝ)-0)*((1-ρ)*actualPalmTaggedVelocity p k)=_
    ring
  rw [hInt]
  unfold actualPalmMarkedCenteredAxisDisplacement actualPalmMarkedAxisDisplacement actualPalmMarkedAxisRawMartingale actualPalmMarkedCompensatedCount
  simp_rw [ha,mul_sub,Finset.sum_sub_distrib]
  unfold c
  ring

#print axioms actualPalmMarkedPhysicalTagRateEval
#print axioms actualPalmMarkedCenteredDriftCylinderEval
#print axioms actualPalmMarkedCenteredAxisDisplacementRawDriftAE
end
end ASEPTwoPin
