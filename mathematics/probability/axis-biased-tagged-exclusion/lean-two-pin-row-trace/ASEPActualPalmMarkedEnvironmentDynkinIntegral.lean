import ASEPActualPalmMarkedEnvironmentDynkinDerivative
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmMarkedEnvCylinderIncrementBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0):
    ∃B:ℝ,0≤B∧∀t:ℝ,0≤t→t≤1→
      ‖actualPalmMarkedSupTime p hp t (actualPalmMarkedEnvCylinder ρ V g)-actualPalmMarkedEnvCylinder ρ V g‖≤B*t:=by
  let F:=actualPalmMarkedEnvCylinder ρ V g
  let G:=actualPalmMarkedEnvCylinder ρ (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)
  let M:=actualPalmCylinderUniformBound ρ (Real.sqrt (ρ*(1-ρ))) (actualPalmCylinderSupport (actualPalmCylinderSupport V))
    (actualPalmCylinderGenerator ρ p (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g))
  have hM:0≤M:=(norm_nonneg _).trans (actualPalmCylinderUniformBoundEval ρ (Real.sqrt (ρ*(1-ρ))) _ _ (fun _=>false))
  refine ⟨‖G‖+M/2,by positivity,?_⟩
  intro t ht ht1
  have H:=actualPalmMarkedEnvCylinderTaylor ρ hρ hρ1 p hp hpos V g hG t ht
  change ‖actualPalmMarkedSupTime p hp t F-F-(t:ℂ)•G‖≤M*t^2/2 at H
  have hq:‖(t:ℂ)•G‖=t*‖G‖:=by rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
  calc
    _≤‖actualPalmMarkedSupTime p hp t F-F-(t:ℂ)•G‖+‖(t:ℂ)•G‖:=by simpa only [sub_add_cancel] using norm_add_le (actualPalmMarkedSupTime p hp t F-F-(t:ℂ)•G) ((t:ℂ)•G)
    _≤(‖G‖+M/2)*t:=by rw [hq];nlinarith [mul_nonneg hM (mul_nonneg ht (sub_nonneg.mpr ht1))]

theorem actualPalmMarkedEnvCylinderContinuousOn (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0):
    ContinuousOn (fun t=>actualPalmMarkedSupTime p hp t (actualPalmMarkedEnvCylinder ρ V g)) (Ici 0):=by
  let F:=actualPalmMarkedEnvCylinder ρ V g
  obtain ⟨B,hB,HB⟩:=actualPalmMarkedEnvCylinderIncrementBound ρ hρ hρ1 p hp hpos V g hG
  intro t ht
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  refine ⟨min 1 (ε/(B+1)),lt_min (by norm_num) (by positivity),fun s hs hdist=>?_⟩
  rw [dist_eq_norm,Real.norm_eq_abs] at hdist
  rw [dist_eq_norm]
  have hd1:|s-t|≤1:=(hdist.trans_le (min_le_left _ _)).le
  have hd2:|s-t|<ε/(B+1):=hdist.trans_le (min_le_right _ _)
  have hmul:|s-t| *(B+1)<ε:=(lt_div_iff₀ (by positivity:0<B+1)).mp hd2
  have H:‖actualPalmMarkedSupTime p hp s F-actualPalmMarkedSupTime p hp t F‖≤B * |s-t|:=by
    rcases le_total t s with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at *
      exact (actualPalmMarkedSupTimeForwardDiff p hp F t s ht h).trans (HB (s-t) (sub_nonneg.mpr h) hd1)
    · rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub] at *
      rw [norm_sub_rev]
      exact (actualPalmMarkedSupTimeForwardDiff p hp F s t hs h).trans (HB (t-s) (sub_nonneg.mpr h) hd1)
  exact H.trans_lt (by nlinarith [abs_nonneg (s-t)])

theorem actualPalmMarkedEnvCylinderDynkinIntegral (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (s t:ℝ) (hs:0≤s) (hst:s≤t):
    (∫v in s..t,actualPalmMarkedSupTime p hp v (actualPalmMarkedEnvCylinder ρ (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)))=
      actualPalmMarkedSupTime p hp t (actualPalmMarkedEnvCylinder ρ V g)-actualPalmMarkedSupTime p hp s (actualPalmMarkedEnvCylinder ρ V g):=by
  have hF:=actualPalmMarkedEnvCylinderContinuousOn ρ hρ hρ1 p hp hpos V g hG
  have hG':=actualPalmMarkedEnvCylinderContinuousOn ρ hρ hρ1 p hp hpos _ _ (actualPalmCylinderGeneratorSupport ρ p V g hG)
  letI : CompleteSpace ↥actualPalmMarkedSupClosure := by
    letI : IsClosed (↑actualPalmMarkedSupClosure : Set ActualPalmMarkedBoundedObservable) := Submodule.isClosed_topologicalClosure actualPalmMarkedSubmodule
    exact IsClosed.completeSpace_coe (s := (↑actualPalmMarkedSupClosure : Set ActualPalmMarkedBoundedObservable))
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hst
  · exact hF.mono (fun x hx=>hs.trans hx.1)
  · intro x hx
    exact actualPalmMarkedEnvCylinderRightDerivative ρ hρ hρ1 p hp hpos V g hG x (hs.trans hx.1.le)
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hst]
    exact hG'.mono (fun x hx=>hs.trans hx.1)

#print axioms actualPalmMarkedEnvCylinderIncrementBound
#print axioms actualPalmMarkedEnvCylinderContinuousOn
#print axioms actualPalmMarkedEnvCylinderDynkinIntegral
end
end ASEPTwoPin
