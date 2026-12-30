import ASEP1DLineCylinderInterval
import ASEP1DRankCorrectedPhysicalCoefficient
import ASEPFiniteRangeMarkedCompletedEnvJointMeasurable
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 4000000
def markedLineCylinderSup (S:Finset ℤ) (F:LineCylinderSpace):asepFiniteRangeMarkedSupClosure (embeddedSupport S):=
  let R:=physicalCylinderRadius F
  ⟨asepFiniteRangeMarkedBoundedOf (embeddedSupport S) (fun u=>(F.1 (lineConfig u.1):ℂ)) F.2.2.1.choose
    (fun u=>by simpa [Complex.norm_real,Real.norm_eq_abs] using F.2.2.1.choose_spec (lineConfig u.1)),
    (asepFiniteRangeMarkedSubmodule (embeddedSupport S)).le_topologicalClosure ⟨lineCylinderWindow R,
      fun η ξ c h=>congrArg Complex.ofReal (lineConfigCylinder_support R F.1 (physicalCylinderRadius_spec F).2 η ξ h)⟩⟩
theorem markedLineCylinderSup_eval (S:Finset ℤ) (F:LineCylinderSpace) (u:ASEPFiniteRangeMarkedState (embeddedSupport S)):
    (markedLineCylinderSup S F).1 u=(F.1 (lineConfig u.1):ℂ):=rfl
def markedLineCylinderAdaptedIntegral (S:Finset ℤ) (F:LineCylinderSpace) (t:NNReal) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):ℝ:=
  asepFiniteRangeMarkedAdaptedSupIntegral (embeddedSupport S) (markedLineCylinderSup S F) t a
theorem markedLineCylinderAdaptedIntegral_adapted (S:Finset ℤ) (F:LineCylinderSpace) (t:NNReal):
    @StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) t) (markedLineCylinderAdaptedIntegral S F t):=
  asepFiniteRangeMarkedAdaptedSupIntegralMeasurable _ _ _
theorem markedLineCylinderAdaptedIntegral_jointMeasurable (S:Finset ℤ) (F:LineCylinderSpace):
    Measurable (fun z:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)×NNReal=>markedLineCylinderAdaptedIntegral S F z.2 z.1):=
  asepFiniteRangeMarkedAdaptedSupIntegralJointMeasurable _ _
theorem markedLineCylinderPastSup_exactAllAE (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (F:LineCylinderSpace):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,∀v:ℝ,0≤v→v≤t→
      asepFiniteRangeMarkedPastSup (embeddedSupport S) (markedLineCylinderSup S F) t a v=F.1 (lineObserved true S a v.toNNReal):=by
  unfold pathLaw
  let D:=embeddedSupport S
  let R:=physicalCylinderRadius F
  filter_upwards [asepFiniteRangeMarkedEnvRegularizationAERealCadlag D ρ hρ hρ1 (embeddedRate p) (embeddedRate_nonneg p hp)] with a ha
  intro t v hv hvt
  have HE:∀ᶠn:ℕ in atTop,∀x∈lineCylinderWindow R,
      (asepFiniteRangeMarkedEnvRegularization D a (asepFiniteRangeMarkedPastMeshTime D t n v)) x=
      (asepFiniteRangeMarkedEnvRegularization D a v.toNNReal) x:=by
    rw [Finset.eventually_all];intro x hx
    have H:Tendsto (fun n:ℕ=>actualPalmRightValue (asepFiniteRangeMarkedClampedEnv D a) (asepFiniteRangeMarkedPastMeshTime D t n v:ℝ) x)
        atTop (𝓝 (actualPalmRightValue (asepFiniteRangeMarkedClampedEnv D a) v x)):=
      (tendsto_pi_nhds.mp (ha v).1 x).comp (asepFiniteRangeMarkedPastMeshTimeTendsto D t v hv hvt)
    rw [nhds_discrete,tendsto_pure] at H
    filter_upwards [H] with n hn
    change actualPalmRightValue (asepFiniteRangeMarkedClampedEnv D a) (asepFiniteRangeMarkedPastMeshTime D t n v:ℝ) x=
      actualPalmRightValue (asepFiniteRangeMarkedClampedEnv D a) (v.toNNReal:ℝ) x
    rwa [Real.coe_toNNReal _ hv]
  unfold asepFiniteRangeMarkedPastSup
  apply Tendsto.limsup_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [HE] with n hn
  rw [markedLineCylinderSup_eval,Complex.ofReal_re]
  exact (lineConfigCylinder_support R F.1 (physicalCylinderRadius_spec F).2 _ _ hn).symm
theorem markedLineCylinderAdaptedIntegral_exactAllAE (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (F:LineCylinderSpace):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,markedLineCylinderAdaptedIntegral S F t a=lineCylinderInterval true S F 0 t a:=by
  filter_upwards [markedLineCylinderPastSup_exactAllAE S ρ hρ hρ1 p hp F] with a ha
  intro t
  unfold markedLineCylinderAdaptedIntegral asepFiniteRangeMarkedAdaptedSupIntegral lineCylinderInterval
  apply intervalIntegral.integral_congr
  intro v hv
  rw [uIcc_of_le (show (0:ℝ)≤(t:ℝ) from t.2)] at hv
  exact ha t v hv.1 hv.2
#print axioms markedLineCylinderSup_eval
#print axioms markedLineCylinderAdaptedIntegral_adapted
#print axioms markedLineCylinderAdaptedIntegral_jointMeasurable
#print axioms markedLineCylinderPastSup_exactAllAE
#print axioms markedLineCylinderAdaptedIntegral_exactAllAE
end
end ASEP1D
