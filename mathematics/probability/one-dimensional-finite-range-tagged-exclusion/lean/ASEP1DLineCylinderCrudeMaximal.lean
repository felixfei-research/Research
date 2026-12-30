import ASEP1DLineSymmetricCylinderMaximal
import ASEPFiniteRangeEnvObservableCrudeMaximal
import ASEPFiniteRangeSupEnergyDualAdditiveMaximal
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 4000000
theorem lineCylinder_crudeMaximal (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (F:LineCylinderSpace) (d:ℝ) (hd:0<d) (hN:‖lineCylinderToLp ρ hρ hρ1 F‖≤d)
    (T:NNReal) (ε:ℝ) (hε:0<ε):
    (pathLaw S ρ hρ hρ1 p hp) {a|∃t:NNReal,t≤T∧ε < |lineCylinderIntegral true S F t a|}
      ≤ENNReal.ofReal ((T:ℝ)*d/ε):=by
  obtain ⟨R,hR,hF⟩:=F.2.2.2
  let D:=embeddedSupport S
  let q:=embeddedRate p
  let V:=lineCylinderWindow R
  let g:=lineCylinderCoeff ρ R F.1
  let f:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g
  have hq:=embeddedRate_nonneg p hp
  have hqp:0<∑z∈D,q z:=by unfold D q;rw [embeddedSupport_total];exact hpos
  have hD:=embeddedSupport_nonzero S hS
  have hG:=lineCylinderCoeff_support ρ R F.1
  have E:=cylinderPairLift_inner ρ hρ hρ1 F F V V g g hG hG (fun η=>lineCylinderCoeff_eval ρ hρ hρ1 R F.1 hF η) (fun η=>lineCylinderCoeff_eval ρ hρ hρ1 R F.1 hF η)
  rw [real_inner_self_eq_norm_sq] at E
  change _=RCLike.re (inner ℂ (actualPalmCylinderLp V g hG) (actualPalmCylinderLp V g hG)) at E
  rw [inner_self_eq_norm_sq (𝕜:=ℂ)] at E
  have hN':‖actualPalmSupClosureL2Map ρ hρ hρ1 f‖≤d:=by
    unfold f
    rw [actualPalmSupCylinderClosedVectorL2 ρ hρ hρ1 V g hG]
    have h:= (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp E
    rw [←h];exact hN
  have H:=asepFiniteRangeEnvObsCrudeMaximal D hD ρ hρ hρ1 q hq hqp f d hd hN' T ε hε
  have he(t:NNReal)(a:ASEPFiniteRangeMarkedRealTimePath D):asepFiniteRangeEnvObsAdditive D f t a=lineCylinderIntegral true S F t a:=by
    unfold asepFiniteRangeEnvObsAdditive lineCylinderIntegral asepFiniteRangeMarkedEnvRealObs f
    apply intervalIntegral.integral_congr
    intro v hv
    change (actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g (asepFiniteRangeMarkedEnvRegularization D a v.toNNReal)).re=_
    rw [lineCylinderCoeff_eval ρ hρ hρ1 R F.1 hF,Complex.ofReal_re]
    rfl
  simpa only [he] using H
theorem lineCylinderIntegral_add_exact (m:Bool) (S:Finset ℤ) (F G:LineCylinderSpace) (T:NNReal) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):
    lineCylinderIntegral m S (F+G) T a=lineCylinderIntegral m S F T a+lineCylinderIntegral m S G T a:=by
  have hI(H:LineCylinderSpace):IntervalIntegrable (fun v:ℝ=>H.1 (lineObserved m S a v.toNNReal)) volume 0 (T:ℝ):=by
    obtain ⟨C,hC⟩:=H.2.2.1
    have E:Measurable (fun v:ℝ=>(a,v.toNNReal):ℝ→PathTime S):=measurable_const.prodMk (show Measurable Real.toNNReal by fun_prop)
    have h0:Measurable (fun q:PathTime S=>H.1 (lineObserved m S q.1 q.2)):=H.2.1.comp (lineObserved_jointMeasurable m S)
    have hM:Measurable (fun v:ℝ=>H.1 (lineObserved m S a v.toNNReal)):=by
      change Measurable ((fun q:PathTime S=>H.1 (lineObserved m S q.1 q.2)) ∘ (fun v:ℝ=>(a,v.toNNReal)))
      exact h0.comp E
    constructor <;> apply Integrable.of_bound hM.stronglyMeasurable.aestronglyMeasurable C <;> exact Eventually.of_forall (fun v=>by rw [Real.norm_eq_abs];exact hC _)
  unfold lineCylinderIntegral
  change (∫v in 0..(T:ℝ),F.1 (lineObserved m S a v.toNNReal)+G.1 (lineObserved m S a v.toNNReal))=_
  exact intervalIntegral.integral_add (hI F) (hI G)
#print axioms lineCylinder_crudeMaximal
#print axioms lineCylinderIntegral_add_exact
end
end ASEP1D
