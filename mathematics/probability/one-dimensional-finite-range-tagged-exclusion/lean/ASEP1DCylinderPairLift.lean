import ASEP1DSymmetricCylinderPhysicalFourth
import ASEPActualPalmBernoulliSupIntegral
import ASEPActualPalmCylinderSupPair
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
theorem cylinderPairLift_inner (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (F G:LineCylinderSpace) (V W:Finset Site) (g h:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0) (hh:∀B,¬B⊆W→h B=0)
    (hF:∀η:Site→Bool,actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η=(F.1 (lineConfig η):ℂ))
    (hG:∀η:Site→Bool,actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) W h η=(G.1 (lineConfig η):ℂ)):
    inner ℝ (lineCylinderToLp ρ hρ hρ1 F) (lineCylinderToLp ρ hρ hρ1 G)=
      (inner ℂ (actualPalmCylinderLp V g hg) (actualPalmCylinderLp W h hh)).re:=by
  let μ:=actualPalmBernoulliMeasure ρ hρ hρ1
  let ν:=palmMeasure ρ hρ hρ1
  let s:=Real.sqrt (ρ*(1-ρ))
  let K:=actualPalmSupLocalPair V W (actualCylinderEval ρ s V g) (actualCylinderEval ρ s W h)
      (actualPalmCylinderEvalObservableSupport ρ s V g) (actualPalmCylinderEvalObservableSupport ρ s W h)
      _ _ (actualPalmCylinderUniformBoundEval ρ s V g) (actualPalmCylinderUniformBoundEval ρ s W h)
  have H:(∫η,K.1 η∂μ)=inner ℂ (actualPalmCylinderLp V g hg) (actualPalmCylinderLp W h hh):=(actualPalmSupObservableIntegral _ hρ hρ1 K).trans (actualPalmSupLocalPairInner ρ hρ hρ1 V W g h hg hh)
  have hK:∀η,K.1 η=((F.1 (lineConfig η))*(G.1 (lineConfig η)):ℝ):=by
    intro η
    change star (actualCylinderEval ρ s V g η)*actualCylinderEval ρ s W h η=_
    rw [hF,hG]
    simp
  haveI:IsProbabilityMeasure μ:=actualPalmBernoulliMeasureProbability ρ hρ hρ1
  have hKi:Integrable (fun η=>K.1 η) μ:=Integrable.of_bound (actualPalmSupObservableMeasurable K).stronglyMeasurable.aestronglyMeasurable ‖K‖ (Eventually.of_forall fun η=>lp.norm_apply_le_norm (by simp) K.1 η)
  have Hre:=congrArg Complex.re H
  change RCLike.re (∫η,K.1 η∂μ) = _ at Hre
  rw [←integral_re hKi] at Hre
  have hE:(fun η=> (K.1 η).re)=(fun η=>F.1 (lineConfig η)*G.1 (lineConfig η)):=by funext η;rw [hK];rfl
  change (∫η,(K.1 η).re∂μ)=_ at Hre
  rw [hE] at Hre
  have hM:Measurable lineConfig:=lineConfig_measurable
  have HH:(∫η,F.1 (lineConfig η)*G.1 (lineConfig η)∂μ)=∫η,F.1 η*G.1 η∂ν:=by
    rw [←integral_map hM.aemeasurable (F.2.1.mul G.2.1).aestronglyMeasurable]
    rfl
  rw [HH] at Hre
  have E:∀ᵐη∂ν,(lineCylinderToLp ρ hρ hρ1 F) η*G.1 η=F.1 η*G.1 η:=by
    filter_upwards [MemLp.coeFn_toLp (lineCylinder_memLp ρ hρ hρ1 F)] with η he
    change (lineCylinderToLp ρ hρ hρ1 F) η=F.1 η at he
    rw [he]
  rw [lineCylinder_inner,integral_congr_ae E]
  exact Hre
#print axioms cylinderPairLift_inner
end
end ASEP1D
