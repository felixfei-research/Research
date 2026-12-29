import ASEPFiniteRangeSymmetricDualImageDense
import ASEPFiniteRangeSymmetricCylinderScaledGridModulus
import ASEPActualPalmCloudRealObservableProjection
import ASEPActualPalmScaledGridModulusTransfer
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6000000

theorem asepFiniteRangeCloudEnvAdditiveRealProjection (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (f:GlobalCloudL2) (t:NNReal) (a:ASEPFiniteRangeMarkedRealTimePath D):
    asepFiniteRangeCloudEnvAdditive D ρ hρ hρ1 (actualPalmRealLp f) t a=asepFiniteRangeCloudEnvAdditive D ρ hρ hρ1 f t a:=by
  unfold asepFiniteRangeCloudEnvAdditive asepFiniteRangeCloudEnvObs
  simp_rw [actualPalmCloudBernoulliRealLpProjection]

theorem asepFiniteRangeCloudDualScaledModulus (D:Finset Site) (hD:∀z∈D,z≠0) (hSym:∀z,-z∈D↔z∈D)
    (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (f:GlobalCloudL2) (hf:actualPalmRealLp f=f) (B:ℝ)
    (hB:∀a:GlobalCloudL2×GlobalCloudL2,a∈(asepFiniteRangeCylinderGraph ρ D (asepFiniteRangeSymmetricRate p)).topologicalClosure→
      ‖inner ℂ a.1 f‖^2≤B^2*actualPalmGraphEnergy a) (δ:ℝ) (hδ:0<δ):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    let X:=asepFiniteRangeCloudEnvAdditive D ρ hρ hρ1 f
    ∃C:ℝ,0≤C∧∀T:NNReal,0<T→∀m:ℕ,0<m→∀ε:ℝ,0<ε→
      μ (actualPalmScaledGridModulusEvent X T m ε)≤
        ENNReal.ofReal (C*(1/(m:ℝ)+1/(T:ℝ))/(ε/2)^4)+ENNReal.ofReal (128*δ^2/(ε/4)^2):=by
  intro μ X
  obtain ⟨V,g,hg,hR,H⟩:=asepFiniteRangeSymmetricDualImageDense D hD hSym ρ hρ hρ1 p hp hpos f hf B hB δ hδ
  obtain ⟨C,hC,HC⟩:=asepFiniteRangeSymmetricCylinderScaledGridModulus D hD hSym ρ hρ hρ1 p hp hpos V g hg hR
  let Y:=asepFiniteRangeSymmetricCylinderAdditive D ρ p V g
  let A:=asepFiniteRangeEnvGeneratorObs D ρ (asepFiniteRangeSymmetricRate p) V g
  let q:=actualPalmSupClosureL2Map ρ hρ hρ1 A
  have hq:q=asepFiniteRangeCylinderGeneratorLp ρ D (asepFiniteRangeSymmetricRate p) V g hg:=asepFiniteRangeEnvGeneratorObsL2 D ρ hρ hρ1 (asepFiniteRangeSymmetricRate p) V g hg
  let R:=f+q
  have hdual:∀a:GlobalCloudL2×GlobalCloudL2,a∈(asepFiniteRangeCylinderGraph ρ D (asepFiniteRangeSymmetricRate p)).topologicalClosure→
      ‖inner ℂ a.1 R‖^2≤δ^2*actualPalmGraphEnergy a:=by
    intro a ha;unfold R;rw [hq];exact H a ha
  have hE:∀ᵐa ∂μ,∀t:NNReal,X t a-Y t a=asepFiniteRangeCloudEnvAdditive D ρ hρ hρ1 (actualPalmRealLp R) t a:=by
    filter_upwards [asepFiniteRangeCloudEnvAdditiveSubAllAE D hD ρ hρ hρ1 p hp hpos R q,
      asepFiniteRangeCloudEnvAdditiveSupAllAE D hD ρ hρ hρ1 p hp hpos A] with a ha hb
    rw [show R-q=f by simp [R]] at ha
    intro t
    unfold X Y
    rw [ha t,hb t,asepFiniteRangeCloudEnvAdditiveRealProjection]
    change _-(-asepFiniteRangeEnvObsAdditive D A t a)=_
    ring
  refine ⟨C,hC,?_⟩
  intro T hT m hm ε hε
  have ht:0<(T:ℝ):=by exact_mod_cast hT
  apply (actualPalmScaledGridModulusTransfer μ X Y T m ε).trans
  apply add_le_add (HC T hT m hm (ε/2) (by positivity))
  have hI:∀ᵐa ∂μ,a∈actualPalmScaledPathDifferenceEvent X Y T (ε/4)→
      a∈{a|∃t:NNReal,t≤T∧ε/4*Real.sqrt (T:ℝ) < |asepFiniteRangeCloudEnvAdditive D ρ hρ hρ1 (actualPalmRealLp R) t a| }:=by
    filter_upwards [hE] with a ha hmem
    obtain ⟨t,ht,hb⟩:=hmem
    exact ⟨t,ht,by rwa [←ha t]⟩
  apply (measure_mono_ae hI).trans
  have hd:=asepFiniteRangeCloudEnergyDualAdditiveMaximal D hD hSym ρ hρ hρ1 p hp hpos (actualPalmRealLp R)
    (actualPalmRealLpIdempotent R) (Real.sqrt 2*δ)
    (by
      intro a ha
      have h:=asepFiniteRangeRealGraphDualBound D hD ρ hρ hρ1 (asepFiniteRangeSymmetricRate p)
        (asepFiniteRangeSymmetricRateNonneg p hp) (by rw [asepFiniteRangeSymmetricRateSum D hSym];exact hpos) R δ hdual a ha
      rw [mul_pow,Real.sq_sqrt (by norm_num:0≤(2:ℝ))]
      exact h)
    T (ε/4*Real.sqrt (T:ℝ)) (by positivity)
  apply hd.trans_eq
  congr 1
  rw [mul_pow,Real.sq_sqrt (by norm_num:0≤(2:ℝ)),mul_pow,Real.sq_sqrt ht.le]
  field_simp
  ring

#print axioms asepFiniteRangeCloudEnvAdditiveRealProjection
#print axioms asepFiniteRangeCloudDualScaledModulus
end
end ASEPTwoPin
