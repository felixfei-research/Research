import ASEP1DLineDynkinExactEnergy
import ASEPActualPalmMarkedGraphMartingaleL2
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2000000
def lineDynkinL2 (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace) (T:NNReal):LinePathL2 S ρ hρ hρ1 p hp:=
  (lineDynkinIncrement_memLp m S hS ρ hρ hρ1 p hp L hL hZ F 0 T).toLp _
theorem lineDynkinIncrement_sub (m:Bool) (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F G:LineCylinderSpace) (s t:NNReal)
    (ω:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):
    lineDynkinIncrement m S hS p hp L hL hZ (F-G) s t ω=
      lineDynkinIncrement m S hS p hp L hL hZ F s t ω-lineDynkinIncrement m S hS p hp L hL hZ G s t ω:=by
  let A:=lineGeneratorLinear m S hS p hp L hL hZ
  have hI(H:LineCylinderSpace):IntervalIntegrable (fun v:ℝ=>(A H).1 (lineObserved m S ω v.toNNReal)) volume (s:ℝ) ((s+t:NNReal):ℝ):=by
    obtain ⟨B,hB⟩:=(A H).2.2.1
    have E:Measurable (fun v:ℝ=>(ω,v.toNNReal):ℝ→PathTime S):=measurable_const.prodMk (show Measurable Real.toNNReal by fun_prop)
    have hg0:Measurable (fun q:PathTime S=>(A H).1 (lineObserved m S q.1 q.2)):=(A H).2.1.comp (lineObserved_jointMeasurable m S)
    have hM:Measurable (fun v:ℝ=>(A H).1 (lineObserved m S ω v.toNNReal)):=by
      change Measurable ((fun q:PathTime S=>(A H).1 (lineObserved m S q.1 q.2)) ∘ (fun v:ℝ=>(ω,v.toNNReal)))
      exact hg0.comp E
    constructor <;> apply Integrable.of_bound hM.stronglyMeasurable.aestronglyMeasurable B <;>
      exact Eventually.of_forall fun v=>by rw [Real.norm_eq_abs];exact hB _
  unfold lineDynkinIncrement
  rw [map_sub]
  simp only [Submodule.coe_sub,Pi.sub_apply]
  rw [intervalIntegral.integral_sub (hI F) (hI G)]
  ring
theorem lineDynkinL2_sub (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F G:LineCylinderSpace) (T:NNReal):
    lineDynkinL2 m S hS ρ hρ hρ1 p hp L hL hZ (F-G) T=
      lineDynkinL2 m S hS ρ hρ hρ1 p hp L hL hZ F T-lineDynkinL2 m S hS ρ hρ hρ1 p hp L hL hZ G T:=by
  unfold lineDynkinL2
  rw [←MemLp.toLp_sub]
  apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp (lineDynkinIncrement_memLp m S hS ρ hρ hρ1 p hp L hL hZ (F-G) 0 T),MemLp.coeFn_toLp ((lineDynkinIncrement_memLp m S hS ρ hρ hρ1 p hp L hL hZ F 0 T).sub (lineDynkinIncrement_memLp m S hS ρ hρ hρ1 p hp L hL hZ G 0 T))] with ω h1 h2
  rw [h1,h2]
  exact lineDynkinIncrement_sub m S hS p hp L hL hZ F G 0 T ω
theorem lineDynkinL2_normSq (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace) (T:NNReal):
    ‖lineDynkinL2 m S hS ρ hρ hρ1 p hp L hL hZ F T‖^2=(T:ℝ)*‖lineJumpVector m ρ hρ hρ1 S hS p L hZ F‖^2:=by
  unfold lineDynkinL2
  rw [actualPalmRealLpSquareIntegral]
  exact lineDynkinIncrement_arrowEnergy m S hS ρ hρ hρ1 p hp hpos L hL hZ F T
theorem lineDynkinL2_dist (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F G:LineCylinderSpace) (T:NNReal):
    dist (lineDynkinL2 m S hS ρ hρ hρ1 p hp L hL hZ F T) (lineDynkinL2 m S hS ρ hρ hρ1 p hp L hL hZ G T)=
      Real.sqrt (T:ℝ)*dist (lineJumpVector m ρ hρ hρ1 S hS p L hZ F) (lineJumpVector m ρ hρ hρ1 S hS p L hZ G):=by
  rw [dist_eq_norm,dist_eq_norm,←lineDynkinL2_sub,←lineJumpVector_sub]
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [lineDynkinL2_normSq m S hS ρ hρ hρ1 p hp hpos L hL hZ (F-G) T,mul_pow,Real.sq_sqrt (NNReal.coe_nonneg T)]
#print axioms lineDynkinIncrement_sub
#print axioms lineDynkinL2_sub
#print axioms lineDynkinL2_normSq
#print axioms lineDynkinL2_dist
end
end ASEP1D
