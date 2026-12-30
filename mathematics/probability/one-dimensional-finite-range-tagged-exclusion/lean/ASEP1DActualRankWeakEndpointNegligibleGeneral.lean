import ASEP1DActualRankWeakEndpointNegligible
import ASEP1DMarkedWeakEndpointNegligibleGeneral
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem actualRankWeakEndpoint_negligible_general (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (δ:ℝ) (hδ:0<δ)
    (hControl:RankControlAll S p δ)
    (hS0:0∉S) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L) (hpos:0<∑z∈S,p z)
    (hm:(∑z∈S,p z*(z:ℝ))≠0):
    ∃lam:ℕ→ℝ, (∀n,0<lam n∧lam n≤1)∧Tendsto lam atTop (𝓝 0)∧
    ∃u:ℕ→LineL2 ρ hρ hρ1,∃d:Lp ℝ 1 (palmMeasure ρ hρ hρ1),
    ∃χ:Bool→NNReal→LinePathL2 S ρ hρ hρ1 p hp,
      Tendsto (fun n=>lam n•u n) atTop (𝓝 0)∧
      (∀n,(u n,lam n•u n-lineCylinderToLp ρ hρ hρ1 (rankDriftCylinderVector S hS0 p hp L (by omega) hZ))∈
        (lineGeneratorGraph true S hS0 p hp L (by omega) hZ ρ hρ hρ1).topologicalClosure)∧
      (∀f:(ℤ→Bool)→ℝ,Measurable f→∀C:ℝ,(∀η,|f η|≤C)→
        Tendsto (fun n=>∫η,f η*(orderRerootHilbert ρ hρ hρ1 1 (u n)-u n) η∂palmMeasure ρ hρ hρ1) atTop (𝓝 (∫η,f η*d η∂palmMeasure ρ hρ hρ1)))∧
      (∀m:Bool,∀T:NNReal,∀a,Tendsto (fun n=>inner ℝ a
      (lineObservedPullback m S hS0 ρ hρ hρ1 p hp hpos T (u n)-lineObservedPullback m S hS0 ρ hρ hρ1 p hp hpos 0 (u n))) atTop (𝓝 (inner ℝ a (χ m T))))∧
      Tendsto (fun T:NNReal=>∫a,min 1 (|χ true T a|/Real.sqrt (T:ℝ))∂pathLaw S ρ hρ hρ1 p hp) atTop (𝓝 0):=by
  obtain ⟨lam,hlam,hlam0,u,J,v,w,d,J₀,v₀,w₀,hmass,hG,hd,hJ,hv,hw⟩:=actualRankWeakResolvent_sequence_general ρ hρ hρ1 S p hp δ hδ hControl hS0 L hL hZ hpos hm
  let b:=lineCylinderToLp ρ hρ hρ1 (rankDriftCylinderVector S hS0 p hp L (by omega) hZ)
  have hM:∀a,Tendsto (fun n=>inner ℝ a (lam n•u n-b)) atTop (𝓝 (inner ℝ a (-b))):=by
    intro a
    have H:=hmass.sub (tendsto_const_nhds (x:=b))
    simp only [zero_sub] at H
    exact tendsto_const_nhds.inner H
  have hA:=actualRankAmbientDrift_weakLimit ρ hρ hρ1 (fun n=>lam n•u n) J J₀ hmass hJ
  choose hu hau hFG using hG
  choose F G hF hGT hV hW using hFG
  obtain ⟨χ₀,hχ₀,hSub⟩:=ambientShiftedEndpoint_sublinear ρ hρ hρ1 S hS0 p hp hpos L (by omega) hZ u (fun n=>lam n•u n) J J₀ w w₀ G d hmass hJ hw hau (fun n=>continuous_fst.continuousAt.tendsto.comp (hGT n)) hW hd
  have hE(T:NNReal):∃χ:LinePathL2 S ρ hρ hρ1 p hp,∀a,Tendsto (fun n=>inner ℝ a
      (lineObservedPullback true S hS0 ρ hρ hρ1 p hp hpos T (u n)-lineObservedPullback true S hS0 ρ hρ hρ1 p hp hpos 0 (u n))) atTop (𝓝 (inner ℝ a χ)):=by
    exact lineGraphEndpoint_weakLimit true S hS0 ρ hρ hρ1 p hp hpos L (by omega) hZ T F u (fun n=>lam n•u n-b) v (-b) v₀ hF hV hM hv
  choose χ₁ hχ₁ using hE
  let χ:=fun m:Bool=>if m then χ₁ else χ₀
  have hWeak(m:Bool)(T:NNReal)(a:LinePathL2 S ρ hρ hρ1 p hp):Tendsto (fun n=>inner ℝ a
      (lineObservedPullback m S hS0 ρ hρ hρ1 p hp hpos T (u n)-lineObservedPullback m S hS0 ρ hρ hρ1 p hp hpos 0 (u n))) atTop (𝓝 (inner ℝ a (χ m T))):=by
    cases m
    · exact hχ₀ T a
    · exact hχ₁ T a
  have hNeg:=markedWeakEndpoint_negligible_general ρ hρ hρ1 S p hp δ hδ hControl hS0 L hL hZ hpos u d χ₁ χ₀ hd hχ₁ hχ₀ hSub
  exact ⟨lam,hlam,hlam0,u,d,χ,hmass,hu,hd,hWeak,hNeg⟩
#print axioms actualRankWeakEndpoint_negligible_general
end
end ASEP1D
