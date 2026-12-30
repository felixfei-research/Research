import ASEP1DLineClosedPairDynkin
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
theorem lineWeakEndpoint_initialDual (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (T:NNReal)
    (U V:ℕ→LineL2 ρ hρ hρ1) (v:LineL2 ρ hρ hρ1) (χ:LinePathL2 S ρ hρ hρ1 p hp)
    (hUV:∀n,(U n,V n)∈(lineGeneratorGraph m S hS p hp L hL hZ ρ hρ hρ1).topologicalClosure)
    (hV:Tendsto V atTop (𝓝 v))
    (hχ:∀w,Tendsto (fun n=>inner ℝ w
      (lineObservedPullback m S hS ρ hρ hρ1 p hp hpos T (U n)-lineObservedPullback m S hS ρ hρ hρ1 p hp hpos 0 (U n))) atTop (𝓝 (inner ℝ w χ)))
    (g:LineL2 ρ hρ hρ1):
    linePairTimeIntegral m S hS ρ hρ hρ1 p hp hpos g T v=
      inner ℝ (lineObservedPullback m S hS ρ hρ hρ1 p hp hpos 0 g) χ:=by
  let I:=linePairTimeIntegral m S hS ρ hρ hρ1 p hp hpos g T
  let Q:=lineObservedPullback m S hS ρ hρ hρ1 p hp hpos 0
  let P:=lineObservedPullback m S hS ρ hρ hρ1 p hp hpos T
  have he(n:ℕ):I (V n)=inner ℝ (Q g) (P (U n)-Q (U n)):=by
    have H:=linePairOperator_closedDynkin m S hS ρ hρ hρ1 p hp hpos L hL hZ g (U n) (V n) (hUV n) T
    change inner ℝ g (pullbackPairOperator Q P (U n))-inner ℝ g (U n)=I (V n) at H
    rw [pullbackPairOperator_pair,←Q.inner_map_map g (U n),←inner_sub_right] at H
    exact H.symm
  have ht:=I.continuous.continuousAt.tendsto.comp hV
  change Tendsto (fun n=>I (V n)) atTop (𝓝 (I v)) at ht
  simp_rw [he] at ht
  exact tendsto_nhds_unique ht (hχ (Q g))
theorem actualRankWeakEndpoint_initialDualBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (δ:ℝ) (hδ:0<δ)
    (hS:({-2,-1,1,2}:Finset ℤ)⊆S) (hP:∀z∈({-2,-1,1,2}:Finset ℤ),δ≤p z)
    (hS0:0∉S) (hsym:∀z,-z∈S↔z∈S) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L) (hpos:0<∑z∈S,p z)
    (hm:(∑z∈S,p z*(z:ℝ))≠0):
    ∃χ:NNReal→LinePathL2 S ρ hρ hρ1 p hp,
      Tendsto (fun T:NNReal=>‖χ T‖/Real.sqrt (T:ℝ)) atTop (𝓝 0)∧
      ∀T:NNReal,∀g:LineL2 ρ hρ hρ1,
        |linePairTimeIntegral true S hS0 ρ hρ hρ1 p hp hpos g T
          (lineCylinderToLp ρ hρ hρ1 (rankDriftCylinderVector S hS0 p hp L (by omega) hZ))|≤‖g‖*‖χ T‖:=by
  obtain ⟨lam,hlam,hlam0,u,d,χ,hmass,hG,hd,hχ,hL2⟩:=actualRankWeakEndpoint_L2Sublinear ρ hρ hρ1 S p hp δ hδ hS hP hS0 hsym L hL hZ hpos hm
  let b:=lineCylinderToLp ρ hρ hρ1 (rankDriftCylinderVector S hS0 p hp L (by omega) hZ)
  refine ⟨χ true,hL2,?_⟩
  intro T g
  have hv:Tendsto (fun n=>lam n•u n-b) atTop (𝓝 (-b)):=by simpa using hmass.sub (tendsto_const_nhds (x:=b))
  have HE:=lineWeakEndpoint_initialDual true S hS0 ρ hρ hρ1 p hp hpos L (by omega) hZ T u (fun n=>lam n•u n-b) (-b) (χ true T) hG hv (hχ true T) g
  rw [map_neg] at HE
  change |linePairTimeIntegral true S hS0 ρ hρ hρ1 p hp hpos g T b|≤_
  rw [←abs_neg,HE]
  exact (abs_real_inner_le_norm _ _).trans (by rw [LinearIsometry.norm_map])
#print axioms lineWeakEndpoint_initialDual
#print axioms actualRankWeakEndpoint_initialDualBound
end
end ASEP1D
