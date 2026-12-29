import ASEPActualPalmCompletedMergedDriftZero
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)):=⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 4000000

theorem actualPackedCutoffLpSquared (P:ℕ→UnitTorus2→ℝ) (hp:∀n,Measurable (P n)) (hb:∀n z,0≤P n z∧P n z≤1)
    (u:GlobalCloudL2):
    actualPackedCutoffLp P hp hb (actualPackedCutoffLp P hp hb u)=
      actualPackedCutoffLp (fun n z=>P n z^2) (fun n=>(hp n).pow_const 2) (fun n z=>⟨sq_nonneg _,by nlinarith [(hb n z).1,(hb n z).2,mul_nonneg (hb n z).1 (sub_nonneg.mpr (hb n z).2)]⟩) u:=by
  apply lp.ext;funext B
  rw [actualPackedCutoffLpCoe,actualPackedCutoffLpCoe]
  let n:=B.card
  let U:=actualPackedCutoffLp P hp hb u
  let V:=actualDegreeBoundedCutoff n (P n) (hp n) (hb n) u (actualReferenceVecL2 u)
  have he:∀A:Finset Site,A.card=n→U A=V A:=by
    intro A hA
    unfold U V
    rw [actualPackedCutoffLpCoe,hA]
  change actualDegreeBoundedCutoff n (P n) (hp n) (hb n) U (actualReferenceVecL2 U) B=_
  rw [actualDegreeCutoffAgree n (P n) (hp n) (hb n) U V (actualReferenceVecL2 U) (actualDegreeBoundedCutoffL2 _ _ _ _ _ _) he B rfl]
  unfold V
  exact congrFun (actualDegreeBoundedCutoff_sq n (P n) (hp n) (hb n) u (actualReferenceVecL2 u)) B

theorem actualPalmStripCompletedUniformSquaredCutoff (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (F:ℕ→ℕ→UnitTorus2→ℝ) (hF:∀i n,Measurable (F i n)) (hFb:∀i n z,0≤F i n z∧F i n z≤1)
    (hlim:∀n,∀ᵐ z:UnitTorus2 ∂volume,Tendsto (fun i=>F i n z) atTop (𝓝 1))
    (f:ℕ→(actualPalmCylinderGraph ρ p).topologicalClosure)
    (r:ActualGlobalReferenceArrowL2) (hr:Tendsto (fun i=>actualGlobalReferenceArrowCLM ρ hρ hρ1 p hp hpos hx hy (f i)) atTop (𝓝 r)):
    ∀ε:ℝ,0<ε→∃N:ℕ,∀i≥N,∀j≥N,
      |(actualStripCyclePair ρ hρ.le hρ1.le (actualPackedCutoffLp (F i) (hF i) (hFb i)
        (actualPackedCutoffLp (F i) (hF i) (hFb i) (f j).1.1)) (f j).1.1).re|≤ε:=by
  have hs:∀n,∀ᵐ z:UnitTorus2 ∂volume,Tendsto (fun i=>F i n z^2) atTop (𝓝 1):=by
    intro n
    filter_upwards [hlim n] with z hz
    simpa using hz.pow 2
  intro ε hε
  obtain ⟨N,hN⟩:=actualPalmStripCompletedUniformCutoff ρ hρ hρ1 p hp hpos hx hy
    (fun i n z=>F i n z^2) (fun i n=>(hF i n).pow_const 2) (fun i n z=>⟨sq_nonneg _,by nlinarith [(hFb i n z).1,(hFb i n z).2,mul_nonneg (hFb i n z).1 (sub_nonneg.mpr (hFb i n z).2)]⟩) hs f r hr ε hε
  exact ⟨N,fun i hi j hj=>by rw [actualPackedCutoffLpSquared];exact hN i hi j hj⟩

#print axioms actualPackedCutoffLpSquared
#print axioms actualPalmStripCompletedUniformSquaredCutoff
end
end ASEPTwoPin
