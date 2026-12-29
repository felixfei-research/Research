import ASEPActualPalmOrdinaryRaiseGlobalStrong
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 2000000

theorem actualOrdinaryPinRaiseSquaredGlobalStrong (a b anchor:Site) (hab:neighbor a b) (j:Fin 2) (rev:Bool) (ρ:ℝ) (hρ:ρ<1)
    (χ1 χ2:ℝ→ℝ) (h1:ContinuousAt χ1 0) (h2:ContinuousAt χ2 0)
    (hm1:Measurable χ1) (hm2:Measurable χ2) (hz1:χ1 0=1) (hz2:χ2 0=1)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (M1 M2 γ c C:ℝ) (hM1:0≤M1) (hM2:0≤M2)
    (hLip1:∀x y,|χ1 x-χ1 y|≤M1*|x-y|) (hLip2:∀x y,|χ2 x-χ2 y|≤M2*|x-y|)
    (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C)
    (u:ℕ→GlobalCloudL2) (hU:∀n B,B.card≠n→u n B=0)
    (hE:(∑'n,complexExchangeEnergy n (u n))≠⊤)
    (hW:(∑'n,homogeneousSqMass n (actualVacancyDegreeOutput ρ anchor (fun k=>actualTaggedDifference (actualOrdinaryUnitTag j rev) (u k)) n))≠⊤):
    let k:Fin 2→ℤ:=if rev then Pi.single j 1 else -(Pi.single j 1)
    let p:=fun (i n:ℕ)=>actualCutoffTorusSymbol χ1 χ2 γ c C ((i+1:ℕ):ℝ) n
    let hp:=fun (i n:ℕ)=>actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C ((i+1:ℕ):ℝ) n
    let hb:=fun (i n:ℕ)=>actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C ((i+1:ℕ):ℝ) n
    let F:=fun i n=>actualDegreeCutoffPack n (p i n) (hp i n) (hb i n)
    (∀i:ℕ,Summable fun m:ℕ=>‖actualOrdinaryPinDeltaPair a b k (u (m+1)) (F i (m+2) (F i (m+2) (u (m+2))))-
      actualOrdinaryPinDeltaPair a b k (F i (m+1) (F i (m+1) (u (m+1)))) (u (m+2))‖) ∧
    Tendsto (fun i=>∑'m:ℕ,‖actualOrdinaryPinDeltaPair a b k (u (m+1)) (F i (m+2) (F i (m+2) (u (m+2))))-
      actualOrdinaryPinDeltaPair a b k (F i (m+1) (F i (m+1) (u (m+1)))) (u (m+2))‖) atTop (𝓝 0):=by
  intro k p hp hb F
  let χ1s:=fun x=>χ1 x^2
  let χ2s:=fun x=>χ2 x^2
  have h1s:ContinuousAt χ1s 0:=h1.pow 2
  have h2s:ContinuousAt χ2s 0:=h2.pow 2
  have hz1s:χ1s 0=1:=by simp [χ1s,hz1]
  have hz2s:χ2s 0=1:=by simp [χ2s,hz2]
  have hm1s:Measurable χ1s:=hm1.pow_const 2
  have hm2s:Measurable χ2s:=hm2.pow_const 2
  have H:=actualOrdinaryPinRaiseGlobalStrong a b anchor hab j rev ρ hρ χ1s χ2s h1s h2s hm1s hm2s hz1s hz2s
    (actualSquaredCutoffBound χ1 hb1) (actualSquaredCutoffBound χ2 hb2) (2*M1) (2*M2) γ c C
    (by positivity) (by positivity) (actualCutoffSquaredLip χ1 hb1 M1 hM1 hLip1)
    (actualCutoffSquaredLip χ2 hb2 M2 hM2 hLip2) hγ hγ1 hc hC u hU hE hW
  have he (i n:ℕ):F i n (F i n (u n))=
      actualDegreeCutoffPack n
        (actualCutoffTorusSymbol χ1s χ2s γ c C ((i+1:ℕ):ℝ) n)
        (actualCutoffTorusSymbol_measurable χ1s χ2s hm1s hm2s γ c C ((i+1:ℕ):ℝ) n)
        (actualCutoffTorusSymbol_bound χ1s χ2s (actualSquaredCutoffBound χ1 hb1) (actualSquaredCutoffBound χ2 hb2) γ c C ((i+1:ℕ):ℝ) n) (u n):=by
    apply lp.ext
    have hUn:Summable fun B:Finset Site=>‖u n B‖^2:=by simpa using (lp.memℓp (u n)).summable (by norm_num)
    exact actualDoubleLogSquaredCutoff χ1 χ2 hm1 hm2 hb1 hb2 γ c C ((i+1:ℕ):ℝ) n (u n) hUn
  simp_rw [he]
  exact H

#print axioms actualOrdinaryPinRaiseSquaredGlobalStrong
end
end ASEPTwoPin
