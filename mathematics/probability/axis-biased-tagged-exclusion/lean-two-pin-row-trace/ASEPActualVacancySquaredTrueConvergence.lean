import ASEPActualDoubleLogSquaredCutoff
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 1600000

theorem actualVacancySquaredCutoffTrueConvergence (χ1 χ2:ℝ→ℝ) (h1:ContinuousAt χ1 0) (h2:ContinuousAt χ2 0)
    (hm1:Measurable χ1) (hm2:Measurable χ2) (M1 M2:ℝ) (hM1:0≤M1) (hM2:0≤M2)
    (hLip1:∀x y,|χ1 x-χ1 y|≤M1*|x-y|) (hLip2:∀x y,|χ2 x-χ2 y|≤M2*|x-y|) (hχ1:χ1 0=1) (hχ2:χ2 0=1)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (γ c C ρ:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C) (hρ0:0≤ρ) (hρ:ρ<1)
    (j:TaggedShiftKind) (a:Site) (u:ℕ→Finset Site→ℂ) (hu:∀n,Summable fun B=>‖u n B‖^2)
    (hcard:∀n B,B.card≠n→u n B=0) (hE:(∑'n,complexExchangeEnergy n (u n))≠⊤)
    (hW:Summable fun B:Finset Site=>‖actualVacancyBlock ρ a (actualFullTaggedCoefficients j u) B‖^2)
    (r:ℕ→ℝ) (hr:∀n,0≤r n) (hrtail:∃ N:ℕ,∀n≥N,r n≤C*actualVacancyCutoffDelta γ c n)
    (hhigh:∀n,C*actualVacancyCutoffDelta γ c n≤r n):
    let p:=fun (i n:ℕ)=>actualCutoffTorusSymbol χ1 χ2 γ c C (i:ℝ) n
    let hp:=fun (i n:ℕ)=>actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C (i:ℝ) n
    let hb:=fun (i n:ℕ)=>actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C (i:ℝ) n
    let Fu:=fun i n=>actualDegreeBoundedCutoff n (p i n) (hp i n) (hb i n) (u n) (hu n)
    let F2u:=fun i n=>actualDegreeBoundedCutoff n (p i n) (hp i n) (hb i n) (Fu i n) (actualDegreeBoundedCutoffL2 n (p i n) (hp i n) (hb i n) (u n) (hu n))
    Tendsto (fun i=>∑' B:Finset Site,ENNReal.ofReal (‖actualVacancyBlock ρ a (actualFullTaggedCoefficients j (fun n B=>F2u i n B-u n B)) B‖^2)) atTop (𝓝 0):=by
  intro p hp hb Fu F2u
  let χ1s:=fun x=>χ1 x^2
  let χ2s:=fun x=>χ2 x^2
  have h1s:ContinuousAt χ1s 0:=h1.pow 2
  have h2s:ContinuousAt χ2s 0:=h2.pow 2
  have h1z:χ1s 0=1:=by simp [χ1s,hχ1]
  have h2z:χ2s 0=1:=by simp [χ2s,hχ2]
  have h1m:Measurable χ1s:=hm1.pow_const 2
  have h2m:Measurable χ2s:=hm2.pow_const 2
  have hs:=actualVacancyCutoffTrueConvergence χ1s χ2s h1s h2s h1m h2m (2*M1) (2*M2) (by positivity) (by positivity)
      (actualCutoffSquaredLip χ1 hb1 M1 hM1 hLip1) (actualCutoffSquaredLip χ2 hb2 M2 hM2 hLip2) h1z h2z
      (actualSquaredCutoffBound χ1 hb1) (actualSquaredCutoffBound χ2 hb2) γ c C ρ hγ hγ1 hc hC hρ0 hρ j a u hu hcard hE hW r hr hrtail hhigh
  have he:∀i n,F2u i n=
      actualDegreeBoundedCutoff n (actualCutoffTorusSymbol χ1s χ2s γ c C (i:ℝ) n)
        (actualCutoffTorusSymbol_measurable χ1s χ2s h1m h2m γ c C (i:ℝ) n)
        (actualCutoffTorusSymbol_bound χ1s χ2s (actualSquaredCutoffBound χ1 hb1) (actualSquaredCutoffBound χ2 hb2) γ c C (i:ℝ) n) (u n) (hu n):=
    fun i n=>actualDoubleLogSquaredCutoff χ1 χ2 hm1 hm2 hb1 hb2 γ c C (i:ℝ) n (u n) (hu n)
  simp_rw [he]
  exact hs

#print axioms actualVacancySquaredCutoffTrueConvergence
end
end ASEPTwoPin
