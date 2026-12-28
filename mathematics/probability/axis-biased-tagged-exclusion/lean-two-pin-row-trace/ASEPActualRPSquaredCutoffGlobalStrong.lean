import ASEPActualRPCutoffGlobalStrong
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 800000

theorem actualRPSquaredCutoffGlobalStrong (χ1 χ2:ℝ→ℝ) (h1:ContinuousAt χ1 0) (h2:ContinuousAt χ2 0)
    (hm1:Measurable χ1) (hm2:Measurable χ2) (hχ1:χ1 0=1) (hχ2:χ2 0=1)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (γ c C:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C)
    (r:ℕ→ℝ) (hr0:∀n,0≤r n) (hrtail:∃N:ℕ,∀n≥N,r n≤C*actualVacancyCutoffDelta γ c n)
    (hr:∀n,C*actualVacancyCutoffDelta γ c n≤r n)
    (g:ℕ→Finset Site→ℂ) (hg:∀n,Summable fun B=>‖g n B‖^2) (hcard:∀n B,B.card≠n→g n B=0)
    (hE:(∑'n,complexExchangeEnergy n (g n))≠⊤):
    let p:=fun (i n:ℕ)=>actualCutoffTorusSymbol χ1 χ2 γ c C (i:ℝ) n
    let hp:=fun (i n:ℕ)=>actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C (i:ℝ) n
    let hb:=fun (i n:ℕ)=>actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C (i:ℝ) n
    let Fg:=fun i n=>actualDegreeBoundedCutoff n (p i n) (hp i n) (hb i n) (g n) (hg n)
    let F2g:=fun i n=>actualDegreeBoundedCutoff n (p i n) (hp i n) (hb i n) (Fg i n)
      (actualDegreeBoundedCutoffL2 n (p i n) (hp i n) (hb i n) (g n) (hg n))
    Tendsto (fun i=>∑'n,|(actualRPFormL2 (F2g i n) (g n)).re|) atTop (𝓝 0):=by
  intro p hp hb Fg F2g
  let χ1s:=fun x=>χ1 x^2
  let χ2s:=fun x=>χ2 x^2
  have h1s:ContinuousAt χ1s 0:=h1.pow 2
  have h2s:ContinuousAt χ2s 0:=h2.pow 2
  have h1z:χ1s 0=1:=by simp [χ1s,hχ1]
  have h2z:χ2s 0=1:=by simp [χ2s,hχ2]
  have h1m:Measurable χ1s:=hm1.pow_const 2
  have h2m:Measurable χ2s:=hm2.pow_const 2
  have hs:=actualRPCutoffGlobalStrong χ1s χ2s h1s h2s h1m h2m h1z h2z
    (actualSquaredCutoffBound χ1 hb1) (actualSquaredCutoffBound χ2 hb2) γ c C hγ hγ1 hc hC r hr0 hrtail hr g hg hcard hE
  have he:∀i n,F2g i n=
      actualDegreeBoundedCutoff n (actualCutoffTorusSymbol χ1s χ2s γ c C (i:ℝ) n)
        (actualCutoffTorusSymbol_measurable χ1s χ2s h1m h2m γ c C (i:ℝ) n)
        (actualCutoffTorusSymbol_bound χ1s χ2s (actualSquaredCutoffBound χ1 hb1) (actualSquaredCutoffBound χ2 hb2) γ c C (i:ℝ) n) (g n) (hg n):=
    fun i n=>actualDoubleLogSquaredCutoff χ1 χ2 hm1 hm2 hb1 hb2 γ c C (i:ℝ) n (g n) (hg n)
  simp_rw [he]
  exact hs

#print axioms actualRPSquaredCutoffGlobalStrong
end
end ASEPTwoPin
