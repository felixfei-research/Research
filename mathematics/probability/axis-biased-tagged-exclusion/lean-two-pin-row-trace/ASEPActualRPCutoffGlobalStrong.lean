import ASEPActualRPCutoffUniform
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 800000

theorem actualRPCutoffGlobalStrong (χ1 χ2:ℝ→ℝ) (h1:ContinuousAt χ1 0) (h2:ContinuousAt χ2 0)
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
    Tendsto (fun i=>∑'n,|(actualRPFormL2 (actualDegreeBoundedCutoff n (p i n) (hp i n) (hb i n) (g n) (hg n)) (g n)).re|) atTop (𝓝 0):=by
  intro p hp hb
  let E:=fun n=>complexExchangeEnergy n (g n)
  let f:=fun i n=>|(actualRPFormL2 (actualDegreeBoundedCutoff n (p i n) (hp i n) (hb i n) (g n) (hg n)) (g n)).re|
  obtain ⟨K,hK,hbound⟩:=actualRPCutoffUniform χ1 χ2 hm1 hm2 hb1 hb2 γ c C hγ hγ1 hc hC r hr0 hrtail hr
  let b:=fun n=>Real.sqrt K.toReal*(E n).toReal
  have hEn:∀n,E n≠⊤:=fun n=>ne_top_of_le_ne_top hE (ENNReal.le_tsum n)
  have hEs:Summable fun n=>(E n).toReal:=ENNReal.summable_toReal hE
  have hfb:∀i n,f i n≤b n:=by
    intro i n
    have hh:ENNReal.ofReal ((f i n)^2)≤K*(E n)^2:=hbound (i:ℝ) n (g n) (hg n) (hcard n)
    have hfin:K*(E n)^2≠⊤:=ENNReal.mul_ne_top hK (by rw [pow_two]; exact ENNReal.mul_ne_top (hEn n) (hEn n))
    have h:((ENNReal.ofReal ((f i n)^2)).toReal)≤(K*(E n)^2).toReal:=(ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hfin).2 hh
    rw [ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_mul,ENNReal.toReal_pow] at h
    have he:(b n)^2=K.toReal*(E n).toReal^2:=by unfold b;rw [mul_pow,Real.sq_sqrt ENNReal.toReal_nonneg]
    have hf0:0≤f i n:=abs_nonneg _
    have hb0:0≤b n:=by unfold b;positivity
    exact (sq_le_sq₀ hf0 hb0).1 (h.trans_eq he.symm)
  have hlim:∀n,Tendsto (fun i=>f i n) atTop (𝓝 0):=fun n=>
    actualRPCutoffFixedDegreeStrong n (fun i=>p i n) (fun i=>hp i n) (fun i=>hb i n)
      (actualCutoffTorusSymbol_tendsto_ae χ1 χ2 h1 h2 hχ1 hχ2 γ c C n) (g n) (hg n) (hcard n) (hEn n)
  exact actualSummableDominatedCount f b (hEs.mul_left _) (fun _=>by dsimp [b];positivity) (fun _ _=>abs_nonneg _) hfb hlim

#print axioms actualRPCutoffGlobalStrong
end
end ASEPTwoPin
