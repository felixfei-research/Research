import ASEPActualConveyorCommutatorUniform
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 800000

theorem actualConveyorCommutatorGlobalStrong (χ1 χ2:ℝ→ℝ) (hm1:Measurable χ1) (hm2:Measurable χ2)
    (h1:ContinuousAt χ1 0) (h2:ContinuousAt χ2 0) (hχ1:χ1 0=1) (hχ2:χ2 0=1)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (γ c C:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C)
    (r:ℕ→ℝ) (hr0:∀n,0≤r n) (hrtail:∃N:ℕ,∀n≥N,r n≤C*actualVacancyCutoffDelta γ c n)
    (hr:∀n,C*actualVacancyCutoffDelta γ c n≤r n) (rev:Bool)
    (g:ℕ→Finset Site→ℂ) (hg:∀n,Summable fun B=>‖g n B‖^2) (hcard:∀n B,B.card≠n→g n B=0)
    (hE:(∑'n,complexExchangeEnergy n (g n))≠⊤):
    let p:=fun (i n:ℕ)=>actualCutoffTorusSymbol χ1 χ2 γ c C (i:ℝ) n
    let hp:=fun (i n:ℕ)=>actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C (i:ℝ) n
    let hb:=fun (i n:ℕ)=>actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C (i:ℝ) n
    let D:=actualOrientedConveyorDifference rev
    let V:=fun n=>D (g n)
    let hV:=fun n=>actualOrientedConveyorDifference_l2 rev (g n) (hg n)
    Tendsto (fun i=>∑'n,homogeneousSqMass n (fun B=>D (actualDegreeBoundedCutoff n (p i n) (hp i n) (hb i n) (g n) (hg n)) B-
      actualDegreeBoundedCutoff n (p i n) (hp i n) (hb i n) (V n) (hV n) B)) atTop (𝓝 0):=by
  intro p hp hb D V hV
  let E:=fun n=>complexExchangeEnergy n (g n)
  let F:=fun i n=>homogeneousSqMass n (fun B=>D (actualDegreeBoundedCutoff n (p i n) (hp i n) (hb i n) (g n) (hg n)) B-
      actualDegreeBoundedCutoff n (p i n) (hp i n) (hb i n) (V n) (hV n) B)
  obtain ⟨K,hK,hbound⟩:=actualConveyorCommutatorUniform χ1 χ2 hm1 hm2 hb1 hb2 γ c C hγ hγ1 hc hC r hr0 hrtail hr
  have hEn:∀n,E n≠⊤:=fun n=>ne_top_of_le_ne_top hE (ENNReal.le_tsum n)
  have hF:∀i n,F i n≤K*E n:=fun i n=>hbound (i:ℝ) rev n (g n) (hg n) (hcard n)
  have hFt:∀i n,F i n≠⊤:=fun i n=>ne_top_of_le_ne_top (ENNReal.mul_ne_top hK (hEn n)) (hF i n)
  have hS:Summable fun n=>(E n).toReal:=ENNReal.summable_toReal hE
  let f:=fun i n=>(F i n).toReal
  let b:=fun n=>K.toReal*(E n).toReal
  have hfb:∀i n,f i n≤b n:=by
    intro i n
    have h:=(ENNReal.toReal_le_toReal (hFt i n) (ENNReal.mul_ne_top hK (hEn n))).2 (hF i n)
    simpa [f,b,ENNReal.toReal_mul] using h
  have hlimF:∀n,Tendsto (fun i=>F i n) atTop (𝓝 0):=by
    intro n
    by_cases hn:0<n
    · simpa [F,actualDegreeBoundedCutoff,hn] using
        actualConveyorCommutatorFixedDegreeStrong n hn (fun i=>p i n) (fun i=>hp i n) (fun i=>hb i n)
          (actualCutoffTorusSymbol_tendsto_ae χ1 χ2 h1 h2 hχ1 hχ2 γ c C n) rev (g n) (hg n)
    · have he:∀i,F i n=0:=by
        intro i;unfold F actualDegreeBoundedCutoff;rw [dif_neg hn];simp [V,hn,homogeneousSqMass]
      simp [he]
  have hfLim:∀n,Tendsto (fun i=>f i n) atTop (𝓝 0):=by
    intro n
    simpa [f] using (ENNReal.tendsto_toReal (a:=0) (by simp)).comp (hlimF n)
  have h:=actualSummableDominatedCount f b (hS.mul_left K.toReal) (fun _=>by dsimp [b];positivity)
    (fun _ _=>ENNReal.toReal_nonneg) hfb hfLim
  change Tendsto (fun i=>∑'n,F i n) atTop (𝓝 0)
  have he:∀i,(∑'n,F i n)=ENNReal.ofReal (∑'n,f i n):=by
    intro i
    have hfS:Summable (f i):=Summable.of_nonneg_of_le (fun _=>ENNReal.toReal_nonneg) (hfb i) (hS.mul_left K.toReal)
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _=>ENNReal.toReal_nonneg) hfS]
    apply tsum_congr
    intro n
    exact (ENNReal.ofReal_toReal (hFt i n)).symm
  simp_rw [he]
  simpa using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h

#print axioms actualConveyorCommutatorGlobalStrong
end
end ASEPTwoPin
