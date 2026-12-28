import ASEPActualVacancyFullHighStrong
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 1600000

theorem actualVacancyHighInputFullStrong (χ1 χ2:ℝ→ℝ) (h1:ContinuousAt χ1 0) (h2:ContinuousAt χ2 0)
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
    let H:=actualHighTaggedOutput r j u hu
    let hH:=actualHighTaggedOutput_l2 r j u hu
    let FH:=fun i m=>actualDegreeBoundedCutoff m (p i m) (hp i m) (hb i m) (H m) (hH m)
    let hFH:=fun i m=>actualDegreeBoundedCutoffL2 m (p i m) (hp i m) (hb i m) (H m) (hH m)
    let MH:=fun n=>actualVacancyDegreeOutput ρ a H n
    let hMH:=fun n=>actualVacancyDegreeOutput_l2 ρ a H hH n
    let MFH:=fun i n=>actualVacancyDegreeOutput ρ a (FH i) n
    let _hMFH:=fun i n=>actualVacancyDegreeOutput_l2 ρ a (FH i) (hFH i) n
    let FMH:=fun i n=>actualDegreeBoundedCutoff n (p i n) (hp i n) (hb i n) (MH n) (hMH n)
    let _hFMH:=fun i n=>actualDegreeBoundedCutoffL2 n (p i n) (hp i n) (hb i n) (MH n) (hMH n)
    Tendsto (fun i=>∑'n,homogeneousSqMass n ((fun B=>MFH i n B-FMH i n B))) atTop (𝓝 0):=by
  intro p hp hb H hH FH hFH MH hMH MFH hMFH FMH hFMH
  have hlow:=actualVacancyFullLowStrong χ1 χ2 h1 h2 hm1 hm2 hχ1 hχ2 hb1 hb2 γ c C ρ hγ hγ1 hc hC hρ j a u hu hcard hE hW r hr hrtail hhigh
  have hhighlim:=actualVacancyFullHighStrong χ1 χ2 M1 M2 γ c C ρ hm1 hm2 hb1 hb2 hLip1 hLip2 hM1 hM2 hγ.le hγ1 hc hC hρ0 hρ.le j a u hu hcard hE r hhigh
  let Q:=fun i n B=>MFH i n B-FMH i n B
  let hQ:=fun i n=>actualL2_sub _ _ (hMFH i n) (hFMH i n)
  let L:=fun i n=>actualLowOutputBlock n (r n) (Q i n) (hQ i n)
  let Hi:=fun i n=>actualHighDegreeOutput n (r n) (Q i n) (hQ i n)
  change Tendsto (fun i=>∑' n,homogeneousSqMass n (Q i n)) atTop (𝓝 0)
  have hL:Tendsto (fun i=>∑'n,homogeneousSqMass n (L i n)) atTop (𝓝 0):=hlow
  have hH':Tendsto (fun i=>∑'n,homogeneousSqMass n (Hi i n)) atTop (𝓝 0):=hhighlim
  have ht:Tendsto (fun i=>2*((∑'n,homogeneousSqMass n (L i n))+(∑'n,homogeneousSqMass n (Hi i n)))) atTop (𝓝 0):=by
    have hh:=hL.add hH'
    simpa only [add_zero,mul_zero] using ENNReal.Tendsto.mul (a:=2) (b:=0) tendsto_const_nhds (Or.inr (by simp)) (by simpa only [add_zero] using hh) (Or.inr (by finiteness))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _=>zero_le _)
  intro i
  dsimp only
  rw [←ENNReal.tsum_add,←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro n
  have he:Q i n=(fun B=>L i n B+Hi i n B):=by
    unfold Hi
    rw [actualHighDegreeOutput_eq_subLow]
    funext B
    unfold L
    ring
  rw [he]
  exact homogeneousSqMass_add n _ _

#print axioms actualVacancyHighInputFullStrong
end
end ASEPTwoPin
