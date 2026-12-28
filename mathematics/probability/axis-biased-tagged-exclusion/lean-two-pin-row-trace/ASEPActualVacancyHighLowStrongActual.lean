import ASEPActualVacancyHighLowBlockIdentity
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualVacancyHighLowActualCommutatorStrong (χ1 χ2:ℝ→ℝ) (h1:ContinuousAt χ1 0) (h2:ContinuousAt χ2 0)
    (hm1:Measurable χ1) (hm2:Measurable χ2) (hχ1:χ1 0=1) (hχ2:χ2 0=1)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (γ c C ρ:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C) (hρ:ρ<1)
    (j:TaggedShiftKind) (a:Site) (u:ℕ→Finset Site→ℂ) (hu:∀n,Summable fun B=>‖u n B‖^2)
    (hcard:∀n B,B.card≠n→u n B=0) (hE:(∑'n,complexExchangeEnergy n (u n))≠⊤)
    (hW:Summable fun B:Finset Site=>‖actualVacancyBlock ρ a (actualFullTaggedCoefficients j u) B‖^2)
    (r:ℕ→ℝ) (hr:∀n,0≤r n) (hrtail:∃ N:ℕ,∀n≥N,r n≤C*actualVacancyCutoffDelta γ c n)
    (hhigh:∀n,C*actualVacancyCutoffDelta γ c n≤r n)
    (b:VacancyCenteredKind):
    let p:=fun (i n:ℕ)=>actualCutoffTorusSymbol χ1 χ2 γ c C (i:ℝ) n
    let hp:=fun (i n:ℕ)=>actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C (i:ℝ) n
    let hb:=fun (i n:ℕ)=>actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C (i:ℝ) n
    let H:=actualHighTaggedOutput r j u hu
    let hH:=actualHighTaggedOutput_l2 r j u hu
    let FH:=fun i m=>actualDegreeBoundedCutoff m (p i m) (hp i m) (hb i m) (H m) (hH m)
    let hFH:=fun i m=>actualDegreeBoundedCutoffL2 m (p i m) (hp i m) (hb i m) (H m) (hH m)
    let MH:=fun n=>actualVacancyCenteredBlock b a H n
    let hMH:=fun n=>actualVacancyCenteredBlock_l2 b a H hH n
    let MFH:=fun i n=>actualVacancyCenteredBlock b a (FH i) n
    let hMFH:=fun i n=>actualVacancyCenteredBlock_l2 b a (FH i) (hFH i) n
    let FMH:=fun i n=>actualDegreeBoundedCutoff n (p i n) (hp i n) (hb i n) (MH n) (hMH n)
    let hFMH:=fun i n=>actualDegreeBoundedCutoffL2 n (p i n) (hp i n) (hb i n) (MH n) (hMH n)
    Tendsto (fun i=>∑'n,homogeneousSqMass n (actualLowOutputBlock n (r n) (fun B=>MFH i n B-FMH i n B) (actualL2_sub _ _ (hMFH i n) (hFMH i n)))) atTop (𝓝 0):=by
  intro p hp hb H hH FH hFH MH hMH MFH hMFH FMH hFMH
  have h:=actualVacancyHighLowCommutatorBlockStrong χ1 χ2 h1 h2 hm1 hm2 hχ1 hχ2 hb1 hb2 γ c C ρ hγ hγ1 hc hC hρ j a u hu hcard hE hW r hr hrtail b
  apply h.congr'
  apply Eventually.of_forall
  intro i
  apply tsum_congr
  intro n
  rw [actualVacancyHighLowBlockIdentity χ1 χ2 hm1 hm2 hb1 hb2 γ c C (i:ℝ) hc hC j r hhigh u hu hcard b a n]

#print axioms actualVacancyHighLowActualCommutatorStrong
end
end ASEPTwoPin
