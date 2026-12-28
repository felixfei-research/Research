import ASEPActualVacancyFullLowStrong
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 1600000

theorem actualVacancyFullHighStrong (χ1 χ2:ℝ→ℝ) (M1 M2 γ c C ρ:ℝ)
    (hm1:Measurable χ1) (hm2:Measurable χ2)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (hLip1:∀x y,|χ1 x-χ1 y|≤M1*|x-y|) (hLip2:∀x y,|χ2 x-χ2 y|≤M2*|x-y|)
    (hM1:0≤M1) (hM2:0≤M2) (hγ:0≤γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C) (hρ:0≤ρ) (hρ1:ρ≤1)
    (j:TaggedShiftKind) (a:Site) (u:ℕ→Finset Site→ℂ) (hu:∀n,Summable fun B=>‖u n B‖^2)
    (hcard:∀n B,B.card≠n→u n B=0) (hE:(∑'n,complexExchangeEnergy n (u n))≠⊤)
    (r:ℕ→ℝ) (hhigh:∀n,C*actualVacancyCutoffDelta γ c n≤r n):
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
    let hMFH:=fun i n=>actualVacancyDegreeOutput_l2 ρ a (FH i) (hFH i) n
    let FMH:=fun i n=>actualDegreeBoundedCutoff n (p i n) (hp i n) (hb i n) (MH n) (hMH n)
    let hFMH:=fun i n=>actualDegreeBoundedCutoffL2 n (p i n) (hp i n) (hb i n) (MH n) (hMH n)
    Tendsto (fun i=>∑'n,homogeneousSqMass n (actualHighDegreeOutput n (r n) (fun B=>MFH i n B-FMH i n B) (actualL2_sub _ _ (hMFH i n) (hFMH i n)))) atTop (𝓝 0):=by
  intro p hp hb H hH FH hFH MH hMH MFH hMFH FMH hFMH
  let E:=∑'n,complexExchangeEnergy n (u n)
  let D:=fun (i:ℕ)=>256*ENNReal.ofReal (((M1+M2)/(i:ℝ))^2)*E
  have ht:Tendsto (fun i:ℕ=>(i:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hdiv:Tendsto (fun i:ℕ=>(M1+M2)/(i:ℝ)) atTop (𝓝 0):=by simpa [div_eq_mul_inv] using ht.const_mul (M1+M2)
  have hsq:Tendsto (fun i:ℕ=>((M1+M2)/(i:ℝ))^2) atTop (𝓝 0):=by simpa using hdiv.pow 2
  have hreal:Tendsto (fun i:ℕ=>ENNReal.ofReal (((M1+M2)/(i:ℝ))^2)) atTop (𝓝 0):=by simpa using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsq
  have hD:Tendsto D atTop (𝓝 0):=by
    have he:Tendsto (fun i:ℕ=>256*ENNReal.ofReal (((M1+M2)/(i:ℝ))^2)) atTop (𝓝 0):=by
      simpa only [mul_zero] using ENNReal.Tendsto.mul (a:=256) (b:=0) tendsto_const_nhds (Or.inr (by simp)) hreal (Or.inr (by finiteness))
    simpa only [D,zero_mul] using ENNReal.Tendsto.mul (a:=0) (b:=E) he (Or.inr hE) tendsto_const_nhds (Or.inr (by simp))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hD (Eventually.of_forall (fun _=>zero_le _))
  filter_upwards [eventually_ge_atTop (1:ℕ)] with i hi
  have hi0 : 0 < i :=by omega
  have hiR : 0 < (i:ℝ) :=by exact_mod_cast hi0
  have hh:=actualVacancyDoubleLogHighHighBound χ1 χ2 M1 M2 γ (i:ℝ) ρ hiR hM1 hM2 hγ hγ1 hρ hρ1 hb1 hb2 hLip1 hLip2 r j a u hu
  dsimp only at hh
  apply le_trans _ hh
  apply le_of_eq
  apply tsum_congr
  intro n
  rw [actualVacancyFullHighCommutatorIdentity χ1 χ2 hm1 hm2 hb1 hb2 γ c C (i:ℝ) ρ hc hC j r hhigh u hu hcard a n]

#print axioms actualVacancyFullHighStrong
end
end ASEPTwoPin
