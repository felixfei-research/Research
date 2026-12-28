import ASEPActualVacancySquaredTrueConvergence
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualReferenceDoubleLogCutoffStrong (χ1 χ2:ℝ→ℝ) (h1:ContinuousAt χ1 0) (h2:ContinuousAt χ2 0)
    (hm1:Measurable χ1) (hm2:Measurable χ2) (hχ1:χ1 0=1) (hχ2:χ2 0=1)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1) (γ c C:ℝ)
    (u:ℕ→Finset Site→ℂ) (hu:∀n,Summable fun B=>‖u n B‖^2) (hE:(∑'n,complexExchangeEnergy n (u n))≠⊤):
    let p:=fun (i n:ℕ)=>actualCutoffTorusSymbol χ1 χ2 γ c C (i:ℝ) n
    let hp:=fun (i n:ℕ)=>actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C (i:ℝ) n
    let hb:=fun (i n:ℕ)=>actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C (i:ℝ) n
    let Fu:=fun i n=>actualDegreeBoundedCutoff n (p i n) (hp i n) (hb i n) (u n) (hu n)
    let F2u:=fun i n=>actualDegreeBoundedCutoff n (p i n) (hp i n) (hb i n) (Fu i n) (actualDegreeBoundedCutoffL2 n (p i n) (hp i n) (hb i n) (u n) (hu n))
    Tendsto (fun i=>∑'n,complexExchangeEnergy n (fun B=>Fu i n B-u n B)) atTop (𝓝 0) ∧
    Tendsto (fun i=>∑'n,complexExchangeEnergy n (fun B=>F2u i n B-u n B)) atTop (𝓝 0):=by
  intro p hp hb Fu F2u
  have hlim:∀n,∀ᵐ z:UnitTorus2 ∂volume,Tendsto (fun i=>p i n z) atTop (𝓝 1):=
    fun n=>actualCutoffTorusSymbol_tendsto_ae χ1 χ2 h1 h2 hχ1 hχ2 γ c C n
  refine ⟨actualGlobalDegreeBoundedCutoffEnergyStrong p hp hb hlim u hu hE,?_⟩
  let q:=fun i n z=>(p i n z)^2
  have hq:∀i n,Measurable (q i n):=fun i n=>(hp i n).pow_const 2
  have hqb:∀i n z,0≤q i n z∧q i n z≤1:=fun i n z=>⟨sq_nonneg _,by nlinarith [(hb i n z).1,(hb i n z).2,mul_nonneg (hb i n z).1 (sub_nonneg.mpr (hb i n z).2)]⟩
  have hqlim:∀n,∀ᵐ z:UnitTorus2 ∂volume,Tendsto (fun i=>q i n z) atTop (𝓝 1):=by
    intro n;filter_upwards [hlim n] with z hz;simpa [q] using hz.pow 2
  have he:∀i n,F2u i n=actualDegreeBoundedCutoff n (q i n) (hq i n) (hqb i n) (u n) (hu n):=
    fun i n=>actualDegreeBoundedCutoff_sq n (p i n) (hp i n) (hb i n) (u n) (hu n)
  simp_rw [he]
  exact actualGlobalDegreeBoundedCutoffEnergyStrong q hq hqb hqlim u hu hE

#print axioms actualReferenceDoubleLogCutoffStrong
end
end ASEPTwoPin
