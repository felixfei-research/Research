import ASEPActualVacancyLowOutputBlocks
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def actualDoubleLogPlateauScalar (χ1 χ2:ℝ→ℝ) (γ R:ℝ) (n:ℕ):ℂ:=
  if n=0 then 1 else (actualDoubleLogCutoff χ1 χ2 γ 0 R n:ℂ)

theorem actualDoubleLogPlateauScalar_bound (χ1 χ2:ℝ→ℝ) (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (γ R:ℝ) (n:ℕ):‖actualDoubleLogPlateauScalar χ1 χ2 γ R n‖≤1:=by
  unfold actualDoubleLogPlateauScalar
  split_ifs
  · simp
  · rw [Complex.norm_real,Real.norm_eq_abs]
    unfold actualDoubleLogCutoff
    rw [abs_of_nonneg (mul_nonneg (hb1 _).1 (hb2 _).1)]
    exact mul_le_one₀ (hb1 _).2 (hb2 _).1 (hb2 _).2

theorem actualDoubleLogPlateauScalar_tendsto (χ1 χ2:ℝ→ℝ) (h1:ContinuousAt χ1 0) (h2:ContinuousAt χ2 0)
    (hχ1:χ1 0=1) (hχ2:χ2 0=1) (γ:ℝ) (n:ℕ):
    Tendsto (fun i:ℕ=>actualDoubleLogPlateauScalar χ1 χ2 γ (i:ℝ) n) atTop (𝓝 1):=by
  by_cases h:n=0
  · simp [actualDoubleLogPlateauScalar,h]
  · unfold actualDoubleLogPlateauScalar
    simp only [h,if_false]
    unfold actualDoubleLogCutoff
    let a:=actualCutoffFirstArgument γ 0 n
    let b:=actualCutoffSecondArgument γ 0 n
    have ht:Tendsto (fun i:ℕ=>(i:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hA:Tendsto (fun i:ℕ=>χ1 (a/(i:ℝ))) atTop (𝓝 1):=by
      have ha:Tendsto (fun i:ℕ=>a/(i:ℝ)) atTop (𝓝 0):=by simpa [div_eq_mul_inv] using ht.const_mul a
      rw [←hχ1];exact h1.tendsto.comp ha
    have hB:Tendsto (fun i:ℕ=>χ2 (b/(i:ℝ))) atTop (𝓝 1):=by
      have ha:Tendsto (fun i:ℕ=>b/(i:ℝ)) atTop (𝓝 0):=by simpa [div_eq_mul_inv] using ht.const_mul b
      rw [←hχ2];exact h2.tendsto.comp ha
    have h: Tendsto (fun i:ℕ=>((χ1 (a/(i:ℝ))*χ2 (b/(i:ℝ))):ℂ)) atTop (𝓝 ((1*1:ℝ):ℂ)):=by simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp (hA.mul hB)
    simpa [a,b] using h

theorem actualVacancyHighLowCommutatorBlockStrong (χ1 χ2:ℝ→ℝ) (h1:ContinuousAt χ1 0) (h2:ContinuousAt χ2 0)
    (hm1:Measurable χ1) (hm2:Measurable χ2) (hχ1:χ1 0=1) (hχ2:χ2 0=1)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (γ c C ρ:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C) (hρ:ρ<1)
    (j:TaggedShiftKind) (a:Site) (u:ℕ→Finset Site→ℂ) (hu:∀n,Summable fun B=>‖u n B‖^2)
    (hcard:∀n B,B.card≠n→u n B=0) (hE:(∑'n,complexExchangeEnergy n (u n))≠⊤)
    (hW:Summable fun B:Finset Site=>‖actualVacancyBlock ρ a (actualFullTaggedCoefficients j u) B‖^2)
    (r:ℕ→ℝ) (hr:∀n,0≤r n) (hrtail:∃ N:ℕ,∀n≥N,r n≤C*actualVacancyCutoffDelta γ c n)
    (b:VacancyCenteredKind):
    let p:=fun (i n:ℕ)=>actualCutoffTorusSymbol χ1 χ2 γ c C (i:ℝ) n
    let hp:=fun (i n:ℕ)=>actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C (i:ℝ) n
    let hb:=fun (i n:ℕ)=>actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C (i:ℝ) n
    let s:=fun (i n:ℕ)=>actualDoubleLogPlateauScalar χ1 χ2 γ (i:ℝ) (actualVacancyCenteredSourceDegree b n)
    let g:=actualVacancyLowCenteredHigh b a r j u hu
    let hg:=actualVacancyLowCenteredHigh_l2 b a r j u hu
    Tendsto (fun i=>∑'n,homogeneousSqMass n (fun B=>s i n*g n B-actualDegreeBoundedCutoff n (p i n) (hp i n) (hb i n) (g n) (hg n) B)) atTop (𝓝 0):=by
  intro p hp hb s g hg
  exact actualDegreeScalarMinusCutoffStrong s
    (fun i n=>actualDoubleLogPlateauScalar_bound χ1 χ2 hb1 hb2 γ (i:ℝ) (actualVacancyCenteredSourceDegree b n))
    (fun n=>actualDoubleLogPlateauScalar_tendsto χ1 χ2 h1 h2 hχ1 hχ2 γ (actualVacancyCenteredSourceDegree b n))
    p hp hb
    (fun n=>actualCutoffTorusSymbol_tendsto_ae χ1 χ2 h1 h2 hχ1 hχ2 γ c C n) g hg
    (actualVacancyLowCenteredHigh_mass γ c C ρ hγ hγ1 hc hC hρ j a u hu hcard hE hW r hr hrtail b)

#print axioms actualDoubleLogPlateauScalar_tendsto
#print axioms actualVacancyHighLowCommutatorBlockStrong
end
end ASEPTwoPin
