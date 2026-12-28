import ASEPActualCutoffPackedL2
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def actualVacancyPackedLp (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (a:Site) (g:GlobalCloudL2):GlobalCloudL2:=
  ⟨actualVacancyBlock ρ a g,memℓp_gen (by
    have h:=actualVacancyGlobalMassContraction ρ hρ hρ1 a g
    rw [←actualGlobalCloudL2_mass] at h
    have hh:=ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
    simpa [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal hh)⟩

theorem actualVacancyPackedLpNorm (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (a:Site) (g:GlobalCloudL2):
    ‖actualVacancyPackedLp ρ hρ hρ1 a g‖≤‖g‖:=by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp
  rw [actualGlobalCloudL2_mass,actualGlobalCloudL2_mass]
  exact actualVacancyGlobalMassContraction ρ hρ hρ1 a g

theorem actualVacancyPackedLpSub (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (a:Site) (f g:GlobalCloudL2):
    actualVacancyPackedLp ρ hρ hρ1 a (f-g)=actualVacancyPackedLp ρ hρ hρ1 a f-actualVacancyPackedLp ρ hρ hρ1 a g:=by
  apply lp.ext
  funext B
  rw [lp.coeFn_sub,Pi.sub_apply]
  change actualVacancyBlock ρ a (f-g:GlobalCloudL2) B=actualVacancyBlock ρ a f B-actualVacancyBlock ρ a g B
  rw [lp.coeFn_sub]
  exact congrFun (actualVacancyBlock_sub ρ a f g) B

theorem actualVacancyPackedLpContinuous (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (a:Site):Continuous (actualVacancyPackedLp ρ hρ hρ1 a):=by
  apply LipschitzWith.continuous (K:=1)
  apply LipschitzWith.of_dist_le_mul
  intro f g
  simp only [NNReal.coe_one,one_mul,dist_eq_norm,←actualVacancyPackedLpSub]
  exact actualVacancyPackedLpNorm ρ hρ hρ1 a (f-g)

theorem actualVacancyLowInputCommutatorStrong (p:ℕ→ℕ→UnitTorus2→ℝ) (hp:∀i n,Measurable (p i n))
    (hb:∀i n z,0≤p i n z∧p i n z≤1)
    (hlim:∀n,∀ᵐ z:UnitTorus2 ∂volume,Tendsto (fun i=>p i n z) atTop (𝓝 1))
    (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (a:Site) (v:GlobalCloudL2):
    Tendsto (fun i=>actualVacancyPackedLp ρ hρ hρ1 a (actualPackedCutoffLp (p i) (hp i) (hb i) v)-
      actualPackedCutoffLp (p i) (hp i) (hb i) (actualVacancyPackedLp ρ hρ hρ1 a v)) atTop (𝓝 0):=by
  have h1:=actualPackedCutoffLpStrong p hp hb hlim v
  have h2:=actualPackedCutoffLpStrong p hp hb hlim (actualVacancyPackedLp ρ hρ hρ1 a v)
  have h3:=(actualVacancyPackedLpContinuous ρ hρ hρ1 a).continuousAt.tendsto.comp h1
  simpa using h3.sub h2

theorem actualVacancyDoubleLogLowInputCommutatorStrong (χ1 χ2:ℝ→ℝ) (h1:ContinuousAt χ1 0) (h2:ContinuousAt χ2 0)
    (hm1:Measurable χ1) (hm2:Measurable χ2) (hχ1:χ1 0=1) (hχ2:χ2 0=1)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (γ c C ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (a:Site) (v:GlobalCloudL2):
    let p:=fun (i n:ℕ)=>actualCutoffTorusSymbol χ1 χ2 γ c C (i:ℝ) n
    let hp:=fun (i n:ℕ)=>actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C (i:ℝ) n
    let hb:=fun (i n:ℕ)=>actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C (i:ℝ) n
    Tendsto (fun i=>actualVacancyPackedLp ρ hρ hρ1 a (actualPackedCutoffLp (p i) (hp i) (hb i) v)-
      actualPackedCutoffLp (p i) (hp i) (hb i) (actualVacancyPackedLp ρ hρ hρ1 a v)) atTop (𝓝 0):=by
  intro p hp hb
  exact actualVacancyLowInputCommutatorStrong p hp hb
     (fun n=>actualCutoffTorusSymbol_tendsto_ae χ1 χ2 h1 h2 hχ1 hχ2 γ c C n) ρ hρ hρ1 a v

#print axioms actualVacancyPackedLpNorm
#print axioms actualVacancyPackedLpContinuous
#print axioms actualVacancyDoubleLogLowInputCommutatorStrong
end
end ASEPTwoPin
