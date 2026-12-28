import ASEPActualVacancyCommutatorLinearity
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 1600000

theorem actualVacancyFullCommutatorStrong (χ1 χ2:ℝ→ℝ) (h1:ContinuousAt χ1 0) (h2:ContinuousAt χ2 0)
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
    let V:=fun n=>actualTaggedDifference j (u n)
    let hV:=fun n=>actualTaggedDifference_l2 j (u n) (hu n)
    Tendsto (fun i=>∑'n,homogeneousSqMass n (actualDegreeVacancyCommutator ρ a V hV (p i) (hp i) (hb i) n)) atTop (𝓝 0):=by
  intro p hp hb V hV
  let H:=actualHighTaggedOutput r j u hu
  let hH:=actualHighTaggedOutput_l2 r j u hu
  let L:=actualLowTaggedDegree r j u hu
  let hL:=actualLowTaggedDegree_l2 r j u hu
  have hHsub:H=(fun m B=>V m B-L m B):=by
    funext m
    exact actualHighTaggedDegree_sub r j u hu hcard m
  have hhighlim:Tendsto (fun i=>∑'n,homogeneousSqMass n (actualDegreeVacancyCommutator ρ a H hH (p i) (hp i) (hb i) n)) atTop (𝓝 0):=
    actualVacancyHighInputFullStrong χ1 χ2 h1 h2 hm1 hm2 M1 M2 hM1 hM2 hLip1 hLip2 hχ1 hχ2 hb1 hb2 γ c C ρ hγ hγ1 hc hC hρ0 hρ j a u hu hcard hE hW r hr hrtail hhigh
  have hlowlim:Tendsto (fun i=>∑'n,homogeneousSqMass n (actualDegreeVacancyCommutator ρ a L hL (p i) (hp i) (hb i) n)) atTop (𝓝 0):=
    actualVacancyLowInputDegreeStrong χ1 χ2 h1 h2 hm1 hm2 hχ1 hχ2 hb1 hb2 γ c C ρ hγ hγ1 hc hC hρ0 hρ j a u hu hcard hE hW r hr hrtail
  have ht:Tendsto (fun i=>2*((∑'n,homogeneousSqMass n (actualDegreeVacancyCommutator ρ a H hH (p i) (hp i) (hb i) n))+
    (∑'n,homogeneousSqMass n (actualDegreeVacancyCommutator ρ a L hL (p i) (hp i) (hb i) n)))) atTop (𝓝 0):=by
    have hh:=hhighlim.add hlowlim
    simpa only [add_zero,mul_zero] using ENNReal.Tendsto.mul (a:=2) (b:=0) tendsto_const_nhds (Or.inr (by simp)) (by simpa only [add_zero] using hh) (Or.inr (by finiteness))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _=>zero_le _)
  intro i
  dsimp only
  rw [←ENNReal.tsum_add,←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro n
  have hsub:=actualDegreeVacancyCommutator_sub ρ a V L hV hL (p i) (hp i) (hb i) n
  have hcongr:actualDegreeVacancyCommutator ρ a H hH (p i) (hp i) (hb i) n=
      actualDegreeVacancyCommutator ρ a (fun m B=>V m B-L m B) (fun m=>actualL2_sub _ _ (hV m) (hL m)) (p i) (hp i) (hb i) n:=by
    congr 1
  rw [←hcongr] at hsub
  have he:actualDegreeVacancyCommutator ρ a V hV (p i) (hp i) (hb i) n=
    (fun B=>actualDegreeVacancyCommutator ρ a H hH (p i) (hp i) (hb i) n B+actualDegreeVacancyCommutator ρ a L hL (p i) (hp i) (hb i) n B):=by
    funext B
    have hh:=congrFun hsub B
    linear_combination -hh
  rw [he]
  exact homogeneousSqMass_add n _ _

#print axioms actualVacancyFullCommutatorStrong
end
end ASEPTwoPin
