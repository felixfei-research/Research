import ASEPActualTaggedShiftCommutatorFormula
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 800000

theorem actualTaggedShiftCommutatorGlobalStrong (χ1 χ2:ℝ→ℝ) (hm1:Measurable χ1) (hm2:Measurable χ2)
    (h1:ContinuousAt χ1 0) (h2:ContinuousAt χ2 0) (hχ1:χ1 0=1) (hχ2:χ2 0=1)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (γ c C:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C)
    (r:ℕ→ℝ) (hr0:∀n,0≤r n) (hrtail:∃N:ℕ,∀n≥N,r n≤C*actualVacancyCutoffDelta γ c n)
    (hr:∀n,C*actualVacancyCutoffDelta γ c n≤r n) (j:TaggedShiftKind)
    (g:ℕ→Finset Site→ℂ) (hg:∀n,Summable fun B=>‖g n B‖^2) (hcard:∀n B,B.card≠n→g n B=0)
    (hE:(∑'n,complexExchangeEnergy n (g n))≠⊤):
    let p:=fun (i n:ℕ)=>actualCutoffTorusSymbol χ1 χ2 γ c C (i:ℝ) n
    let hp:=fun (i n:ℕ)=>actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C (i:ℝ) n
    let hb:=fun (i n:ℕ)=>actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C (i:ℝ) n
    Tendsto (fun i=>∑'n,homogeneousSqMass n (actualTaggedDegreeCommutator n (p i n) (hp i n) (hb i n) j (g n) (hg n))) atTop (𝓝 0):=by
  intro p hp hb
  cases j
  · simp_rw [actualTaggedHorizontalForwardCommutator]
    have he:∀n,homogeneousSqMass n (0:Finset Site→ℂ)=0:=by intro n;unfold homogeneousSqMass;simp
    simp [he]
  · simp_rw [actualTaggedHorizontalReverseCommutator]
    have he:∀n,homogeneousSqMass n (0:Finset Site→ℂ)=0:=by intro n;unfold homogeneousSqMass;simp
    simp [he]
  · simp_rw [actualTaggedForwardCommutatorFormula,actualDiagonalCloudTranslateMass]
    exact actualConveyorCommutatorGlobalStrong χ1 χ2 hm1 hm2 h1 h2 hχ1 hχ2 hb1 hb2 γ c C hγ hγ1 hc hC r hr0 hrtail hr false g hg hcard hE
  · let k:Fin 2→ℤ:=Pi.single (1:Fin 2) 1
    let G:=fun n=>actualDiagonalCloudTranslate k (g n)
    let hG:=fun n=>actualDiagonalCloudTranslate_l2 k (g n) (hg n)
    have hGc:∀n B,B.card≠n→G n B=0:=by
      intro n B hB;unfold G actualDiagonalCloudTranslate
      exact hcard n _ (by rwa [jointShiftCloud_card])
    have hGE:(∑'n,complexExchangeEnergy n (G n))≠⊤:=by
      unfold G;simp_rw [actualCloudTranslateEnergy];exact hE
    simp_rw [actualTaggedReverseCommutatorFormula]
    exact actualConveyorCommutatorGlobalStrong χ1 χ2 hm1 hm2 h1 h2 hχ1 hχ2 hb1 hb2 γ c C hγ hγ1 hc hC r hr0 hrtail hr true G hG hGc hGE

#print axioms actualTaggedShiftCommutatorGlobalStrong
end
end ASEPTwoPin
