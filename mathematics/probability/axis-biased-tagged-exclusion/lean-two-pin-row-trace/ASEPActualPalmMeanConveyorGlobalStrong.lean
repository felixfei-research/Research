import ASEPActualPalmMeanConveyorCutoffExact
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def actualDegreeCutoffPack (n:ℕ) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1) (g:GlobalCloudL2):GlobalCloudL2:=
  actualCloudPack (actualDegreeBoundedCutoff n p hp hb g (by simpa using (lp.memℓp g).summable (by norm_num)))
    (actualDegreeBoundedCutoffL2 n p hp hb g _)

theorem actualDegreeCutoffPackPos (n:ℕ) (hn:0<n) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1) (g:GlobalCloudL2):
    actualDegreeCutoffPack n p hp hb g=actualFixedCutoffLp n hn p hp hb g:=by
  apply lp.ext
  exact (dif_pos hn)

theorem actualDegreeCutoffPackZero (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1) (g:GlobalCloudL2):
    actualDegreeCutoffPack 0 p hp hb g=g:=by
  apply lp.ext
  change actualDegreeBoundedCutoff 0 p hp hb g (by simpa using (lp.memℓp g).summable (by norm_num))=g
  simp [actualDegreeBoundedCutoff]

theorem actualOrdinaryTranslationSkewDiag (e:Site≃Site) (g:GlobalCloudL2):
    (actualOrdinaryTranslationSkewPair e g g).re=0:=by
  unfold actualOrdinaryTranslationSkewPair
  rw [inner_sub_right,actualCloudPermutationLpAdjoint e]
  have he:=inner_conj_symm (𝕜:=ℂ) (actualCloudPermutationLp e.symm g) g
  have hR:=congrArg Complex.re he
  simp only [Complex.star_def,Complex.conj_re] at hR
  simp only [Complex.sub_re]
  linarith

theorem actualPalmMeanConveyorCutoffPackExact (n:ℕ) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1) (g:GlobalCloudL2):
    (actualOrdinaryTranslationSkewPair (actualPalmSiteEquiv .verticalForward)
      (actualDegreeCutoffPack n p hp hb (actualDegreeCutoffPack n p hp hb g)) g).re=
      -(actualRPFormL2
        (actualDegreeCutoffPack n p hp hb (actualDegreeCutoffPack n p hp hb (actualCloudPermutationLp tyEquiv.symm g)))
        (actualCloudPermutationLp tyEquiv.symm g)).re:=by
  by_cases hn:0<n
  · simp only [actualDegreeCutoffPackPos n hn]
    exact actualPalmMeanConveyorSquaredCutoffExact n hn p hp hb g
  · have hn0:n=0:=by omega
    subst n
    simp only [actualDegreeCutoffPackZero,actualOrdinaryTranslationSkewDiag,actualRPForm_diagonal_re_zero,neg_zero]

theorem actualPhysicalMeanConveyorGlobalStrong (χ1 χ2:ℝ→ℝ) (h1:ContinuousAt χ1 0) (h2:ContinuousAt χ2 0)
    (hm1:Measurable χ1) (hm2:Measurable χ2) (hχ1:χ1 0=1) (hχ2:χ2 0=1)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (γ c C:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C)
    (r:ℕ→ℝ) (hr0:∀n,0≤r n) (hrtail:∃N:ℕ,∀n≥N,r n≤C*actualVacancyCutoffDelta γ c n)
    (hr:∀n,C*actualVacancyCutoffDelta γ c n≤r n)
    (g:ℕ→GlobalCloudL2) (hG:∀n B,B.card≠n→g n B=0)
    (hE:(∑'n,complexExchangeEnergy n (g n))≠⊤):
    let p:=fun (i n:ℕ)=>actualCutoffTorusSymbol χ1 χ2 γ c C (i:ℝ) n
    let hp:=fun (i n:ℕ)=>actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C (i:ℝ) n
    let hb:=fun (i n:ℕ)=>actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C (i:ℝ) n
    let F:=fun i n=>actualDegreeCutoffPack n (p i n) (hp i n) (hb i n)
    Tendsto (fun i=>∑'n,|(actualOrdinaryTranslationSkewPair (actualPalmSiteEquiv .verticalForward) (F i n (F i n (g n))) (g n)).re|) atTop (𝓝 0):=by
  intro p hp hb F
  let G:=fun n=>actualCloudPermutationLp tyEquiv.symm (g n)
  have hGc:∀n B,B.card≠n→G n B=0:=fun n=>actualCloudPermutationHomogeneous _ n (g n) (hG n)
  have hGe:∀n,complexExchangeEnergy n (G n)=complexExchangeEnergy n (g n):=by
    intro n
    change complexExchangeEnergy n (actualCloudPermutation tyEquiv.symm (g n))=_
    have h:actualCloudPermutation tyEquiv.symm (g n)=actualDiagonalCloudTranslate (-(Pi.single (1:Fin 2) (1:ℤ))) (g n):=funext (fun B=>(actualVerticalOrdinaryShiftExact (g n) B).2)
    rw [h,actualCloudTranslateEnergy]
  have hEG:(∑'n,complexExchangeEnergy n (G n))≠⊤:=by simpa only [hGe] using hE
  have hGl:∀n,Summable fun B=>‖G n B‖^2:=fun n=>by simpa using (lp.memℓp (G n)).summable (by norm_num)
  have H:=actualRPSquaredCutoffGlobalStrong χ1 χ2 h1 h2 hm1 hm2 hχ1 hχ2 hb1 hb2 γ c C hγ hγ1 hc hC r hr0 hrtail hr (fun n=>G n) hGl hGc hEG
  have he (i n:ℕ):|(actualOrdinaryTranslationSkewPair (actualPalmSiteEquiv .verticalForward) (F i n (F i n (g n))) (g n)).re|=
      |(actualRPFormL2 (F i n (F i n (G n))) (G n)).re|:=by
    rw [actualPalmMeanConveyorCutoffPackExact,abs_neg]
  simp_rw [he]
  exact H

#print axioms actualPhysicalMeanConveyorGlobalStrong
end
end ASEPTwoPin
