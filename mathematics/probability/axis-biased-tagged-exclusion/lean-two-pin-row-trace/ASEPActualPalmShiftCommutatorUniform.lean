import ASEPActualPalmVacancyCommutatorUniform
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2500000
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def actualPalmTaggedDegreeCommutator (n:ℕ) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (j:TaggedShiftKind) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):Finset Site→ℂ:=
  fun B=>actualPalmTaggedDifference j (actualDegreeBoundedCutoff n p hp hb g hg) B-
    actualDegreeBoundedCutoff n p hp hb (actualPalmTaggedDifference j g) (actualPalmTaggedDifference_l2 j g hg) B

theorem actualPalmTaggedDegreeCommutatorTranslate (n:ℕ) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (j:TaggedShiftKind) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    actualPalmTaggedDegreeCommutator n p hp hb j g hg=
      actualDiagonalCloudTranslate (actualPalmConjugation j)
        (actualTaggedDegreeCommutator n p hp hb (actualPalmConjugateKind j)
          (actualDiagonalCloudTranslate (-(actualPalmConjugation j)) g) (actualDiagonalCloudTranslate_l2 _ _ hg)):=by
  let k:=actualPalmConjugation j
  let G:=actualDiagonalCloudTranslate (-k) g
  let hG:=actualDiagonalCloudTranslate_l2 (-k) g hg
  let F:=fun f hf=>actualDegreeBoundedCutoff n p hp hb f hf
  have h1:actualPalmTaggedDifference j (F g hg)=
      actualDiagonalCloudTranslate k (actualTaggedDifference (actualPalmConjugateKind j) (F G hG)):=by
    rw [actualPalmTaggedTranslate]
    exact congrArg (fun f=>actualDiagonalCloudTranslate k (actualTaggedDifference (actualPalmConjugateKind j) f))
      (actualDegreeBoundedCutoffTranslate n p hp hb (-k) g hg).symm
  have h2:F (actualPalmTaggedDifference j g) (actualPalmTaggedDifference_l2 j g hg)=
      actualDiagonalCloudTranslate k (F (actualTaggedDifference (actualPalmConjugateKind j) G) (actualTaggedDifference_l2 _ _ hG)):=by
    have he:F (actualPalmTaggedDifference j g) (actualPalmTaggedDifference_l2 j g hg)=
        F (actualDiagonalCloudTranslate k (actualTaggedDifference (actualPalmConjugateKind j) G))
          (actualDiagonalCloudTranslate_l2 k _ (actualTaggedDifference_l2 _ _ hG)):=by congr 1;exact actualPalmTaggedTranslate j g
    rw [he]
    exact actualDegreeBoundedCutoffTranslate n p hp hb k _ _
  unfold actualPalmTaggedDegreeCommutator actualTaggedDegreeCommutator
  change (fun B=>actualPalmTaggedDifference j (F g hg) B-F (actualPalmTaggedDifference j g) (actualPalmTaggedDifference_l2 j g hg) B)=_
  rw [h1,h2]
  funext B
  rfl

theorem actualTaggedShiftCommutatorUniformBound (χ1 χ2:ℝ→ℝ) (hm1:Measurable χ1) (hm2:Measurable χ2)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (γ c C:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C)
    (r:ℕ→ℝ) (hr0:∀n,0≤r n) (hrtail:∃N:ℕ,∀n≥N,r n≤C*actualVacancyCutoffDelta γ c n)
    (hr:∀n,C*actualVacancyCutoffDelta γ c n≤r n):
    ∃K:ℝ≥0∞,K≠⊤∧∀(R:ℝ) (j:TaggedShiftKind) (n:ℕ) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2)
      (hcard:∀ B,B.card≠n→g B=0),
      let p:=actualCutoffTorusSymbol χ1 χ2 γ c C R n
      let hp:=actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C R n
      let hb:=actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C R n
      homogeneousSqMass n (actualTaggedDegreeCommutator n p hp hb j g hg)≤K*complexExchangeEnergy n g:=by
  obtain ⟨K,hK,hKb⟩:=actualConveyorCommutatorUniform χ1 χ2 hm1 hm2 hb1 hb2 γ c C hγ hγ1 hc hC r hr0 hrtail hr
  refine ⟨K,hK,?_⟩
  intro R j n g hg hcard p hp hb
  cases j
  · rw [actualTaggedHorizontalForwardCommutator];simp [homogeneousSqMass]
  · rw [actualTaggedHorizontalReverseCommutator];simp [homogeneousSqMass]
  · rw [actualTaggedForwardCommutatorFormula,actualDiagonalCloudTranslateMass]
    exact hKb R false n g hg hcard
  · let k:Fin 2→ℤ:=Pi.single (1:Fin 2) 1
    let G:=actualDiagonalCloudTranslate k g
    let hG:=actualDiagonalCloudTranslate_l2 k g hg
    have hGc:∀B,B.card≠n→G B=0:=by intro B hB;unfold G actualDiagonalCloudTranslate;exact hcard _ (by rwa [jointShiftCloud_card])
    rw [actualTaggedReverseCommutatorFormula]
    exact (hKb R true n G hG hGc).trans_eq (by unfold G;rw [actualCloudTranslateEnergy])

theorem actualPalmTaggedShiftCommutatorUniformBound (χ1 χ2:ℝ→ℝ) (hm1:Measurable χ1) (hm2:Measurable χ2)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (γ c C:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C)
    (r:ℕ→ℝ) (hr0:∀n,0≤r n) (hrtail:∃N:ℕ,∀n≥N,r n≤C*actualVacancyCutoffDelta γ c n)
    (hr:∀n,C*actualVacancyCutoffDelta γ c n≤r n):
    ∃K:ℝ≥0∞,K≠⊤∧∀(R:ℝ) (j:TaggedShiftKind) (n:ℕ) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2)
      (hcard:∀ B,B.card≠n→g B=0),
      let p:=actualCutoffTorusSymbol χ1 χ2 γ c C R n
      let hp:=actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C R n
      let hb:=actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C R n
      homogeneousSqMass n (actualPalmTaggedDegreeCommutator n p hp hb j g hg)≤K*complexExchangeEnergy n g:=by
  obtain ⟨K,hK,hKb⟩:=actualTaggedShiftCommutatorUniformBound χ1 χ2 hm1 hm2 hb1 hb2 γ c C hγ hγ1 hc hC r hr0 hrtail hr
  refine ⟨K,hK,?_⟩
  intro R j n g hg hcard p hp hb
  let k:=actualPalmConjugation j
  let G:=actualDiagonalCloudTranslate (-k) g
  have hGc:∀B,B.card≠n→G B=0:=by intro B hB;unfold G actualDiagonalCloudTranslate;exact hcard _ (by rwa [jointShiftCloud_card])
  rw [actualPalmTaggedDegreeCommutatorTranslate,actualDiagonalCloudTranslateMass]
  exact (hKb R (actualPalmConjugateKind j) n G (actualDiagonalCloudTranslate_l2 _ _ hg) hGc).trans_eq (by unfold G;rw [actualCloudTranslateEnergy])

theorem actualPalmTaggedShiftCommutatorGlobalStrong (χ1 χ2:ℝ→ℝ) (hm1:Measurable χ1) (hm2:Measurable χ2)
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
    Tendsto (fun i=>∑'n,homogeneousSqMass n (actualPalmTaggedDegreeCommutator n (p i n) (hp i n) (hb i n) j (g n) (hg n))) atTop (𝓝 0):=by
  intro p hp hb
  let G:=fun n=>actualDiagonalCloudTranslate (-(actualPalmConjugation j)) (g n)
  let hG:=fun n=>actualDiagonalCloudTranslate_l2 (-(actualPalmConjugation j)) (g n) (hg n)
  have hGc:∀n B,B.card≠n→G n B=0:=by intro n B hB;unfold G actualDiagonalCloudTranslate;exact hcard n _ (by rwa [jointShiftCloud_card])
  have hGE:(∑'n,complexExchangeEnergy n (G n))≠⊤:=by unfold G;simp_rw [actualCloudTranslateEnergy];exact hE
  simp_rw [actualPalmTaggedDegreeCommutatorTranslate,actualDiagonalCloudTranslateMass]
  exact actualTaggedShiftCommutatorGlobalStrong χ1 χ2 hm1 hm2 h1 h2 hχ1 hχ2 hb1 hb2 γ c C hγ hγ1 hc hC r hr0 hrtail hr (actualPalmConjugateKind j) G hG hGc hGE

#print axioms actualPalmTaggedDegreeCommutatorTranslate
#print axioms actualTaggedShiftCommutatorUniformBound
#print axioms actualPalmTaggedShiftCommutatorUniformBound
#print axioms actualPalmTaggedShiftCommutatorGlobalStrong
end
end ASEPTwoPin
