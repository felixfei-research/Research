import NashSpinFlipGibbs
import NashScales
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal Topology BigOperators ProbabilityTheory
noncomputable section
namespace NishimoriCoexistence
open NishimoriOrder

lemma signedAdmissible_measurable : MeasurableSet {p : Joint | signedAdmissible p.1 p.2} := by
  have H (i : ℤ) (n : ℕ) : Measurable (fun p=>spinExteriorCutoff i p n) := by
    unfold spinExteriorCutoff
    apply Finset.measurable_sum _; intro j _
    apply Measurable.add <;>
      exact ((measurable_of_finite sign).comp ((measurable_pi_apply _).comp measurable_snd)).mul
        ((measurable_pi_apply _).comp measurable_fst)
  rw [show ({p : Joint | signedAdmissible p.1 p.2}) = (⋂ i : ℤ,{p : Joint | ∃ c : ℝ,Tendsto (fun n=>spinExteriorCutoff i p n) atTop (𝓝 c)}) by
    ext p
    simp [signedAdmissible]]
  exact MeasurableSet.iInter fun i=>MeasureTheory.measurableSet_exists_tendsto (H i)

lemma spinFlip_twice_measure (ρ : Measure InfiniteSpin) :
    (ρ.map spinFlip).map spinFlip=ρ := by
  rw [Measure.map_map spinFlip_measurable spinFlip_measurable,spinFlip_involution.comp_self,Measure.map_id]

lemma phases_distinct (ρp ρm : Measure InfiniteSpin) [IsProbabilityMeasure ρp]
    (hp : ∀ᵐ x ∂ρp,x∈positiveSpinPhase) (hm : ∀ᵐ x ∂ρm,x∈negativeSpinPhase) :
    ρp≠ρm := by
  intro E
  have H : ∀ᵐ x ∂ρp,x∈positiveSpinPhase ∧ x∈negativeSpinPhase := hp.and (E.symm ▸ hm)
  obtain ⟨x,hx,hy⟩ := H.exists
  exact (not_lt_of_ge hy.2.le) hx.2

/-- The pure signs here mean almost-sure sign of the actual spatial mean limit.
Every exterior field is defined in symmetric distance-cutoff order. -/
def HasNishimoriCoexistence (β : ℝ) (J : Disorder) : Prop :=
  ∃ (ρplus ρminus : Measure InfiniteSpin),
    IsProbabilityMeasure ρplus ∧ IsProbabilityMeasure ρminus ∧
    GibbsSigned β J ρplus ∧ GibbsSigned β J ρminus ∧
    (∀ᵐ x ∂ρplus,signedAdmissible J x) ∧ (∀ᵐ x ∂ρminus,signedAdmissible J x) ∧
    (∀ᵐ x ∂ρplus,x∈positiveSpinPhase) ∧ (∀ᵐ x ∂ρminus,x∈negativeSpinPhase) ∧
    ρminus=ρplus.map spinFlip ∧ ρplus≠ρminus

private lemma coexistence_from_positive {β : ℝ} {J : Disorder} {ρ : Measure InfiniteSpin}
    [IsProbabilityMeasure ρ] (hG : GibbsSigned β J ρ)
    (hA : ∀ᵐ x ∂ρ,signedAdmissible J x) (hm : 0<ρ positiveSpinPhase) :
    HasNishimoriCoexistence β J := by
  let p := conditionedPhase ρ positiveSpinPhase
  let m := p.map spinFlip
  letI : IsProbabilityMeasure p := conditionedPhase_probability ρ _ hm
  have hmp : IsProbabilityMeasure m := Measure.isProbabilityMeasure_map spinFlip_measurable.aemeasurable
  have hpG : GibbsSigned β J p := conditionedPhase_gibbs hG positiveSpinPhase_measurable
    (fun A _ _ h=>positive_phase_finite_changes A h)
  have hpA : ∀ᵐ x ∂p,signedAdmissible J x := conditionedPhase_inherits hA
  have hmA : ∀ᵐ x ∂m,signedAdmissible J x :=
    (ae_map_iff spinFlip_measurable.aemeasurable
      ((measurable_const.prodMk measurable_id) signedAdmissible_measurable)).mpr (hpA.mono fun _=>signedAdmissible_flip)
  have hpP : ∀ᵐ x ∂p,x∈positiveSpinPhase := conditionedPhase_support ρ _ positiveSpinPhase_measurable
  have hmN : ∀ᵐ x ∂m,x∈negativeSpinPhase :=
    (ae_map_iff spinFlip_measurable.aemeasurable negativeSpinPhase_measurable).mpr
      (hpP.mono fun x hx=>by change x∈spinFlip ⁻¹' negativeSpinPhase; rwa [spinFlip_negative])
  exact ⟨p,m,inferInstance,hmp,hpG,GibbsSigned_flip hpG hpA,hpA,hmA,hpP,hmN,rfl,phases_distinct p m hpP hmN⟩

private lemma coexistence_from_negative {β : ℝ} {J : Disorder} {ρ : Measure InfiniteSpin}
    [IsProbabilityMeasure ρ] (hG : GibbsSigned β J ρ)
    (hA : ∀ᵐ x ∂ρ,signedAdmissible J x) (hm : 0<ρ negativeSpinPhase) :
    HasNishimoriCoexistence β J := by
  let m := conditionedPhase ρ negativeSpinPhase
  let p := m.map spinFlip
  letI : IsProbabilityMeasure m := conditionedPhase_probability ρ _ hm
  letI : IsProbabilityMeasure p := Measure.isProbabilityMeasure_map spinFlip_measurable.aemeasurable
  have hmG : GibbsSigned β J m := conditionedPhase_gibbs hG negativeSpinPhase_measurable
    (fun A _ _ h=>negative_phase_finite_changes A h)
  have hmA : ∀ᵐ x ∂m,signedAdmissible J x := conditionedPhase_inherits hA
  have hpA : ∀ᵐ x ∂p,signedAdmissible J x :=
    (ae_map_iff spinFlip_measurable.aemeasurable
      ((measurable_const.prodMk measurable_id) signedAdmissible_measurable)).mpr (hmA.mono fun _=>signedAdmissible_flip)
  have hmN : ∀ᵐ x ∂m,x∈negativeSpinPhase := conditionedPhase_support ρ _ negativeSpinPhase_measurable
  have hpP : ∀ᵐ x ∂p,x∈positiveSpinPhase :=
    (ae_map_iff spinFlip_measurable.aemeasurable positiveSpinPhase_measurable).mpr
      (hmN.mono fun x hx=>by change x∈spinFlip ⁻¹' positiveSpinPhase; rwa [spinFlip_positive])
  exact ⟨p,m,inferInstance,inferInstance,GibbsSigned_flip hmG hmA,hmG,hpA,hmA,hpP,hmN,
    (spinFlip_twice_measure m).symm,phases_distinct p m hpP hmN⟩

/-- Theorem 2: two distinct, spin-flipped quenched Gibbs states with strictly
opposite almost-sure spatial magnetization limits, for actual Gaussian disorder. -/
theorem nishimori_quenched_coexistence (α : ℝ) (h₁ : 1<α) (h₂ : α<2) :
    ∃ β₀ : ℝ, 0<β₀ ∧ ∀ β≥β₀, ∀ᵐ J ∂disorderLaw α β, HasNishimoriCoexistence β J := by
  have ha : 0≤α := by linarith
  obtain ⟨β₀,hβ₀,hTemp⟩ := finite_all_scales_temperature (c:=1) ha h₂ one_pos
  refine ⟨β₀,hβ₀,?_⟩
  intro β hβ
  have hb := hβ₀.le.trans hβ
  have ht (k : ℕ) : neededTailLog k ≤ β^2*edgeScale α k := by simpa using hTemp β hβ k
  obtain ⟨P,hP,hS,hD,F,hF,h⟩ := exists_actual_translated_limit α β
  letI := hP
  let Q := P.map realJoint
  letI : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map realJoint_measurable.aemeasurable
  have hmove : Measurable (jointMove 1 : Joint→Joint) := (jointMove_continuous 1).measurable
  have hQm : MeasurePreserving (jointMove 1) Q Q := by
    refine ⟨hmove,?_⟩
    change (P.map realJoint).map (jointMove 1) = P.map realJoint
    rw [Measure.map_map hmove realJoint_measurable]
    have E : (jointMove 1 : Joint→Joint) ∘ realJoint = realJoint ∘ compactMove 1 := rfl
    rw [E,← Measure.map_map realJoint_measurable (compactMove_cont _).measurable,hS.map_eq]
  have hQD : Q.map Prod.fst=disorderLaw α β := by
    change (P.map realJoint).map Prod.fst=_
    rw [Measure.map_map measurable_fst realJoint_measurable]
    have E : Prod.fst ∘ realJoint = realDisorder ∘ Prod.fst := rfl
    rw [E,← Measure.map_map realDisorder_measurable measurable_fst,hD,
      Measure.map_map realDisorder_measurable compactDisorder_continuous.measurable,realDisorder_unembed,Measure.map_id]
  have hQG : Q.map realGauge=disorderLaw α β := by
    change (P.map realJoint).map realGauge=_
    rw [Measure.map_map realGauge_measurable realJoint_measurable,realGauge_realJoint,
      ← Measure.map_map realDisorder_measurable compactGauge_continuous.measurable,
      actual_compact_limit_gauge_law α β hF h,
      Measure.map_map realDisorder_measurable compactDisorder_continuous.measurable,realDisorder_unembed,Measure.map_id]
  have hPair (i j : ℤ) : (1/4:ℝ)≤∫ p,sign (p.2 i)*sign (p.2 j) ∂Q := by
    have HH : Measurable (fun p : Joint=>sign (p.2 i)*sign (p.2 j)) :=
      ((measurable_of_finite sign).comp ((measurable_pi_apply _).comp measurable_snd)).mul
        ((measurable_of_finite sign).comp ((measurable_pi_apply _).comp measurable_snd))
    change _ ≤ ∫ p,sign (p.2 i)*sign (p.2 j) ∂P.map realJoint
    rw [integral_map realJoint_measurable.aemeasurable HH.aestronglyMeasurable]
    exact limit_all_pairs_positive α β ha hb ht hF h i j
  have hX : ∀ᵐ p : Joint ∂Q, signedAdmissible p.1 p.2 := spinExterior_ae α β h₁ hQG
  have hκ : disorderLaw α β ⊗ₘ quenchedLaw Q=Q := by rw [← hQD]; exact quenchedLaw_compProd Q
  have hA : ∀ᵐ J ∂disorderLaw α β, ∀ᵐ x ∂quenchedLaw Q J,signedAdmissible J x := by
    rw [← hκ] at hX
    exact Measure.ae_ae_of_ae_compProd hX
  have hG : ∀ᵐ J ∂disorderLaw α β,GibbsSigned β J (quenchedLaw Q J) :=
    actual_quenched_exterior_measure α β h₁ hb hF hD h hQG hQD
  rcases actual_stationary_nonzero_phase_mass Q hQm hPair with H|H
  · have hm := quenched_phase_positive_ae α β Q hQD hQm _ positiveSpinPhase_measurable positive_phase_shift H
    filter_upwards [hG,hA,hm] with J hG hA hm
    exact coexistence_from_positive hG hA hm
  · have hm := quenched_phase_positive_ae α β Q hQD hQm _ negativeSpinPhase_measurable negative_phase_shift H
    filter_upwards [hG,hA,hm] with J hG hA hm
    exact coexistence_from_negative hG hA hm

#print axioms nishimori_quenched_coexistence
end NishimoriCoexistence
