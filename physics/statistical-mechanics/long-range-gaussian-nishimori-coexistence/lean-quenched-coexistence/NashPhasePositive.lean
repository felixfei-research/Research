import NashDisorderErgodic
import NashPhaseSymmetry
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal Topology BigOperators ProbabilityTheory
noncomputable section
namespace NishimoriCoexistence

lemma quenched_phase_positive_ae (α β : ℝ) (Q : Measure Joint) [IsProbabilityMeasure Q]
    (hQ : Q.map Prod.fst=disorderLaw α β)
    (hS : MeasurePreserving (jointMove (D:=ℝ) 1) Q Q)
    (A : Set InfiniteSpin) (hA : MeasurableSet A) (hT : spinMove 1 ⁻¹' A=A)
    (hmass : Q (Prod.snd ⁻¹' A)≠0) :
    ∀ᵐ J ∂disorderLaw α β, 0<quenchedLaw Q J A := by
  let E := {J | quenchedLaw Q J A>0}
  let μ := disorderLaw α β
  have hE : MeasurableSet E := measurableSet_lt measurable_const (Kernel.measurable_coe _ hA)
  have HI : ∀ᵐ J ∂μ, disorderMove 1 J∈E ↔ J∈E := by
    filter_upwards [actual_quenched_shift_covariant α β Q hQ hS] with J H
    change 0<quenchedLaw Q (disorderMove 1 J) A ↔ 0<quenchedLaw Q J A
    rw [H,Measure.map_apply (spinMove_measurable 1) hA,hT]
  have HZ : μ E≠0 := by
    intro HZ
    have H : ∀ᵐ J ∂μ, quenchedLaw Q J A=0 := by
      filter_upwards [(ae_iff.mpr (show μ {J | ¬¬ 0<quenchedLaw Q J A}=0 by simpa only [not_not] using HZ))] with J HJ
      exact nonpos_iff_eq_zero.mp (le_of_not_gt HJ)
    apply hmass
    have hc : μ ⊗ₘ quenchedLaw Q=Q := by change disorderLaw α β ⊗ₘ quenchedLaw Q=Q; rw [← hQ]; exact quenchedLaw_compProd Q
    rw [← hc]
    rw [show Prod.snd ⁻¹' A= (Set.univ : Set Disorder) ×ˢ A by ext; simp]
    rw [Measure.compProd_apply_prod MeasurableSet.univ hA,setLIntegral_univ,
      lintegral_congr_ae H,lintegral_zero]
  rcases actual_disorder_shift_zero_one α β E hE HI with H|H
  · exact False.elim (HZ H)
  · have HE : μ Eᶜ=0 := by rw [measure_compl hE (measure_ne_top _ _),measure_univ,H,tsub_self]
    exact ae_iff.mpr HE

lemma actual_stationary_nonzero_phase_mass (Q : Measure Joint) [IsProbabilityMeasure Q]
    (hp : MeasurePreserving (jointMove (D:=ℝ) 1) Q Q)
    (hPair : ∀ i j : ℤ,(1/4:ℝ)≤∫ p,NishimoriOrder.sign (p.2 i)*NishimoriOrder.sign (p.2 j) ∂Q) :
    Q (Prod.snd ⁻¹' positiveSpinPhase)≠0 ∨ Q (Prod.snd ⁻¹' negativeSpinPhase)≠0 := by
  obtain ⟨ht,hM⟩ := actual_spatial_mean_positive_second_moment hp hPair
  by_contra! H
  have HA : ∀ᵐ p : Joint ∂Q, p.2∉positiveSpinPhase := ae_iff.mpr (by simpa only [not_not] using H.1)
  have HB : ∀ᵐ p : Joint ∂Q, p.2∉negativeSpinPhase := ae_iff.mpr (by simpa only [not_not] using H.2)
  have Z : ∀ᵐ p : Joint ∂Q, (magnetizationLimit p)^2=0 := by
    filter_upwards [ht,HA,HB] with p Ht Ha Hb
    obtain ⟨J,s⟩ := p
    rw [magnetizationLimit_onlySpin] at Ht ⊢
    change Tendsto (spinMean s) atTop (𝓝 (spinLimit s)) at Ht
    have Hp : ¬0<spinLimit s := fun H=>Ha ⟨Ht,H⟩
    have Hn : ¬spinLimit s<0 := fun H=>Hb ⟨Ht,H⟩
    rw [le_antisymm (le_of_not_gt Hp) (le_of_not_gt Hn)]
    norm_num
  rw [integral_congr_ae Z,integral_zero] at hM
  norm_num at hM

end NishimoriCoexistence
