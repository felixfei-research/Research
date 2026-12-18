import NashQuenchedSpecification
import NashMacroscopicMagnetization
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal Topology BigOperators ProbabilityTheory
noncomputable section
namespace NishimoriCoexistence

def spinMove (t : ℤ) (x : InfiniteSpin) : InfiniteSpin := fun i=>x (i+t)

lemma spinMove_measurable (t : ℤ) : Measurable (spinMove t) :=
  measurable_pi_lambda _ fun _=>measurable_pi_apply _

lemma disorderMove_inverse (t : ℤ) (J : Disorder) :
    disorderMove (-t) (disorderMove t J)=J := by
  funext e
  unfold disorderMove
  apply congrArg J
  apply Subtype.ext
  change ((e.val.1 + -t + t),(e.val.2 + -t+t))=_
  simp

private lemma compProd_left_transport {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    {μ : Measure U} [IsFiniteMeasure μ] (κ : Kernel U V) [IsFiniteKernel κ]
    (D E : U→U) (hD : MeasurePreserving D μ μ) (hE : Measurable E)
    (hED : Function.LeftInverse E D) :
    μ ⊗ₘ (κ.comap E hE) = (μ ⊗ₘ κ).map (Prod.map D id) := by
  apply Measure.ext_prod
  intro s t hs ht
  rw [Measure.compProd_apply_prod hs ht,
    Measure.map_apply (hD.measurable.prodMap measurable_id) (hs.prod ht)]
  change (∫⁻ x in s,κ (E x) t ∂μ) = (μ ⊗ₘ κ) ((D ⁻¹' s) ×ˢ t)
  rw [Measure.compProd_apply_prod (hD.measurable hs) ht]
  rw [← lintegral_indicator hs,← lintegral_indicator (hD.measurable hs)]
  have hM := ((Kernel.measurable_coe κ ht).comp hE).indicator hs
  have T := hD.lintegral_comp hM
  change (∫⁻ x,s.indicator ((fun a=>(κ a) t) ∘ E) x ∂μ)=_
  rw [← T]
  apply lintegral_congr
  intro x
  by_cases H : D x∈s <;> simp [H,hED x]

theorem actual_quenched_shift_covariant (α β : ℝ) (Q : Measure Joint) [IsProbabilityMeasure Q]
    (hQ : Q.map Prod.fst=disorderLaw α β)
    (hS : MeasurePreserving (jointMove (D:=ℝ) 1) Q Q) :
    ∀ᵐ J ∂disorderLaw α β,
      quenchedLaw Q (disorderMove 1 J)= (quenchedLaw Q J).map (spinMove 1) := by
  let μ := disorderLaw α β
  let D : Disorder→Disorder := disorderMove 1
  let E : Disorder→Disorder := disorderMove (-1)
  let S := spinMove 1
  let κ := quenchedLaw Q
  have hμ : μ ⊗ₘ κ=Q := by rw [show μ=Q.map Prod.fst from hQ.symm]; exact quenchedLaw_compProd Q
  have hD : MeasurePreserving D μ μ := disorderMove_preserving α β _
  have hE : Measurable E := (disorderMove_preserving α β (-1)).measurable
  have hED : Function.LeftInverse E D := disorderMove_inverse 1
  have hKS : μ ⊗ₘ ((κ.comap E hE).map S)=Q := by
    rw [Measure.compProd_map (spinMove_measurable 1),compProd_left_transport κ D E hD hE hED,hμ,
      Measure.map_map (measurable_id.prodMap (spinMove_measurable 1))
          (hD.measurable.prodMap measurable_id)]
    exact hS.map_eq
  have H := Kernel.ae_eq_of_compProd_eq (hμ.trans hKS.symm)
  have HE := hD.quasiMeasurePreserving.ae H
  filter_upwards [HE] with J h
  change κ (D J)=((κ.comap E hE).map S) (D J) at h
  rw [Kernel.map_apply _ (spinMove_measurable 1)] at h
  change κ (D J)=(κ (E (D J))).map S at h
  rwa [hED J] at h

end NishimoriCoexistence
