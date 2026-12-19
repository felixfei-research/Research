/- Generalization of published finite-feedback module MZFeedbackAverageEnergyDraft.lean; see source receipts. -/
import MZUnrestrictedSteklov

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace MZFeedbackUnrestricted
open MZResidue

theorem locallyIntegrable_continuous_primitive {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] [CompleteSpace A] (f : ℝ → A) (hf : LocallyIntegrable f volume) :
    Continuous (MZRaw.prim f) :=
  intervalIntegral.continuous_primitive
    (fun a b => intervalIntegrable_iff.mpr ((hf.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)) 0

theorem continuous_real_integral_deriv (f : ℝ → ℝ) (h : Continuous f) (t : ℝ) :
    HasDerivAt (fun u => ∫ x in (0:ℝ)..u, f x) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem feedbackAverage_continuous {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℂ A] [CompleteSpace A] (h : ℝ) (f : ℝ → A) (hf : LocallyIntegrable f volume) :
    Continuous (feedbackAverage h f) :=
  (((locallyIntegrable_continuous_primitive f hf).comp
     (continuous_id.add continuous_const)).sub (locallyIntegrable_continuous_primitive f hf)).const_smul _

set_option maxHeartbeats 1000000 in
theorem feedback_average_energy
    (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖) (h0 : ∀ v,U 0 v=v)
    (ρ h t : ℝ) (ht : 0≤t) (hh : 0≤h)
    (g : H) (q : ℝ → H) (r f : ℝ → E)
    (hqc : Continuous q) (horth : ∀ t, J.toContinuousLinearMap.adjoint (q t)=0)
    (hri : LocallyIntegrable r volume) (hfi : LocallyIntegrable f volume)
    (hgraph : ∀ t≥0,
      InGeneratorGraph U (MZRaw.prim (fun s => q s + J (r s)) t)
        (q t - g + J ((ρ:ℂ) • MZRaw.prim r t - MZRaw.prim f t))) :
    ‖feedbackAverage h q t‖^2 +
      2*ρ*(∫ s in (0:ℝ)..t, ‖feedbackAverage h r s‖^2) ≤
      ‖feedbackAverage h q 0‖^2 +
      2*(∫ s in (0:ℝ)..t, (inner ℂ (feedbackAverage h r s) (feedbackAverage h f s)).re) := by
  let A := feedbackAverage h q
  let B := feedbackAverage h r
  let C := feedbackAverage h f
  let D := fun s => (inner ℂ (B s) (C s)).re
  let T := fun s : ℝ => ‖A s‖^2 + 2*ρ*(∫ x in (0:ℝ)..s, ‖B x‖^2) -
      2*(∫ x in (0:ℝ)..s, D x)
  have hB := feedbackAverage_continuous h r hri
  have hC := feedbackAverage_continuous h f hfi
  have hD : Continuous D := Complex.continuous_re.comp (hB.inner hC)
  have hV : LocallyIntegrable (fun s => q s + J (r s)) volume :=
    hqc.locallyIntegrable.add (locallyIntegrable_iff.mpr
       (fun K hK => J.toContinuousLinearMap.integrable_comp (hri.integrableOn_isCompact hK)))
  have hT (s : ℝ) (hs : 0≤s) :=
    feedback_steklov_dissipation U J hc h0 ρ h s hs hh g q r f hqc horth
      hqc.locallyIntegrable hri hfi hV hgraph
  have hder (s : ℝ) (hs : 0≤s) : HasDerivAt T
      (2*(inner ℂ (A s) (h⁻¹ • (q (s+h)-q s))).re + 2*ρ*‖B s‖^2 - 2*D s) s :=
    (((hT s hs).1.add ((continuous_real_integral_deriv _ (hB.norm.pow 2) s).const_mul (2*ρ))).sub
      ((continuous_real_integral_deriv D hD s).const_mul 2))
  have hiB : Continuous (fun x => ∫ y in (0:ℝ)..x, ‖B y‖^2) :=
    intervalIntegral.continuous_primitive (hB.norm.pow 2).intervalIntegrable 0
  have hiD : Continuous (fun x => ∫ y in (0:ℝ)..x, D y) :=
    intervalIntegral.continuous_primitive hD.intervalIntegrable 0
  have hTc : Continuous T :=
    (((feedbackAverage_continuous h q hqc.locallyIntegrable).norm.pow 2).add
      (continuous_const.mul hiB)).sub
      (continuous_const.mul hiD)
  have hAnti : AntitoneOn T (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) hTc.continuousOn
    · intro s hs
      have hsn := interior_subset (s:=Ici (0:ℝ)) hs
      exact (hder s hsn).differentiableAt.differentiableWithinAt
    · intro s hs
      have hsn := interior_subset (s:=Ici (0:ℝ)) hs
      rw [(hder s hsn).deriv]
      linarith only [(hT s hsn).2]
  have he := hAnti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  change T t≤T 0 at he
  simpa only [T,intervalIntegral.integral_same,mul_zero,add_zero,sub_zero,sub_le_iff_le_add] using he

#print axioms feedback_average_energy
end MZFeedbackUnrestricted
