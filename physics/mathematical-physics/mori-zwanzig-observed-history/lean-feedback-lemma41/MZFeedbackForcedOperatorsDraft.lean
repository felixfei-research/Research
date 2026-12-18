import MZFeedbackContractionSemigroupDraft

open MeasureTheory Set Filter
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I
local notation "L2" => MeasureTheory.Lp E 2 (volume : Measure ℝ)

set_option maxHeartbeats 1600000 in
theorem original_feedback_forced_continuous_linear_H3
    (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (ρ : ℝ) (hρ : 0<ρ) :
    ∃ (C : L2 →L[ℂ] (ℝ →ᵇ H)) (R : L2 →L[ℂ] L2),
      ‖C‖≤(Real.sqrt (2*ρ))⁻¹ ∧ ‖R‖≤ρ⁻¹ ∧
      ∀ f, Causal (R f) ∧ OriginalFeedbackHistory U J ρ 0 f (R f) (C f) := by
  have ex (f : L2) := original_feedback_zero_initial_forced_H3 U J hU hc hu h0 ρ hρ f
  choose q p hPc hH hq hp using ex
  let Q (f : L2) : ℝ →ᵇ H := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t=>q f (max t 0)) ((q f).continuous.comp (continuous_id.max continuous_const))
    ‖q f‖ (fun t=>(q f).norm_coe_le_norm _)
  have hQ (f : L2) (t : ℝ) (ht : 0≤t) : Q f t=q f t := by
    change q f (max t 0)=q f t
    rw [max_eq_left ht]
  have hAdd (f g : L2) : OriginalFeedbackHistory U J ρ 0 (f+g : L2)
      (((p f : ℝ → E)+(p g : ℝ → E))) ((q f : ℝ → H)+(q g : ℝ → H)) := by
    have hA := (hH f).add (hH g)
    have he := (Lp.coeFn_add f g).symm.filter_mono (ae_mono (Measure.restrict_le_self (s := Ioi (0:ℝ))))
    simpa only [zero_add] using hA.force_primitive_congr (feedback_lp_locally_integrable (f+g))
      (fun t ht=>feedback_primitive_congr_ae_positive he t ht)
  have hSmul (a : ℂ) (f : L2) : OriginalFeedbackHistory U J ρ 0 (a • f : L2)
      (a • (p f : ℝ → E)) (a • (q f : ℝ → H)) := by
    have hA := (hH f).smul a
    have he := (Lp.coeFn_smul a f).symm.filter_mono (ae_mono (Measure.restrict_le_self (s := Ioi (0:ℝ))))
    simpa only [smul_zero] using hA.force_primitive_congr (feedback_lp_locally_integrable (a • f))
      (fun t ht=>feedback_primitive_congr_ae_positive he t ht)
  have hQa (f g : L2) : Q (f+g)=Q f+Q g := by
    ext t
    exact ((hH (f+g)).unique hρ hc h0 (hAdd f g)).1 _ (le_max_right _ _)
  have hQs (a : ℂ) (f : L2) : Q (a • f)=a • Q f := by
    ext t
    exact ((hH (a • f)).unique hρ hc h0 (hSmul a f)).1 _ (le_max_right _ _)
  have hPa (f g : L2) : p (f+g)=p f+p g := by
    apply feedback_causal_L2_ext (hPc _) ?_ ?_
    · filter_upwards [Lp.coeFn_add (p f) (p g),hPc f,hPc g] with s he h₁ h₂ hs
      rw [he,Pi.add_apply,h₁ hs,h₂ hs,add_zero]
    · exact (((hH (f+g)).unique hρ hc h0 (hAdd f g)).2).trans
        ((Lp.coeFn_add (p f) (p g)).symm.filter_mono (ae_mono (Measure.restrict_le_self (s := Ioi (0:ℝ)))))
  have hPs (a : ℂ) (f : L2) : p (a • f)=a • p f := by
    apply feedback_causal_L2_ext (hPc _) ?_ ?_
    · filter_upwards [Lp.coeFn_smul a (p f),hPc f] with s he h₁ hs
      rw [he,Pi.smul_apply,h₁ hs,smul_zero]
    · exact (((hH (a • f)).unique hρ hc h0 (hSmul a f)).2).trans
        ((Lp.coeFn_smul a (p f)).symm.filter_mono (ae_mono (Measure.restrict_le_self (s := Ioi (0:ℝ)))))
  let A : L2 →ₗ[ℂ] (ℝ →ᵇ H) := { toFun := Q, map_add' := hQa, map_smul' := hQs }
  let B : L2 →ₗ[ℂ] L2 := { toFun := p, map_add' := hPa, map_smul' := hPs }
  have hA (f : L2) : ‖A f‖≤(Real.sqrt (2*ρ))⁻¹*‖f‖ := by
    apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
    intro x
    exact ((q f).norm_coe_le_norm _).trans (by simpa [div_eq_mul_inv,mul_comm] using hq f)
  have hB (f : L2) : ‖B f‖≤ρ⁻¹*‖f‖ := by
    simpa [B,div_eq_mul_inv,mul_comm] using hp f
  refine ⟨A.mkContinuous _ hA,B.mkContinuous _ hB,
    A.mkContinuous_norm_le (by positivity) hA,B.mkContinuous_norm_le (by positivity) hB,?_⟩
  intro f
  refine ⟨hPc f,⟨(Q f).continuous,(hQ f 0 le_rfl).trans (hH f).2.1,
    (hH f).2.2.1,(hH f).2.2.2.1,(fun t=>(hH f).2.2.2.2.1 (max t 0)),?_⟩⟩
  intro t ht
  change InGeneratorGraph U (primitive (fun s => Q f s+J (p f s)) t)
    (Q f t-0+J ((ρ:ℂ) • primitive (p f : ℝ → E) t-primitive (f : ℝ → E) t))
  have he : primitive (fun s=>Q f s+J (p f s)) t=primitive (fun s=>q f s+J (p f s)) t := by
    unfold primitive
    apply intervalIntegral.integral_congr
    intro s hs
    change Q f s+J (p f s)=q f s+J (p f s)
    rw [hQ f s ((show s∈Icc (0:ℝ) t by simpa [uIcc_of_le ht] using hs).1)]
  rw [he,hQ f t ht]
  exact (hH f).2.2.2.2.2 t ht

#print axioms original_feedback_forced_continuous_linear_H3
end MZResidue
