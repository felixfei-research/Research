import MZFeedbackRelEstimates

open Set Filter MeasureTheory
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace MZFeedbackUnrestricted
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "L2" => Lp E 2 (volume : Measure ℝ)
local notation "BC" => ℝ →ᵇ H

theorem FeedbackRel.prefix_causal {L : H →ₗ.[ℂ] H} {U : ℝ → H →L[ℂ] H}
    (hgen : MZRawDyson.GeneratedBy L U) (hU : MZRawDyson.SemigroupOnPositive U)
    (hc : ∀ t≥0,∀ x,‖U t x‖≤‖x‖) {J : E →ₗᵢ[ℂ] H} {ρ : ℝ} (hρ : 0<ρ)
    {g : H} {F G r s : L2} {q v : BC}
    (h : FeedbackRel L J ρ g F q r) (h' : FeedbackRel L J ρ g G v s)
    {T : ℝ} (hT : 0≤T) (hFG : F =ᵐ[volume.restrict (Ioc (0:ℝ) T)] G) :
    (∀ t ∈ Icc (0:ℝ) T,q t=v t) ∧ r=ᵐ[volume.restrict (Ioc (0:ℝ) T)] s := by
  have hh := h.sub h'
  rw [sub_self] at hh
  have hh' := hh.history hgen
  have hin (t : ℝ) (ht : 0≤t) (htT : t≤T) :
      (∫ τ in (0:ℝ)..t,(inner ℂ ((r-s:L2) τ) ((F-G:L2) τ)).re)=0 := by
    rw [intervalIntegral.integral_of_le ht]
    have hfg := hFG.filter_mono (ae_mono (Measure.restrict_mono
      (show Ioc (0:ℝ) t ⊆ Ioc 0 T from fun _ hs=>⟨hs.1,hs.2.trans htT⟩) le_rfl))
    calc
      _ = ∫ _ in Ioc (0:ℝ) t,(0:ℝ) := by
        apply integral_congr_ae
        filter_upwards [hfg,(Lp.coeFn_sub F G).filter_mono (ae_mono Measure.restrict_le_self)] with τ he hh
        rw [hh,Pi.sub_apply,he,sub_self,inner_zero_right,Complex.zero_re]
      _ = 0 := integral_zero _ _
  have hb (t : ℝ) (ht : 0≤t) (htT : t≤T) :
      ‖(q-v) t‖^2+2*ρ*(∫ τ in (0:ℝ)..t, ‖(r-s:L2) τ‖^2)≤0 := by
    have hE := original_feedback_history_energy_H2 U J hc hU.2.1 ρ t hρ ht
      (0:H) (q-v:BC) (r-s:L2) (F-G:L2) hh'.1 hh'.2.1 hh'.2.2.2.2.1 hh'.2.2.1 hh'.2.2.2.1
      (feedback_lp_square_locally_integrable _) (feedback_lp_square_locally_integrable _) hh'.2.2.2.2.2
    rwa [hin t ht htT,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0),mul_zero,add_zero] at hE
  have hI (t : ℝ) (ht : 0≤t) : 0≤∫ τ in (0:ℝ)..t, ‖(r-s:L2) τ‖^2 :=
    intervalIntegral.integral_nonneg ht (fun _ _ => sq_nonneg _)
  refine ⟨fun t ht=>?_,?_⟩
  · have he : ‖(q-v) t‖^2=0 := by
      apply le_antisymm _ (sq_nonneg _)
      linarith only [hb t ht.1 ht.2,mul_nonneg (show 0≤2*ρ by positivity) (hI t ht.1)]
    simpa only [pow_eq_zero_iff (by norm_num : (2:ℕ)≠0),norm_eq_zero,
      BoundedContinuousFunction.sub_apply,sub_eq_zero] using he
  · have he : (∫ τ in (0:ℝ)..T, ‖(r-s:L2) τ‖^2)=0 := by
      have hn := hb T hT le_rfl
      have hp : 0<2*ρ := by positivity
      exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith only [hn,sq_nonneg ‖(q-v) T‖]) hp) (hI T hT)
    rw [intervalIntegral.integral_of_le hT] at he
    have hi := ((feedback_lp_square_locally_integrable (r-s:L2)).integrableOn_isCompact
      (isCompact_Icc (a:=(0:ℝ)) (b:=T))).mono_set Ioc_subset_Icc_self
    have hh := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall (fun t=>sq_nonneg ‖(r-s:L2) t‖)) hi).mp he
    filter_upwards [hh,(Lp.coeFn_sub r s).filter_mono (ae_mono Measure.restrict_le_self)] with t hz hx
    have hnorm : ‖(r-s:L2) t‖=0 := (pow_eq_zero_iff (by norm_num : (2:ℕ)≠0)).mp hz
    have hzero := norm_eq_zero.mp hnorm
    rw [hx,Pi.sub_apply] at hzero
    exact sub_eq_zero.mp hzero

end MZFeedbackUnrestricted
