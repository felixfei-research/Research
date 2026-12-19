/- Generalization of published finite-feedback module MZFeedbackEnergyH2Draft.lean; see source receipts. -/
import MZUnrestrictedFatou

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace MZFeedbackUnrestricted
open MZResidue
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem feedback_sq_local {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (r f : ℝ → A) (hr : LocallyIntegrable r volume) (hf : LocallyIntegrable f volume)
    (hr₂ : LocallyIntegrable (fun x => ‖r x‖^2) volume)
    (hf₂ : LocallyIntegrable (fun x => ‖f x‖^2) volume) (k : ℝ) :
    LocallyIntegrable (fun x => ‖r x-k • f x‖^2) volume := by
  apply ((hr₂.smul (2:ℝ)).add (hf₂.smul (2*k^2))).mono
  · exact ((hr.aestronglyMeasurable.sub (hf.aestronglyMeasurable.const_smul k)).norm.pow 2)
  · filter_upwards [] with x
    change |‖r x-k • f x‖^2|≤|2*‖r x‖^2+(2*k^2)*‖f x‖^2|
    rw [abs_of_nonneg (sq_nonneg _),abs_of_nonneg (by positivity)]
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (r x) (k • f x)) 2
    rw [norm_smul, Real.norm_eq_abs] at h
    apply h.trans
    have he : (|k| * ‖f x‖)^2 = k^2*‖f x‖^2 := by rw [mul_pow,sq_abs]
    nlinarith only [sq_nonneg (‖r x‖ - |k| * ‖f x‖), he]

theorem feedback_complete_square (ρ : ℝ) (hρ : 0<ρ)
    (r f : E) :
    2*ρ*‖r-(2*ρ)⁻¹ • f‖^2 = 2*ρ*‖r‖^2-2*(inner ℂ r f).re+(2*ρ)⁻¹*‖f‖^2 := by
  letI : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  rw [norm_sub_sq_real,real_inner_smul_right,real_inner_eq_re_inner ℂ,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (by positivity)),mul_pow]
  change 2 * ρ * (‖r‖^2 - 2 * ((2*ρ)⁻¹ * (inner ℂ r f).re) + (2*ρ)⁻¹^2 * ‖f‖^2) = _
  field_simp [hρ.ne']
  <;> ring

theorem feedback_complete_square_integrated (ρ : ℝ) (hρ : 0<ρ)
    (r f : ℝ → E) (hr : LocallyIntegrable r volume) (hf : LocallyIntegrable f volume)
    (hr₂ : LocallyIntegrable (fun s => ‖r s‖^2) volume)
    (hf₂ : LocallyIntegrable (fun s => ‖f s‖^2) volume) (t : ℝ) :
    (∫ s in (0:ℝ)..t, 2*ρ*‖r s-(2*ρ)⁻¹ • f s‖^2) =
      2*ρ*(∫ s in (0:ℝ)..t, ‖r s‖^2) -
        2*(∫ s in (0:ℝ)..t, (inner ℂ (r s) (f s)).re) +
        (2*ρ)⁻¹*(∫ s in (0:ℝ)..t, ‖f s‖^2) := by
  have hs := feedback_sq_local r f hr hf hr₂ hf₂ (2*ρ)⁻¹
  have hInner : LocallyIntegrable (fun x => (inner ℂ (r x) (f x)).re) volume := by
    have h : (fun x => (inner ℂ (r x) (f x)).re) =
      fun x => (1/2:ℝ)*((2*ρ)*‖r x‖^2- (2*ρ)*‖r x-(2*ρ)⁻¹ • f x‖^2+(2*ρ)⁻¹*‖f x‖^2) := by
      funext x
      rw [feedback_complete_square ρ hρ]
      ring
    rw [h]
    exact (((hr₂.smul (2*ρ)).sub (hs.smul (2*ρ))).add (hf₂.smul (2*ρ)⁻¹)).smul (1/2:ℝ)
  simp_rw [feedback_complete_square ρ hρ]
  have hi₁ : IntervalIntegrable (fun x => 2*ρ*‖r x‖^2) volume 0 t := locInt_interval _ (hr₂.smul (2*ρ)) 0 t
  have hi₂ : IntervalIntegrable (fun x => 2*(inner ℂ (r x) (f x)).re) volume 0 t := locInt_interval _ (hInner.smul (2:ℝ)) 0 t
  have hi₃ : IntervalIntegrable (fun x => (2*ρ)⁻¹*‖f x‖^2) volume 0 t := locInt_interval _ (hf₂.smul (2*ρ)⁻¹) 0 t
  rw [intervalIntegral.integral_add (hi₁.sub hi₂) hi₃,
    intervalIntegral.integral_sub hi₁ hi₂]
  simp_rw [intervalIntegral.integral_const_mul]

set_option maxHeartbeats 1000000 in
theorem original_feedback_history_energy_H2
    (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖) (h0 : ∀ v,U 0 v=v)
    (ρ t : ℝ) (hρ : 0<ρ) (ht : 0≤t)
    (g : H) (q : ℝ → H) (r f : ℝ → E)
    (hqc : Continuous q) (hq0 : q 0=g)
    (horth : ∀ t, J.toContinuousLinearMap.adjoint (q t)=0)
    (hri : LocallyIntegrable r volume) (hfi : LocallyIntegrable f volume)
    (hr₂ : LocallyIntegrable (fun s => ‖r s‖^2) volume)
    (hf₂ : LocallyIntegrable (fun s => ‖f s‖^2) volume)
    (hgraph : ∀ t≥0,
      InGeneratorGraph U (MZRaw.prim (fun s => q s + J (r s)) t)
        (q t - g + J ((ρ:ℂ) • MZRaw.prim r t - MZRaw.prim f t))) :
    ‖q t‖^2 + 2*ρ*(∫ s in (0:ℝ)..t, ‖r s‖^2) ≤
      ‖g‖^2 + 2*(∫ s in (0:ℝ)..t, (inner ℂ (r s) (f s)).re) := by
  let h : ℕ → ℝ := fun n => 1/((n:ℝ)+1)
  have hh (n : ℕ) : 0<h n := by dsimp [h]; positivity
  have h₀ : Tendsto h atTop (𝓝 (0:ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hh₀ : Tendsto h atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨h₀,Filter.Eventually.of_forall hh⟩
  let k := (2*ρ)⁻¹
  let X : ℕ → ℝ → ℝ := fun n s => 2*ρ*‖feedbackAverage (h n) r s-k • feedbackAverage (h n) f s‖^2
  let Y : ℝ → ℝ := fun s => 2*ρ*‖r s-k • f s‖^2
  let b : ℕ → ℝ := fun n =>
    ‖feedbackAverage (h n) q 0‖^2+(2*ρ)⁻¹*(∫ s in (0:ℝ)..t+h n, ‖f s‖^2)-
      ‖feedbackAverage (h n) q t‖^2
  let B : ℝ := ‖g‖^2+(2*ρ)⁻¹*(∫ s in (0:ℝ)..t, ‖f s‖^2)-‖q t‖^2
  have hX (n : ℕ) : Continuous (X n) := continuous_const.mul
    (((feedbackAverage_continuous (h n) r hri).sub
      ((feedbackAverage_continuous (h n) f hfi).const_smul k)).norm.pow 2)
  have hY : LocallyIntegrable Y volume := (feedback_sq_local r f hri hfi hr₂ hf₂ k).smul (2*ρ)
  have hT : ∀ᵐ s : ℝ ∂(volume.restrict (Ioc 0 t)), Tendsto (fun n => X n s) atTop (𝓝 (Y s)) := by
    apply Filter.Eventually.filter_mono (ae_mono Measure.restrict_le_self)
    filter_upwards [feedbackAverage_converges_ae r hri,feedbackAverage_converges_ae f hfi] with s hs hf
    exact tendsto_const_nhds.mul (((hs.comp hh₀).sub ((hf.comp hh₀).const_smul k)).norm.pow 2)
  have hF : Continuous (fun v => ∫ s in (0:ℝ)..v, ‖f s‖^2) :=
    intervalIntegral.continuous_primitive (locInt_interval _ hf₂) 0
  have hB : Tendsto b atTop (𝓝 B) := by
    have hu := (feedbackAverage_converges_continuous q hqc 0).comp hh₀
    have hv := (feedbackAverage_converges_continuous q hqc t).comp hh₀
    have hf := hF.continuousAt.tendsto.comp (show Tendsto (fun n => t+h n) atTop (𝓝 t) by
      simpa using tendsto_const_nhds (x:=t) |>.add h₀)
    simpa [b,B,hq0] using ((hu.norm.pow 2).add (hf.const_mul ((2*ρ)⁻¹))).sub (hv.norm.pow 2)
  have hle (n : ℕ) : (∫ s in (0:ℝ)..t, X n s) ≤ b n := by
    let v := feedbackAverage (h n) r
    let w := feedbackAverage (h n) f
    have hv := feedbackAverage_continuous (h n) r hri
    have hw := feedbackAverage_continuous (h n) f hfi
    change (∫ s in (0:ℝ)..t, 2*ρ*‖v s-(2*ρ)⁻¹ • w s‖^2) ≤ b n
    rw [feedback_complete_square_integrated ρ hρ v w hv.locallyIntegrable hw.locallyIntegrable
      (hv.norm.pow 2).locallyIntegrable (hw.norm.pow 2).locallyIntegrable]
    have he := feedback_average_energy U J hc h0 ρ (h n) t ht (hh n).le g q r f hqc horth hri hfi hgraph
    have hwB := mul_le_mul_of_nonneg_left (feedbackAverage_integral_sq_le f hfi hf₂ (h n) t (hh n) ht)
      (inv_nonneg.mpr (show 0≤2*ρ by positivity))
    dsimp [b,v,w]
    linarith only [he,hwB]
  have hL := feedback_integral_le_limit_of_nonneg (volume.restrict (Ioc 0 t)) X Y b B
    (fun n => (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp ((hX n).intervalIntegrable 0 t))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp (locInt_interval _ hY 0 t))
    (fun n s => by dsimp [X]; positivity) (fun s => by dsimp [Y]; positivity) hT hB
    (fun n => by simpa only [intervalIntegral.integral_of_le ht] using hle n)
  have hYB : (∫ s in (0:ℝ)..t, Y s)≤B := by
    simpa only [intervalIntegral.integral_of_le ht] using hL
  change (∫ s in (0:ℝ)..t, 2*ρ*‖r s-(2*ρ)⁻¹ • f s‖^2)≤B at hYB
  rw [feedback_complete_square_integrated ρ hρ r f hri hfi hr₂ hf₂] at hYB
  dsimp [B] at hYB
  linarith only [hYB]

#print axioms original_feedback_history_energy_H2
end MZFeedbackUnrestricted
