import GinibreBulkLocalControl

open MeasureTheory Filter Set
open scoped SchwartzMap ENNReal InnerProductSpace ComplexConjugate Topology Real

set_option maxHeartbeats 1500000

namespace GinibreWall

noncomputable section

lemma bulk_norm_le_of_all_pairing {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x : H) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ f : H, ‖⟪x,f⟫_ℂ‖ ≤ c*‖f‖) : ‖x‖ ≤ c := by
  by_cases hx : x = 0
  · simpa [hx]
  have h0 := h x
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg x)] at h0
  rw [pow_two] at h0
  exact le_of_mul_le_mul_right h0 (norm_pos_iff.mpr hx)

def bulkRawEvaluationVector (n : ℕ) (y₀ v : ℝ) : BulkL2 :=
  ∑ j ∈ Finset.range (n+1), (star (bulkPhysicalSchwartz (bulkN n) (bulkN_pos n) y₀ j v)) •
    bulkPhysicalBasis (bulkN n) (bulkN_pos n) y₀ j

lemma bulkRawEvaluationVector_apply (n : ℕ) (y₀ v : ℝ) (f : BulkL2) :
    ⟪bulkRawEvaluationVector n y₀ v,f⟫_ℂ = bulkFiniteSchwartz n y₀ f v := by
  let ev : 𝓢(ℝ, ℂ) →ₗ[ℂ] ℂ := {
    toFun := fun g => g v
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  unfold bulkRawEvaluationVector bulkFiniteSchwartz
  change _ = ev (∑ j ∈ Finset.range (n+1), _)
  simp only [map_sum, map_smul, sum_inner,inner_smul_left,starRingEnd_apply,star_star,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]
  congr 1
  exact (HilbertBasis.repr_apply_apply _ _ _).symm

def bulkBoxMean (v δ : ℝ) (hδ : 0 < δ) : BulkL2 :=
  indicatorConstLp 2 (measurableSet_Ioc (a := v) (b := v+δ))
    (by simp [Real.volume_Ioc]) ((δ⁻¹ : ℝ) : ℂ)

lemma bulkBoxMean_pairing (v δ : ℝ) (hδ : 0 < δ) (g : 𝓢(ℝ, ℂ)) :
    ⟪bulkBoxMean v δ hδ,bulkSchwartzLp g⟫_ℂ = (δ⁻¹ : ℝ) • ∫ x in Ioc v (v+δ), g x := by
  rw [L2.inner_def,← integral_smul,← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  have he : ⇑(bulkBoxMean v δ hδ) =ᵐ[volume]
      (Ioc v (v+δ)).indicator (fun _ => ((δ⁻¹:ℝ):ℂ)) := indicatorConstLp_coeFn
  filter_upwards [he, SchwartzMap.coeFn_toLp g 2 volume] with x hx hg
  change bulkBoxMean v δ hδ x = _ at hx
  change bulkSchwartzLp g x = g x at hg
  rw [hx,hg]
  by_cases hp : x ∈ Ioc v (v+δ)
  · simp [hp,RCLike.inner_apply,Complex.real_smul, mul_comm]
  · simp [hp]

lemma bulkBoxMean_diff (g : 𝓢(ℝ, ℂ)) (v δ : ℝ) (hδ : 0 < δ) :
    ‖g v - ⟪bulkBoxMean v δ hδ,bulkSchwartzLp g⟫_ℂ‖ ≤
      ‖bulkSchwartzLp (bulkD g)‖ * Real.sqrt δ := by
  let s := Ioc v (v+δ)
  have hmeasure : volume.real s = δ := by
    unfold s Measure.real
    rw [Real.volume_Ioc, add_sub_cancel_left, ENNReal.toReal_ofReal hδ.le]
  have hg : IntegrableOn g s := g.integrable.integrableOn
  have hgc : IntegrableOn (fun _ => g v) s := by
    apply integrableOn_const <;> first | exact enorm_ne_top | simp [s,Real.volume_Ioc]
  rw [bulkBoxMean_pairing]
  change ‖g v - (δ⁻¹:ℝ) • ∫ x in s,g x‖ ≤ _
  have heq : g v - (δ⁻¹:ℝ) • (∫ x in s,g x) =
      (δ⁻¹:ℝ) • ∫ x in s, (g v - g x) := by
    rw [integral_sub hgc hg, integral_const, measureReal_restrict_apply_univ, hmeasure,
      smul_sub,smul_smul,inv_mul_cancel₀ hδ.ne',one_smul]
  rw [heq,norm_smul,Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hδ.le)]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr hδ.le)).trans ?_
  have hi := (hgc.sub hg).norm
  have hj : IntegrableOn (fun _ => ‖bulkSchwartzLp (bulkD g)‖ * Real.sqrt δ) s := by
    apply integrableOn_const <;> first | exact enorm_ne_top | simp [s,Real.volume_Ioc]
  have hh : ∀ᵐ x ∂volume.restrict s, ‖g v-g x‖ ≤ ‖bulkSchwartzLp (bulkD g)‖ * Real.sqrt δ := by
    filter_upwards [ae_restrict_mem (s := s) measurableSet_Ioc] with x hx
    have hl : v < x := hx.1
    have hu : x ≤ v+δ := hx.2
    rw [norm_sub_rev]
    exact (bulkSchwartz_sqrt_modulus_of_L2_deriv g v x).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by rw [abs_of_nonneg (by linarith)]; linarith))
        (norm_nonneg _))
  refine (mul_le_mul_of_nonneg_left (integral_mono_ae hi hj hh) (inv_nonneg.mpr hδ.le)).trans_eq ?_
  rw [integral_const,measureReal_restrict_apply_univ,hmeasure,smul_eq_mul,← mul_assoc, inv_mul_cancel₀ hδ.ne',one_mul]

#print axioms bulkRawEvaluationVector_apply
#print axioms bulkBoxMean_diff

end
end GinibreWall
