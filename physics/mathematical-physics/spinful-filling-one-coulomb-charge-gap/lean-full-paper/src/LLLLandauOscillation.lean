import LLLLandauCoeffBound
set_option maxHeartbeats 1200000
namespace LLLCharge
noncomputable section
open MeasureTheory Complex Set
open scoped Interval

theorem landau_weighted_coeff_integrable {f : ℝ × ℝ → ℂ} (hf : Continuous f)
    (L a : ℝ) (k : ℤ) : Integrable (landauWeightedCoeff L a k f) (landauLineMeasure L) := by
  let P : ℝ × ℝ → ℂ := fun p => (landauIF a k p.1:ℂ)*landauCharacter a k p.2*f p
  have hIF : Continuous (fun p : ℝ × ℝ => (landauIF a k p.1:ℂ)) := by
    unfold landauIF
    fun_prop
  have hP : Continuous P := (hIF.mul ((landau_character_cont a k).comp continuous_snd)).mul hf
  have I := landau_square_integrable hP L
  have J := I.integral_prod_left
  have E : (fun x => ∫ y, P (x,y) ∂landauLineMeasure L) = landauWeightedCoeff L a k f := by
    funext x
    unfold P landauWeightedCoeff landauCoeff
    simp_rw [mul_assoc,integral_const_mul]
  exact E ▸ J

theorem landau_interval_oscillation {W R : ℝ→ℂ} {L x t : ℝ}
    (hd : ∀ y, HasDerivAt W (R y) y)
    (hI : IntegrableOn R (Ioc 0 L)) (hx : x∈Icc 0 L) (ht : t∈Icc 0 L) :
    ‖W x-W t‖ ≤ ∫ y in Ioc 0 L, ‖R y‖ := by
  have hsub : uIoc t x ⊆ Ioc 0 L := by
    intro y hy
    rw [uIoc] at hy
    exact ⟨lt_of_le_of_lt (le_min ht.1 hx.1) hy.1,hy.2.trans (max_le ht.2 hx.2)⟩
  have hInt : IntervalIntegrable R volume t x :=
    ⟨hI.mono_set (Ioc_subset_uIoc.trans hsub),hI.mono_set (Ioc_subset_uIoc'.trans hsub)⟩
  have E : (∫ y in t..x,R y)=W x-W t :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _=>hd y) hInt
  rw [← E]
  have H : ‖∫ y in t..x,R y‖ ≤ ∫ y in uIoc t x, ‖R y‖ :=
    intervalIntegral.norm_integral_le_integral_norm_uIoc
  exact H.trans (setIntegral_mono_set hI.norm (Filter.Eventually.of_forall fun _=>norm_nonneg _) (Filter.Eventually.of_forall hsub))

theorem landau_weighted_oscillation {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    {L a : ℝ} (hL : 0≤L) (hd : a*L=2*Real.pi) (ht : landauTwisted L f)
    (k : ℤ) {x t : ℝ} (hx : x∈Icc 0 L) (ht' : t∈Icc 0 L) :
    ‖landauWeightedCoeff L a k f x-landauWeightedCoeff L a k f t‖ ≤
      ∫ y, ‖landauWeightedCoeff L a k (landauResidual f) y‖ ∂landauLineMeasure L :=
  landau_interval_oscillation (fun y=>landau_weighted_derivative hf hL hd ht k y)
    (landau_weighted_coeff_integrable (landau_residual_cont hf) L a k) hx ht'

theorem landau_weighted_residual_L1 {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (L a : ℝ) (k : ℤ) {C : ℝ} (hC : 0≤C)
    (hbound : ∀ x∈Icc 0 L, landauIF a k x≤C) :
    (∫ x, ‖landauWeightedCoeff L a k (landauResidual f) x‖ ∂landauLineMeasure L) ≤
       C*(∫ p,‖landauResidual f p‖ ∂landauSquareMeasure L) := by
  have hI := (landau_weighted_coeff_integrable (landau_residual_cont hf) L a k).norm
  have hR := landau_square_integrable (landau_residual_cont hf).norm L
  have hJ := hR.integral_prod_left
  unfold landauSquareMeasure at hR ⊢
  rw [integral_prod _ hR,← integral_const_mul]
  apply integral_mono_ae hI (hJ.const_mul C)
  unfold landauLineMeasure
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  unfold landauWeightedCoeff
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (landau_IF_pos a k x).le]
  exact (mul_le_mul_of_nonneg_left (landau_coeff_norm_bound k x) (landau_IF_pos a k x).le).trans
    (mul_le_mul_of_nonneg_right (hbound x (Ioc_subset_Icc_self hx)) (integral_nonneg fun _=>norm_nonneg _))

theorem landau_residual_L1_graph {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 2 f) (L : ℝ) :
    (∫ p,‖landauResidual f p‖ ∂landauSquareMeasure L) ≤
      ‖landauGraphFirst (landauGraph L f)‖*Real.sqrt ((landauSquareMeasure L) univ).toReal := by
  refine le_trans ?_ (landau_l1_l2 (landauGraphFirst (landauGraph L f)))
  apply le_of_eq
  exact integral_congr_ae ((landau_graph_first_ae (L:=L) hf).symm.mono fun _ h=>by simp only [landauResidual,h])

#print axioms landau_weighted_oscillation
#print axioms landau_weighted_residual_L1
#print axioms landau_residual_L1_graph
end
end LLLCharge
