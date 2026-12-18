import TaggedStableKernel
open Set MeasureTheory Filter
open scoped Topology
namespace TaggedStable
open TaggedAlphaTwo

noncomputable def cellEnvelope (α θ x : ℝ) :=
  if x≤1 then varianceEnvelope θ*x^(1-α) else varianceEnvelope θ*x^(-α)

theorem integrable_cell_envelope {α θ : ℝ} (hα1 : 1<α) (hα2 : α<2) :
    IntegrableOn (cellEnvelope α θ) (Ioi 0) := by
  have hu : Ioi (0:ℝ)=Ioc 0 1 ∪ Ioi 1 := by
    ext x
    simp only [mem_Ioi,mem_union,mem_Ioc]
    constructor
    · intro h
      by_cases h1 : x≤1
      · exact Or.inl ⟨h,h1⟩
      · exact Or.inr (lt_of_not_ge h1)
    · rintro (h|h)
      · exact h.1
      · linarith
  rw [hu,integrableOn_union]
  constructor
  · have hi : IntegrableOn (fun x : ℝ => varianceEnvelope θ*x^(1-α)) (Ioc 0 1) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      exact ((intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0:ℝ)<1)).mpr (by linarith : -1 < 1-α)).const_mul _
    exact hi.congr_fun (fun x hx => (if_pos hx.2).symm) measurableSet_Ioc
  · have hi : IntegrableOn (fun x : ℝ => varianceEnvelope θ*x^(-α)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -α < -1) zero_lt_one).const_mul _
    exact hi.congr_fun (fun x hx => (if_neg (not_le.mpr hx)).symm) measurableSet_Ioi

theorem cell_point_domination {α θ y x : ℝ} (hα1 : 1<α) (hx : 0<x) (hy : x≤y) :
    ‖stableDensity α θ y‖≤cellEnvelope α θ x := by
  have hy0 := hx.trans_le hy
  unfold cellEnvelope
  by_cases hh : x≤1
  · rw [if_pos hh]
    have h := stable_density_norm (α:=α) (θ:=θ) (q:=2) hy0 (by norm_num) le_rfl
    rw [show (2:ℝ)-1-α=1-α by ring] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx hy (by linarith))
      (by unfold varianceEnvelope; positivity))
  · rw [if_neg hh]
    have h := stable_density_norm (α:=α) (θ:=θ) (q:=1) hy0 le_rfl (by norm_num)
    rw [show (1:ℝ)-1-α= -α by ring] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx hy (by linarith))
      (by unfold varianceEnvelope; positivity))

theorem stable_cell_integrable {α θ A : ℝ} (hα1 : 1<α) (hα2 : α<2) (hA : 0<A) :
    IntegrableOn (fun x => stableDensity α θ (rightSample A x)) (Ioi (0:ℝ)) :=
  (integrable_cell_envelope (θ:=θ) hα1 hα2).mono'
    (((measurable_stableDensity α θ).comp (measurable_rightSample A)).aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Ioi).mono (fun _ hx =>
      cell_point_domination hα1 hx (sample_ge hA)))

theorem stable_kernel_cell_identity {α θ A : ℝ} (hA : 0<A) (n : ℕ) :
    (1/A:ℝ) • stableDensity α θ (((n:ℝ)+1)/A) =
      (A^α:ℝ) • powerJump α θ A n := by
  have hm : 0<(n:ℝ)+1 := by positivity
  have hd : ((n:ℝ)+1)^(1+α)≠0 := (Real.rpow_pos_of_pos hm _).ne'
  have hdA : A^(1+α)≠0 := (Real.rpow_pos_of_pos hA _).ne'
  have hr : A^(1+α)=A*A^α := by rw [Real.rpow_add hA,Real.rpow_one]
  simp only [stableDensity,powerJump,Complex.real_smul,Real.div_rpow hm.le hA.le,Complex.ofReal_div]
  rw [hr]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hA.ne',Complex.ofReal_ne_zero.mpr hd]
  <;> ring

theorem scaled_stable_one_sided_exponent {α θ : ℝ} (hα1 : 1<α) (hα2 : α<2) :
    Tendsto (fun A : ℝ => ((A^α:ℝ):ℂ)*(∑' n,powerJump α θ A n)) atTop
      (𝓝 (∫ x in Ioi (0:ℝ),stableDensity α θ x)) := by
  have hd : Tendsto (fun A : ℝ => ∫ x in Ioi (0:ℝ),stableDensity α θ (rightSample A x)) atTop
      (𝓝 (∫ x in Ioi (0:ℝ),stableDensity α θ x)) := by
    apply tendsto_integral_filter_of_dominated_convergence (cellEnvelope α θ)
    · exact Eventually.of_forall (fun A =>
        ((measurable_stableDensity α θ).comp (measurable_rightSample A)).aestronglyMeasurable)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with A hA
      exact (ae_restrict_mem measurableSet_Ioi).mono (fun x hx =>
        cell_point_domination hα1 hx (sample_ge hA))
    · exact integrable_cell_envelope hα1 hα2
    · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with x hx
      have ht := tendsto_rightSample (le_of_lt hx)
      have ht' : Tendsto (fun A => rightSample A x) atTop (𝓝[Ioi 0] x) :=
        tendsto_nhdsWithin_iff.mpr ⟨ht,by
          filter_upwards [eventually_gt_atTop (0:ℝ)] with A hA
          exact lt_of_lt_of_le hx (sample_ge hA)⟩
      exact ((continuousOn_stableDensity α θ) x hx).tendsto.comp ht'
  refine hd.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with A hA
  rw [stable_cell_integral_eq_tsum hA (stable_cell_integrable hα1 hα2 hA)]
  simp only [stable_kernel_cell_identity hA, Complex.real_smul,tsum_mul_left]

end TaggedStable
