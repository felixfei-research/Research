import FinalFisherHartwig
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

open MeasureTheory Set
open scoped Topology BigOperators
noncomputable section
namespace SphericalFH

theorem critical_radial_not_integrable (R γ : ℝ) (hR : 0 < R) (hγ : 2 ≤ γ) :
    ¬ IntegrableOn (fun r : ℝ => r^(1-γ)) (Ioo 0 R) := by
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff hR]
  linarith

theorem critical_disk_lintegral (R γ : ℝ) (hR : 0 < R) (hγ : 2 ≤ γ) :
    (∫⁻ z in Metric.ball (0:ℂ) R, ENNReal.ofReal (‖z‖^(-γ))) = ⊤ := by
  let F := (Metric.ball (0:ℂ) R).indicator (fun z : ℂ => ENNReal.ofReal (‖z‖^(-γ)))
  change (∫⁻ z in Metric.ball (0:ℂ) R, ENNReal.ofReal (‖z‖^(-γ))) = ⊤
  rw [← lintegral_indicator Metric.isOpen_ball.measurableSet]
  change (∫⁻ z : ℂ, F z) = ⊤
  rw [← Complex.lintegral_comp_polarCoord_symm,polarCoord_target]
  have hF : (∫⁻ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
    ENNReal.ofReal p.1 * F (Complex.polarCoord.symm p)) =
      ∫⁻ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        (Iio R).indicator (fun r : ℝ => ENNReal.ofReal (r^(1-γ))) p.1 := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
    have hr : 0 < p.1 := hp.1
    have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by simp [abs_of_pos hr]
    by_cases h : p.1 < R
    · have hm : Complex.polarCoord.symm p ∈ Metric.ball (0:ℂ) R := by
        simpa only [Metric.mem_ball,dist_zero_right,hnorm] using h
      rw [show F (Complex.polarCoord.symm p) = _ from indicator_of_mem hm _,
        indicator_of_mem (show p.1 ∈ Iio R from h), hnorm, ← ENNReal.ofReal_mul hr.le]
      congr 1
      conv_lhs => congr; rw [← Real.rpow_one p.1]
      rw [← Real.rpow_add hr]
      congr 1
    · have hm : Complex.polarCoord.symm p ∉ Metric.ball (0:ℂ) R := by
        simpa only [Metric.mem_ball,dist_zero_right,hnorm] using h
      rw [show F (Complex.polarCoord.symm p) = 0 from indicator_of_notMem hm _,
        indicator_of_notMem (show p.1 ∉ Iio R from h),mul_zero]
  simp only [smul_eq_mul]
  have hg : Measurable (fun r : ℝ => ENNReal.ofReal (r^(1-γ))) := by fun_prop
  rw [hF, Measure.volume_eq_prod, ← Measure.prod_restrict]
  rw [lintegral_prod]
  swap
  · exact (hg.indicator
      measurableSet_Iio |>.comp measurable_fst).aemeasurable
  simp only [lintegral_const]
  rw [lintegral_mul_const]
  swap
  · exact (hg.indicator
      measurableSet_Iio)
  rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    Iio_inter_Ioi]
  have htop : (∫⁻ r in Ioo 0 R, ENNReal.ofReal (r^(1-γ))) = ⊤ := by
    by_contra hn
    apply critical_radial_not_integrable R γ hR hγ
    refine ⟨(show Measurable (fun r : ℝ => r ^ (1-γ)) by fun_prop).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    convert lt_top_iff_ne_top.mpr hn using 1
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact Real.enorm_eq_ofReal (Real.rpow_nonneg (show 0 ≤ r from hr.1.le) _)

  rw [htop, ENNReal.top_mul]
  simp [Real.volume_Ioo, Real.pi_pos]
#print axioms critical_disk_lintegral
end SphericalFH
end

noncomputable section
namespace SphericalFH

/-- A positive continuous factor at one configuration forces the true joint mass
to diverge as soon as one complex coordinate has the critical singularity. -/
theorem critical_joint_lintegral {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (ν : Measure Y) [SigmaFinite ν] [ν.IsOpenPosMeasure]
    (H : ℂ × Y → ℝ) (y₀ : Y) (hH : ContinuousAt H (0,y₀)) (hp : 0 < H (0,y₀))
    (γ : ℝ) (hγ : 2 ≤ γ) :
    (∫⁻ z, ENNReal.ofReal (H z * ‖z.1‖^(-γ)) ∂((volume : Measure ℂ).prod ν)) = ⊤ := by
  have ht : H ⁻¹' Ioi (H (0,y₀)/2) ∈ 𝓝 (0,y₀) :=
    hH.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self hp))
  obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp ht
  have hdom : ∀ z ∈ Metric.ball (0:ℂ) R ×ˢ Metric.ball y₀ R,
      ENNReal.ofReal (H (0,y₀)/2) * ENNReal.ofReal (‖z.1‖^(-γ)) ≤
        ENNReal.ofReal (H z * ‖z.1‖^(-γ)) := by
    intro z hz
    have hh : H (0,y₀)/2 < H z := hsub (by
      change dist z (0,y₀) < R
      rw [Prod.dist_eq, max_lt_iff]; exact hz)
    rw [← ENNReal.ofReal_mul (div_nonneg hp.le (by norm_num))]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hh.le (Real.rpow_nonneg (norm_nonneg _) _))
  apply top_unique
  calc
    ⊤ = ∫⁻ z in Metric.ball (0:ℂ) R ×ˢ Metric.ball y₀ R,
          ENNReal.ofReal (H (0,y₀)/2) * ENNReal.ofReal (‖z.1‖^(-γ))
          ∂((volume : Measure ℂ).prod ν) := by
      have hg : Measurable (fun z : ℂ => ENNReal.ofReal (‖z‖ ^ (-γ))) := by fun_prop
      rw [← Measure.prod_restrict, lintegral_prod]
      swap
      · exact ((hg.comp measurable_fst).const_mul _).aemeasurable
      simp only [lintegral_const]
      rw [lintegral_mul_const, lintegral_const_mul, critical_disk_lintegral R γ hR hγ]
      · simp [(ENNReal.ofReal_pos.mpr (half_pos hp)).ne', (Metric.isOpen_ball.measure_pos ν ⟨y₀,Metric.mem_ball_self hR⟩).ne']
      · exact hg
      · exact Measurable.const_mul (hg) _
    _ ≤ _ := (lintegral_mono_ae (by
      filter_upwards [ae_restrict_mem (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet)] with z hz
      exact hdom z hz)).trans (lintegral_mono' Measure.restrict_le_self (le_refl _))
end SphericalFH
end

noncomputable section
namespace SphericalFH

/-- The true single-insertion spherical chart weight centered at the origin. -/
def centralInsertionWeight (N : ℕ) (γ : ℝ) (z : ℂ) :=
  sphericalBase N z * insertion γ z 0

def centralSmoothFactor (N : ℕ) (γ : ℝ) (z : ℂ) :=
  sphericalBase N z * (Real.exp (-γ/2) * (1+radiusSq z)^(γ/2))

theorem centralInsertionWeight_factor (N : ℕ) (γ : ℝ) (z : ℂ) :
    centralInsertionWeight N γ z = centralSmoothFactor N γ z * ‖z‖^(-γ) := by
  unfold centralInsertionWeight centralSmoothFactor
  rw [one_insertion_geometry]
  simp [radiusSq]
  ring

theorem centralSmoothFactor_pos (N : ℕ) (γ : ℝ) (z : ℂ) :
    0 < centralSmoothFactor N γ z := by
  unfold centralSmoothFactor sphericalBase radiusSq
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (by positivity) _))

theorem centralSmoothFactor_continuous (N : ℕ) (γ : ℝ) :
    Continuous (centralSmoothFactor N γ) := by
  have C : Continuous (fun z : ℂ => 1+radiusSq z) := by unfold radiusSq; fun_prop
  have H : ∀ z : ℂ, 1+radiusSq z ≠ 0 := by intro z; unfold radiusSq; positivity
  unfold centralSmoothFactor sphericalBase
  exact (C.rpow_const (fun z => .inl (H z))).mul
    (continuous_const.mul (C.rpow_const (fun z => .inl (H z))))

end SphericalFH
end

noncomputable section
namespace SphericalFH
open Matrix

/-- Actual unnormalized single-charge mass, not a Bochner integral with a default value. -/
def singleChargeMass (N : ℕ) (γ : ℝ) : ENNReal :=
  ∫⁻ z : Fin N → ℂ, ENNReal.ofReal (vandermondeDensity (centralInsertionWeight N γ) z)

theorem singleChargeMass_eq_top (n : ℕ) {γ : ℝ} (hγ : 2 ≤ γ) :
    singleChargeMass (n+1) γ = ⊤ := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℂ) 0
  let y₀ : Fin n → ℂ := fun i => ((i.val+1 : ℕ) : ℂ)
  let H : ℂ × (Fin n → ℂ) → ℝ := fun p =>
    ‖(Matrix.vandermonde (@Fin.cons n (fun _ => ℂ) p.1 p.2)).det‖^2 *
      (centralSmoothFactor (n+1) γ p.1 * ∏ j, centralInsertionWeight (n+1) γ (p.2 j))
  have he (p : ℂ × (Fin n → ℂ)) : e.symm p = @Fin.cons n (fun _ => ℂ) p.1 p.2 := by
    change @Fin.insertNth n (fun _ => ℂ) 0 p.1 p.2 = _
    exact Fin.insertNth_zero _ _
  have hx (i : Fin n) : y₀ i ≠ 0 := by dsimp [y₀]; norm_cast
  have hw (i : Fin n) :
      ContinuousAt (centralInsertionWeight (n+1) γ) (y₀ i) := by
    rw [show centralInsertionWeight (n+1) γ = fun z => centralSmoothFactor (n+1) γ z * ‖z‖^(-γ) from
      funext (centralInsertionWeight_factor (n+1) γ)]
    exact (centralSmoothFactor_continuous _ _).continuousAt.mul
      (continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.mpr (hx i))))
  have hc : Continuous (fun p : ℂ × (Fin n → ℂ) => @Fin.cons n (fun _ => ℂ) p.1 p.2) := by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_fst
    · exact (continuous_apply j).comp continuous_snd
  have hdet : Continuous (fun v : Fin (n+1) → ℂ => (Matrix.vandermonde v).det) := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    exact (continuous_apply i).pow j.val
  have hcont : ContinuousAt H (0,y₀) := by
    unfold H
    apply ((hdet.comp hc).norm.pow 2).continuousAt.mul
    apply ((centralSmoothFactor_continuous _ _).comp continuous_fst).continuousAt.mul
    have HP (S : Finset (Fin n)) :
        ContinuousAt (fun p : ℂ × (Fin n → ℂ) =>
          ∏ i ∈ S, centralInsertionWeight (n+1) γ (p.2 i)) (0,y₀) := by
      classical
      induction S using Finset.induction_on with
      | empty => simpa using (continuousAt_const : ContinuousAt (fun _ : ℂ × (Fin n → ℂ) => (1:ℝ)) (0,y₀))
      | insert i S hi ih =>
        simp only [Finset.prod_insert hi]
        have hc' : ContinuousAt (fun p : ℂ × (Fin n → ℂ) => p.2 i) (0,y₀) :=
          ((continuous_apply i).comp continuous_snd).continuousAt
        have hi' : ContinuousAt (fun p : ℂ × (Fin n → ℂ) =>
            centralInsertionWeight (n+1) γ (p.2 i)) (0,y₀) :=
          by simpa only [Function.comp_def] using (hw i).comp (x := (0,y₀)) hc'
        exact hi'.mul ih
    exact HP Finset.univ
  have hf : @Fin.cons n (fun _ => ℂ) (0:ℂ) y₀ = fun i : Fin (n+1) => (i.val : ℂ) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · rfl
  have hinj : Function.Injective (@Fin.cons n (fun _ => ℂ) (0:ℂ) y₀) := by
    rw [hf]
    intro i j h
    exact Fin.ext (Nat.cast_injective h)
  have hpos : 0 < H (0,y₀) := by
    unfold H
    apply mul_pos (pow_pos (norm_pos_iff.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hinj)) 2)
    refine mul_pos (centralSmoothFactor_pos _ _ _) (Finset.prod_pos ?_)
    intro i _
    rw [centralInsertionWeight_factor]
    exact mul_pos (centralSmoothFactor_pos _ _ _)
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr (hx i)) _)
  unfold singleChargeMass
  rw [← (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℂ) 0).symm.lintegral_comp_emb
    e.symm.measurableEmbedding]
  convert critical_joint_lintegral (volume : Measure (Fin n → ℂ)) H y₀ hcont hpos γ hγ using 1
  apply lintegral_congr
  intro p
  change ENNReal.ofReal (vandermondeDensity (centralInsertionWeight (n+1) γ) (e.symm p)) = _
  rw [he]
  unfold vandermondeDensity H
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  rw [centralInsertionWeight_factor (n+1) γ p.1]
  congr 1
  ring

#print axioms SphericalFH.singleChargeMass_eq_top
end SphericalFH
end

noncomputable section
namespace SphericalFH

def baseMass (N : ℕ) : ENNReal :=
  ∫⁻ z : Fin N → ℂ, ENNReal.ofReal (vandermondeDensity (sphericalBase N) z)

theorem baseMass_valid (N : ℕ) (hN : 0 < N) : baseMass N ≠ 0 ∧ baseMass N ≠ ⊤ := by
  have hn := sphericalBase_partition_ne_zero N hN
  unfold partition at hn
  rw [← volume_pi] at hn
  have hi : Integrable (fun z : Fin N → ℂ =>
      Complex.ofReal (vandermondeDensity (sphericalBase N) z)) := by
    by_contra H
    exact hn (integral_undef H)
  have hir : Integrable (vandermondeDensity (sphericalBase N) : (Fin N → ℂ) → ℝ) := by
    simpa using Complex.reCLM.integrable_comp hi
  have hp (z : Fin N → ℂ) : 0 ≤ vandermondeDensity (sphericalBase N) z := by
    unfold vandermondeDensity sphericalBase radiusSq
    exact mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (by positivity) _)
  have hfin := hir.hasFiniteIntegral
  rw [hasFiniteIntegral_def] at hfin
  have hnorm : (fun z : Fin N → ℂ => ‖vandermondeDensity (sphericalBase N) z‖ₑ) =
    (fun z => ENNReal.ofReal (vandermondeDensity (sphericalBase N) z)) :=
      funext fun z => Real.enorm_eq_ofReal (hp z)
  rw [hnorm] at hfin
  constructor
  · intro hz
    have hcz : (∫ z : Fin N → ℂ, vandermondeDensity (sphericalBase N) z) = 0 := by
      rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hp)
        hir.aestronglyMeasurable, ← baseMass, hz, ENNReal.toReal_zero]
    rw [integral_complex_ofReal, hcz, Complex.ofReal_zero] at hn
    exact hn rfl
  · exact hfin.ne

/-- The actual normalized nonnegative spherical exponential expectation is infinite
already at a single fixed insertion for every γ ≥ 2 and every positive N. -/
theorem central_single_charge_normalization_infinite (N : ℕ) (hN : N > 0)
    (γ : ℝ) (hγ : 2 ≤ γ) :
    singleChargeMass N γ / baseMass N = ⊤ := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have hB := baseMass_valid (n+1) hN
  rw [singleChargeMass_eq_top n hγ, div_eq_mul_inv, ENNReal.top_mul]
  simp [hB.2]

#print axioms SphericalFH.central_single_charge_normalization_infinite
end SphericalFH
end

noncomputable section
namespace SphericalFH

def sphericalChartLaw (N : ℕ) : Measure (Fin N → ℂ) :=
  (baseMass N)⁻¹ • volume.withDensity (fun z => ENNReal.ofReal
    (vandermondeDensity (sphericalBase N) z))

theorem sphericalChartLaw_probability (N : ℕ) (hN : 0 < N) :
    IsProbabilityMeasure (sphericalChartLaw N) := by
  refine ⟨?_⟩
  unfold sphericalChartLaw
  rw [Measure.smul_apply,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  change (baseMass N)⁻¹ * baseMass N = 1
  exact ENNReal.inv_mul_cancel (baseMass_valid N hN).1 (baseMass_valid N hN).2

/-- Literal expectation against the normalized spherical ensemble chart law. -/
theorem central_single_charge_expectation_infinite (N : ℕ) (hN : 0 < N)
    (γ : ℝ) (hγ : 2 ≤ γ) :
    (∫⁻ z : Fin N → ℂ, ∏ i, ENNReal.ofReal (insertion γ (z i) 0) ∂sphericalChartLaw N) = ⊤ := by
  let F := fun z : Fin N → ℂ => ∏ i, ENNReal.ofReal (insertion γ (z i) 0)
  let G := fun z : Fin N → ℂ => ENNReal.ofReal
    (vandermondeDensity (sphericalBase N) z)
  have fM : Measurable F := by
    unfold F insertion chordSquare radiusSq
    fun_prop
  have gM : Measurable G := by
    unfold G vandermondeDensity sphericalBase radiusSq
    simp_rw [Matrix.det_vandermonde]
    fun_prop
  change (∫⁻ z, F z ∂((baseMass N)⁻¹ • volume.withDensity G)) = ⊤
  rw [lintegral_smul_measure,lintegral_withDensity_eq_lintegral_mul volume gM fM]
  have hprod (z : Fin N → ℂ) : G z * F z =
      ENNReal.ofReal (vandermondeDensity (centralInsertionWeight N γ) z) := by
    have hbase (w : ℂ) : 0 ≤ sphericalBase N w := by unfold sphericalBase radiusSq; positivity
    have hins (w : ℂ) : 0 ≤ insertion γ w 0 := by unfold insertion chordSquare radiusSq; positivity
    have hG : 0 ≤ vandermondeDensity (sphericalBase N) z := by
      unfold vandermondeDensity
      exact mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => hbase _)
    unfold F G
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => hins (z i)), ← ENNReal.ofReal_mul hG]
    unfold vandermondeDensity centralInsertionWeight
    rw [Finset.prod_mul_distrib]
    congr 1
    ring
  simp_rw [Pi.mul_apply, hprod]
  change (baseMass N)⁻¹ * singleChargeMass N γ = ⊤
  rw [mul_comm, ← div_eq_mul_inv]
  exact central_single_charge_normalization_infinite N hN γ hγ
#print axioms SphericalFH.central_single_charge_expectation_infinite
end SphericalFH
end
