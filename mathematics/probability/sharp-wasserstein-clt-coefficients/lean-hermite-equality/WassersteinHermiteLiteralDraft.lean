import WassersteinHermiteOriginalDraft

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal NNReal
noncomputable section
namespace WassersteinHermite
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable {ι : Type*} [Fintype ι]

theorem standardGaussianMeasure_probability :
    IsProbabilityMeasure (standardGaussianMeasure E) := by
  let c := gaussianConstant E
  let μ := standardGaussianMeasure E
  have hfin := gaussianShape_moment (E:=E) c 0 (by norm_num)
  simp only [Real.rpow_zero] at hfin
  have hfinite : IsFiniteMeasure μ :=
    (integrable_const_iff_isFiniteMeasure (show (1:ℝ)≠0 by norm_num)).mp hfin
  letI := hfinite
  have hI : (∫ _ : E, (1:ℝ) ∂μ)=1 := by
    unfold μ standardGaussianMeasure gaussianMeasure
    rw [integral_withDensity_eq_integral_smul (gaussianShape_continuous c).measurable]
    change (∫ x : E, (c:ℝ)*Real.exp (-(‖x‖^2)/2)*1)=1
    simp only [mul_one,integral_const_mul]
    have he (x : E) : -(‖x‖^2)/2 = -(1/2:ℝ)*‖x‖^2 := by ring
    simp_rw [he]
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num : 0 < (1/2:ℝ))]
    change (2*Real.pi)^(-(Module.finrank ℝ E:ℝ)/2) *
      (Real.pi/(1/2))^((Module.finrank ℝ E:ℝ)/2)=1
    rw [show Real.pi/(1/2)=2*Real.pi by ring,←Real.rpow_add (by positivity)]
    rw [show -(Module.finrank ℝ E:ℝ)/2+(Module.finrank ℝ E:ℝ)/2=0 by ring,Real.rpow_zero]
  refine ⟨?_⟩
  simpa only [integral_const,smul_eq_mul,mul_one,measureReal_def,
    ENNReal.toReal_eq_one_iff] using hI

theorem memLp_real_exponent (p : ℝ) (hp : 0<p) (U : E → E) (μ : Measure E) :
    MemLp U (ENNReal.ofReal p) μ ↔
      AEStronglyMeasurable U μ ∧ Integrable (fun x=>‖U x‖^p) μ := by
  have hn : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  constructor
  · intro h
    refine ⟨h.aestronglyMeasurable,?_⟩
    have hh := (integrable_norm_rpow_iff h.aestronglyMeasurable hn ENNReal.ofReal_ne_top).mpr h
    rwa [ENNReal.toReal_ofReal hp.le] at hh
  · rintro ⟨hm,hI⟩
    exact (integrable_norm_rpow_iff hm hn ENNReal.ofReal_ne_top).mp
      (by simpa [ENNReal.toReal_ofReal hp.le] using hI)

theorem lpCost_eq_toReal_eLpNorm (p : ℝ) (hp : 0<p) (U : E → E) (μ : Measure E)
    (hU : MemLp U (ENNReal.ofReal p) μ) :
    (eLpNorm U (ENNReal.ofReal p) μ).toReal = lpCost p μ U := by
  have hn : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  rw [hU.eLpNorm_eq_integral_rpow_norm hn ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal]
  · simp [lpCost,momentAction,ENNReal.toReal_ofReal hp.le,one_div]
  · exact Real.rpow_nonneg (integral_nonneg (fun _=>Real.rpow_nonneg (norm_nonneg _) _)) _

/-- The Hermite field minimizes the actual standard Gaussian Lᵖ variational problem exactly
in the quadratic case or for a symmetric rank-one/zero third tensor. -/
theorem CubicTensor.Wasserstein_PartII_Hermite_equality [Nontrivial E]
    (p : ℝ) (hp : 2≤p) (K : CubicTensor E) (b : OrthonormalBasis ι ℝ E) :
    let V := K.hermiteField (K.traceIn b)
    let μ := standardGaussianMeasure E
    let q := ENNReal.ofReal p
    MemLp V q μ ∧ K.HasGaussianSource b V ∧
      (IsLeast {r : ℝ≥0∞ | ∃ U : E → E, MemLp U q μ ∧ K.HasGaussianSource b U ∧
             eLpNorm U q μ = r} (eLpNorm V q μ) ↔ p=2 ∨ K.UnitCube) := by
  intros V μ q
  have hpos : 0<p := by linarith
  have hV := (K.hermiteField_smooth (K.traceIn b) (m:=1)).continuous.aestronglyMeasurable (μ:=μ)
  have hI := K.hermite_integrable (gaussianConstant E) p hpos.le (K.traceIn b)
  have hMP : MemLp V q μ := (memLp_real_exponent p hpos V μ).mpr ⟨hV,hI⟩
  have hSource : K.HasGaussianSource b V :=
    fun φ hφ => K.hermite_actual_distributional_source b (gaussianConstant E) φ hφ
  refine ⟨hMP,hSource,?_⟩
  have hSwitch (U : E → E) (hU : MemLp U q μ) :
      eLpNorm V q μ ≤ eLpNorm U q μ ↔ lpCost p μ V ≤ lpCost p μ U := by
    rw [←lpCost_eq_toReal_eLpNorm p hpos V μ hMP,←lpCost_eq_toReal_eLpNorm p hpos U μ hU]
    exact (ENNReal.toReal_le_toReal hMP.eLpNorm_lt_top.ne hU.eLpNorm_lt_top.ne).symm
  trans K.IsOriginalMin b p
  · constructor
    · intro h
      refine ⟨hV,hI,hSource,?_⟩
      intro U hUm hUint hUS
      have hU := (memLp_real_exponent p hpos U μ).mpr ⟨hUm,hUint⟩
      exact (hSwitch U hU).mp (h.2 ⟨U,hU,hUS,rfl⟩)
    · rintro ⟨_,_,_,h⟩
      refine ⟨⟨V,hMP,hSource,rfl⟩,?_⟩
      rintro y ⟨U,hU,hUS,rfl⟩
      have hu := (memLp_real_exponent p hpos U μ).mp hU
      exact (hSwitch U hU).mpr (h U hu.1 hu.2 hUS)
  · exact K.standard_gaussian_original_optimal_iff p hp b

#print axioms CubicTensor.Wasserstein_PartII_Hermite_equality
end WassersteinHermite
