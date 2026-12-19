import GinibreBulkUniformOfficial

open MeasureTheory Set Filter
open scoped ENNReal Topology Real
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 4000000

def bulkMomentumInterval (y : ℝ) : Set ℝ :=
  Ioo (-Real.sqrt (2-y^2)) (Real.sqrt (2-y^2))

def bulkWallNormalAmplitude (a u p : ℝ) : ℝ :=
  Real.sqrt (2*(a-p))*Real.exp (-(a-p)*u)

def bulkWallSection (y a u : ℝ) (g : ℝ → ℂ) : ℝ → ℂ :=
  (bulkMomentumInterval y).indicator (fun p => (bulkWallNormalAmplitude a u p:ℂ)*g p)

def bulkNormalizedInverse (g : ℝ → ℂ) (v : ℝ) : ℂ :=
  ((Real.sqrt (2*Real.pi))⁻¹:ℝ) •
    ∫ p, Complex.exp (((v*p:ℝ):ℂ)*Complex.I) * g p

def bulkWallEmbedding (y a : ℝ) (g : ℝ → ℂ) (x : ℝ × ℝ) : ℂ :=
  bulkNormalizedInverse (bulkWallSection y a x.1 g) x.2

/-- Sectionwise one-dimensional Fourier–Plancherel in the unitary momentum normalization. -/
def BulkWallClassicalPlancherel : Prop :=
  ∀ g : ℝ → ℂ, Integrable g volume → MemLp g 2 volume →
    (∫⁻ v, ENNReal.ofReal (‖bulkNormalizedInverse g v‖^2)) =
      ∫⁻ p, ENNReal.ofReal (‖g p‖^2)

lemma bulkMomentumInterval_rate_pos (y a p : ℝ) (ha : Real.sqrt 2 ≤ a)
    (hp : p ∈ bulkMomentumInterval y) : 0 < a-p := by
  have h : Real.sqrt (2-y^2) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y])
  exact sub_pos.mpr (hp.2.trans_le (h.trans ha))

lemma bulkWallNormalAmplitude_sq (a p u : ℝ) (h : 0 < a-p) :
    bulkWallNormalAmplitude a u p ^ 2 = (2*(a-p))*Real.exp (-(2*(a-p))*u) := by
  unfold bulkWallNormalAmplitude
  rw [mul_pow,Real.sq_sqrt (by linarith),← Real.exp_nat_mul]
  norm_num
  congr 1 <;> ring_nf <;> simp

lemma bulkWallNormalAmplitude_integral (a p : ℝ) (h : 0 < a-p) :
    (∫⁻ u, ENNReal.ofReal (bulkWallNormalAmplitude a u p ^ 2) ∂(volume.restrict (Ioi 0))) = 1 := by
  have hc : -(2*(a-p)) < 0 := by linarith
  have hI := (integrableOn_exp_mul_Ioi (a := -(2*(a-p))) hc 0).const_mul (2*(a-p))
  simp_rw [bulkWallNormalAmplitude_sq a p _ h]
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall (by intro; positivity))]
  have hi := integral_exp_mul_Ioi (a := -(2*(a-p))) hc (0:ℝ)
  rw [integral_const_mul,hi,mul_zero,Real.exp_zero]
  rw [show 2 * (a-p) * (-1 / -(2*(a-p))) = 1 by field_simp]
  simp

theorem bulkWallEmbedding_isometry_lintegral (y a : ℝ) (ha : Real.sqrt 2 ≤ a)
    (HP : BulkWallClassicalPlancherel) (g : ℝ → ℂ) (hg : Measurable g)
    (hI : ∀ u, Integrable (bulkWallSection y a u g) volume)
    (hL : ∀ u, MemLp (bulkWallSection y a u g) 2 volume) :
    (∫⁻ u, ∫⁻ v, ENNReal.ofReal (‖bulkWallEmbedding y a g (u,v)‖^2)
      ∂(volume : Measure ℝ) ∂(volume.restrict (Ioi 0))) =
      ∫⁻ p, ENNReal.ofReal (‖g p‖^2) ∂(volume.restrict (bulkMomentumInterval y)) := by
  simp_rw [bulkWallEmbedding,HP _ (hI _) (hL _)]
  have hmB : MeasurableSet (bulkMomentumInterval y) := measurableSet_Ioo
  have hf : Measurable (fun z : ℝ × ℝ =>
      ENNReal.ofReal (‖bulkWallSection y a z.1 g z.2‖^2)) := by
    apply ENNReal.measurable_ofReal.comp
    apply Measurable.pow_const
    apply Measurable.norm
    change Measurable (fun z : ℝ × ℝ => (Prod.snd ⁻¹' bulkMomentumInterval y).indicator
      (fun z => (bulkWallNormalAmplitude a z.1 z.2:ℂ)*g z.2) z)
    apply Measurable.indicator _ (measurable_snd hmB)
    exact (Complex.continuous_ofReal.comp (show Continuous fun z : ℝ × ℝ =>
      bulkWallNormalAmplitude a z.1 z.2 by unfold bulkWallNormalAmplitude; fun_prop)).measurable.mul
        (hg.comp measurable_snd)
  rw [lintegral_lintegral_swap hf.aemeasurable]
  rw [← lintegral_indicator hmB]
  apply lintegral_congr
  intro p
  by_cases hp : p ∈ bulkMomentumInterval y
  · rw [indicator_of_mem hp]
    have hr := bulkMomentumInterval_rate_pos y a p ha hp
    have hw (u : ℝ) : 0 ≤ bulkWallNormalAmplitude a u p := by unfold bulkWallNormalAmplitude; positivity
    have hnorm (u : ℝ) :
        ENNReal.ofReal (‖bulkWallSection y a u g p‖^2) =
          ENNReal.ofReal (‖g p‖^2) * ENNReal.ofReal (bulkWallNormalAmplitude a u p^2) := by
      unfold bulkWallSection
      rw [indicator_of_mem hp,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw u),
        mul_pow,mul_comm,ENNReal.ofReal_mul (sq_nonneg _)]
    simp_rw [hnorm]
    rw [lintegral_const_mul _ (by unfold bulkWallNormalAmplitude; fun_prop),bulkWallNormalAmplitude_integral _ _ hr,mul_one]
  · rw [indicator_of_notMem hp]
    simp [bulkWallSection,indicator_of_notMem hp]

theorem bulkWallSection_memLp (y a u : ℝ) (g : ℝ → ℂ) (hg : Measurable g)
    (hL : MemLp g 2 (volume.restrict (bulkMomentumInterval y))) :
    MemLp (bulkWallSection y a u g) 2 volume ∧
      Integrable (bulkWallSection y a u g) volume := by
  let b := Real.sqrt (2-y^2)
  let C := Icc (-b) b
  have hm : MeasurableSet (bulkMomentumInterval y) := measurableSet_Ioo
  have hfin : volume (bulkMomentumInterval y) < ∞ := by
    unfold bulkMomentumInterval
    simp [Real.volume_Ioo]
  letI : IsFiniteMeasure (volume.restrict (bulkMomentumInterval y)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hfin⟩
  have hA : Continuous fun p => ‖bulkWallNormalAmplitude a u p‖ := by
    unfold bulkWallNormalAmplitude
    fun_prop
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := -b) (b := b)).bddAbove_image hA.continuousOn
  have ht : MemLp (fun p => (bulkWallNormalAmplitude a u p:ℂ)*g p) 2
      (volume.restrict (bulkMomentumInterval y)) := by
    apply hL.of_le_mul (c := M)
      (((Complex.continuous_ofReal.comp (show Continuous fun p => bulkWallNormalAmplitude a u p by
        unfold bulkWallNormalAmplitude; fun_prop)).measurable).mul hg).aestronglyMeasurable
    filter_upwards [ae_restrict_mem hm] with p hp
    rw [norm_mul,Function.comp_apply,Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (hM ⟨p,⟨hp.1.le,hp.2.le⟩,rfl⟩) (norm_nonneg _)
  exact ⟨(memLp_indicator_iff_restrict hm).mpr ht,
    (integrable_indicator_iff hm).mpr (ht.integrable (by norm_num))⟩

theorem bulkWallEmbedding_band_isometry_lintegral (y a : ℝ) (ha : Real.sqrt 2 ≤ a)
    (HP : BulkWallClassicalPlancherel) (g : ℝ → ℂ) (hg : Measurable g)
    (hL : MemLp g 2 (volume.restrict (bulkMomentumInterval y))) :
    (∫⁻ u, ∫⁻ v, ENNReal.ofReal (‖bulkWallEmbedding y a g (u,v)‖^2)
      ∂(volume : Measure ℝ) ∂(volume.restrict (Ioi 0))) =
      ∫⁻ p, ENNReal.ofReal (‖g p‖^2) ∂(volume.restrict (bulkMomentumInterval y)) :=
  bulkWallEmbedding_isometry_lintegral y a ha HP g hg
    (fun u => (bulkWallSection_memLp y a u g hg hL).2)
    (fun u => (bulkWallSection_memLp y a u g hg hL).1)

#print axioms bulkWallEmbedding_isometry_lintegral
end
end GinibreWall
