import HardyCanonicalSeries
import HardyCanonicalHeat
import HardyCanonicalSlices

open MeasureTheory Set Metric
namespace HardyCanonical

noncomputable def higherKernel {d : ℕ} (μ : Measure (WienerPath d)) (a : ℝ) : Space d → ℝ :=
  diagonalZero (fun z => exponentialMean μ a 1 z - 1 - firstMean μ a 1 z)

noncomputable def orderKernel {d : ℕ} (μ : Measure (WienerPath d)) (a : ℝ) (n : ℕ) : Space d → ℝ :=
  diagonalZero (fun z => ∫ ω, momentTerm (sameAction a 1 z ω) n ∂μ)

noncomputable def firstErrorKernel {d : ℕ} (μ : Measure (WienerPath d)) (a : ℝ) : Space d → ℝ :=
  diagonalZero (fun z => firstMean μ a 1 z - a^2 / ‖z‖^2)

theorem same_family_kernels_measurable (d : ℕ) (μ : Measure (WienerPath d))
    [SFinite μ] (a : ℝ) :
    Measurable (higherKernel μ a) ∧ Measurable (firstErrorKernel μ a) ∧
      ∀ n, Measurable (orderKernel μ a n) := by
  obtain ⟨hM,hQ⟩ := canonical_means_measurable d μ a
  have h : Measurable (fun z : Space d => ((1:ℝ),z)) := measurable_const.prodMk measurable_id
  refine ⟨diagonalZero_measurable (((hM.comp h).sub_const _).sub (hQ.comp h)),
    diagonalZero_measurable ((hQ.comp h).sub (measurable_const.div (continuous_norm.measurable.pow_const (2:ℕ)))),
    fun n => diagonalZero_measurable ?_⟩
  have hm : Measurable (fun p : Space d × WienerPath d => sameAction a 1 p.1 p.2) :=
    ((exposure_measurable d a).comp (measurable_const.prodMk measurable_id)).ennreal_toReal
  exact (((hm.pow_const n).div_const (n.factorial:ℝ)).stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

theorem orderKernel_nonnegative {d : ℕ} (μ : Measure (WienerPath d)) (a : ℝ) (n : ℕ)
    (z : Space d) : 0 ≤ orderKernel μ a n z := by
  unfold orderKernel diagonalZero
  split_ifs
  · norm_num
  · apply integral_nonneg
    intro ω
    unfold momentTerm
    exact div_nonneg (pow_nonneg ENNReal.toReal_nonneg _) (Nat.cast_nonneg _)

theorem higherKernel_same_series {d : ℕ} (μ : Measure (WienerPath d))
    [IsProbabilityMeasure μ] (a : ℝ)
    (hExp : ∀ z : Space d, z ≠ 0 → Integrable (fun ω => Real.exp (sameAction a 1 z ω)) μ)
    (z : Space d) :
    HasSum (fun n : ℕ => orderKernel μ a (n+2) z) (higherKernel μ a z) := by
  by_cases hz : z = 0
  · simp [orderKernel,higherKernel,diagonalZero,hz,hasSum_zero]
  · simpa [orderKernel,higherKernel,diagonalZero,hz] using
      same_path_higher_exponential_sum μ a 1 z (hExp z hz)

theorem higherKernel_nonnegative {d : ℕ} (μ : Measure (WienerPath d))
    [IsProbabilityMeasure μ] (a : ℝ)
    (hExp : ∀ z : Space d, z ≠ 0 → Integrable (fun ω => Real.exp (sameAction a 1 z ω)) μ)
    (z : Space d) : 0 ≤ higherKernel μ a z :=
  (higherKernel_same_series μ a hExp z).tsum_eq ▸ tsum_nonneg (fun _ => orderKernel_nonnegative μ a _ z)

theorem pair_product_of_slices {d : ℕ} (F : Space d → ℝ) (hm : Measurable F)
    (hn : ∀ z, 0 ≤ F z) {R : ℝ} (hFin : volume (ball (0:Space d) R) ≠ ⊤)
    (hI : IntegrableOn F (ball (0:Space d) (2*R))) :
    Integrable (fun p : Space d × Space d => F (p.1-p.2))
      ((volume.restrict (ball (0:Space d) R)).prod (volume.restrict (ball (0:Space d) R))) := by
  obtain ⟨hs,hD⟩ := integral_slice_rules volume F hm hFin hI
  have hMe : Measurable (fun p : Space d × Space d => F (p.1-p.2)) :=
    hm.comp (measurable_fst.sub measurable_snd)
  apply (integrable_prod_iff hMe.aestronglyMeasurable).2
  refine ⟨(ae_restrict_mem isOpen_ball.measurableSet).mono hs,?_⟩
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hn _)] using hD

theorem actual_higher_order_isometries_sum {d : ℕ} (μ : Measure (WienerPath d))
    [IsProbabilityMeasure μ] (a : ℝ)
    (hExp : ∀ z : Space d, z ≠ 0 → Integrable (fun ω => Real.exp (sameAction a 1 z ω)) μ)
    {R : ℝ} (hFin : volume (ball (0:Space d) R) ≠ ⊤)
    (hI : IntegrableOn (higherKernel μ a) (ball (0:Space d) (2*R))) :
    HasSum (fun n : ℕ => HardyShortTime.ballCov volume R (orderKernel μ a (n+2)))
      (HardyShortTime.ballCov volume R (higherKernel μ a)) := by
  let m := volume.restrict (ball (0:Space d) R)
  let f := fun (n : ℕ) (p : Space d × Space d) => orderKernel μ a (n+2) (p.1-p.2)
  let G := fun p : Space d × Space d => higherKernel μ a (p.1-p.2)
  obtain ⟨hG,hD,hO⟩ := same_family_kernels_measurable d μ a
  have hM (n : ℕ) : Measurable (f n) := (hO (n+2)).comp (measurable_fst.sub measurable_snd)
  have hNon n p : 0 ≤ f n p := orderKernel_nonnegative μ a (n+2) (p.1-p.2)
  have hGP : Integrable G (m.prod m) :=
    pair_product_of_slices _ hG (higherKernel_nonnegative μ a hExp) hFin hI
  have hS p : HasSum (fun n => f n p) (G p) := higherKernel_same_series μ a hExp (p.1-p.2)
  have hs := integrate_nonnegative_series (m.prod m) f G hM hNon hGP hS
  have hf (n : ℕ) : Integrable (f n) (m.prod m) := by
    apply Integrable.mono' hGP (hM n).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hNon _ _), ← (hS p).tsum_eq]
      exact (hS p).summable.le_tsum n (fun k _ => hNon k p)
  have hseq (n : ℕ) : (∫ p, f n p ∂m.prod m) =
      HardyShortTime.ballCov volume R (orderKernel μ a (n+2)) := integral_prod _ (hf n)
  have hLim : (∫ p, G p ∂m.prod m) = HardyShortTime.ballCov volume R (higherKernel μ a) :=
    integral_prod _ hGP
  simpa only [hseq,hLim] using hs

end HardyCanonical
