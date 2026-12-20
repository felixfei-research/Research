import FBMTransition
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
Source draft for the probabilistic realization of the exact latent covariance.
The only probability seed is an independent family of unit Gaussian reals.
It does not assume that the continuous-time state or any endpoint pair is
Gaussian. The L² series and the Gaussian law of its limit are separate steps.
-/

noncomputable section
set_option maxHeartbeats 500000

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

variable {Ω I : Type*} [MeasurableSpace Ω]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]

structure NormalSeed where
  Z : I → Ω → ℝ
  measurable_Z : ∀ i, Measurable (Z i)
  indep_Z : iIndepFun Z μ
  law_Z : ∀ i, μ.map (Z i) = gaussianReal 0 1

namespace NormalSeed

variable {μ} (G : NormalSeed (I := I) μ)

omit [IsProbabilityMeasure μ] in
theorem memLp (i : I) : MemLp (G.Z i) 2 μ := by
  have hnormal : MemLp id 2 (μ.map (G.Z i)) := by
    rw [G.law_Z]
    exact memLp_id_gaussianReal (2 : ℝ≥0)
  exact hnormal.comp_of_map (G.measurable_Z i).aemeasurable

def Z₂ (i : I) : Lp ℝ 2 μ := (G.memLp i).toLp (G.Z i)

omit [IsProbabilityMeasure μ] in
lemma ae_Z₂ (i : I) : G.Z₂ i =ᵐ[μ] G.Z i := (G.memLp i).coeFn_toLp

omit [IsProbabilityMeasure μ] in
lemma mean (i : I) : (∫ ω, G.Z i ω ∂μ) = 0 := by
  calc
    _ = ∫ x : ℝ, id x ∂μ.map (G.Z i) :=
      (integral_map (G.measurable_Z i).aemeasurable aestronglyMeasurable_id).symm
    _ = 0 := by
      rw [G.law_Z]
      exact integral_id_gaussianReal

omit [IsProbabilityMeasure μ] in
lemma mean_sq (i : I) : (∫ ω, (G.Z i ω)^2 ∂μ) = 1 := by
  calc
    _ = ∫ x : ℝ, x^2 ∂μ.map (G.Z i) := (integral_map
      (G.measurable_Z i).aemeasurable
      (measurable_id'.pow_const 2).aestronglyMeasurable).symm
    _ = 1 := by
      rw [G.law_Z]
      have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
      rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at h
      simpa using h

theorem orthonormal_Z₂ : Orthonormal ℝ G.Z₂ := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [L2.inner_def]
  calc
    (∫ ω : Ω, ⟪G.Z₂ i ω, G.Z₂ j ω⟫_ℝ ∂μ) = ∫ ω, G.Z i ω * G.Z j ω ∂μ := by
      apply integral_congr_ae
      filter_upwards [G.ae_Z₂ i, G.ae_Z₂ j] with ω hi hj
      rw [hi, hj]
      simp [mul_comm]
    _ = if i = j then 1 else 0 := by
      split_ifs with h
      · subst j
        simpa [pow_two] using G.mean_sq i
      · rw [(G.indep_Z.indepFun h).integral_fun_mul_eq_mul_integral
          (G.measurable_Z i).aestronglyMeasurable (G.measurable_Z j).aestronglyMeasurable,
          G.mean, zero_mul]

def gaussianSeries : lp (fun _ : I ↦ ℝ) 2 →ₗᵢ[ℝ] Lp ℝ 2 μ :=
  G.orthonormal_Z₂.orthogonalFamily.linearIsometry

theorem hasSum_gaussianSeries (c : lp (fun _ : I ↦ ℝ) 2) :
    HasSum (fun i ↦ c i • G.Z₂ i) (G.gaussianSeries c) := by
  simpa [gaussianSeries, LinearIsometry.toSpanSingleton] using
    G.orthonormal_Z₂.orthogonalFamily.hasSum_linearIsometry c

def sqNN (a : ℝ) : ℝ≥0 := ⟨a^2, sq_nonneg a⟩

omit [IsProbabilityMeasure μ] in
theorem weighted_Z_law (c : I → ℝ) (i : I) :
    μ.map (fun ω ↦ c i * G.Z i ω) = gaussianReal 0 (sqNN (c i)) := by
  change μ.map ((fun x ↦ c i * x) ∘ G.Z i) = _
  rw [← Measure.map_map (measurable_id'.const_mul _) (G.measurable_Z i), G.law_Z]
  simpa [sqNN] using (gaussianReal_map_const_mul (μ := 0) (v := 1) (c i))

theorem finite_Z_law (c : I → ℝ) (s : Finset I) :
    μ.map (fun ω ↦ ∑ i ∈ s, c i * G.Z i ω) = gaussianReal 0 (∑ i ∈ s, sqNN (c i)) := by
  classical
  let F : I → Ω → ℝ := fun i ω ↦ c i * G.Z i ω
  have hIndep : iIndepFun F μ :=
    G.indep_Z.comp (fun i x ↦ c i * x) (fun _ ↦ measurable_id'.const_mul _)
  have hm (i) : Measurable (F i) := (G.measurable_Z i).const_mul _
  induction s using Finset.induction_on with
  | empty =>
    simp [gaussianReal_zero_var, Measure.map_const]
  | @insert j s hjs ih =>
    have hSep := (hIndep.indepFun_finset_sum_of_notMem hm hjs).symm
    have hEq : (∑ i ∈ s, F i) = fun ω ↦ ∑ i ∈ s, c i * G.Z i ω := by
      funext ω
      simp [F, Finset.sum_apply]
    have hsum : μ.map (∑ i ∈ s, F i) = gaussianReal 0 (∑ i ∈ s, sqNN (c i)) := by
      rw [hEq]
      exact ih
    have hn := gaussianReal_add_gaussianReal_of_indepFun hSep (G.weighted_Z_law c j) hsum
    have hEqAdd : F j + ∑ i ∈ s, F i =
        fun ω ↦ c j * G.Z j ω + ∑ i ∈ s, c i * G.Z i ω := by
      funext ω
      exact congrArg (fun z : ℝ ↦ c j * G.Z j ω + z) (congrFun hEq ω)
    rw [hEqAdd, zero_add] at hn
    simpa only [Finset.sum_insert hjs] using hn

theorem ae_finite_Z₂ (c : I → ℝ) (s : Finset I) :
    ((∑ i ∈ s, c i • G.Z₂ i : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ]
      fun ω ↦ ∑ i ∈ s, c i * G.Z i ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (Lp.coeFn_zero ℝ 2 μ)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (c i • G.Z₂ i) (∑ j ∈ s, c j • G.Z₂ j),
      Lp.coeFn_smul (c i) (G.Z₂ i), G.ae_Z₂ i, ih] with ω hsum hsmul hz hprev
    simp only [Pi.add_apply] at hsum
    simp only [Pi.smul_apply, smul_eq_mul] at hsmul
    rw [hsum,hsmul,hz,hprev]

end NormalSeed

/-- The Gaussian law survives the L² limit; characteristic functions use an
a.e. subsequence and a unit dominating constant, so no uniform mgf estimates
or Gaussianity of the limit are assumed. -/
theorem normal_l2_limit {J : Type*} {l : Filter J} [NeBot l] [l.IsCountablyGenerated]
    {F : J → Lp ℝ 2 μ} {g : Lp ℝ 2 μ} {v : J → ℝ≥0} {v₀ : ℝ≥0}
    (hF : Tendsto F l (𝓝 g)) (hV : Tendsto v l (𝓝 v₀))
    (hLaw : ∀ k, μ.map (F k : Ω → ℝ) = gaussianReal 0 (v k)) :
    μ.map (g : Ω → ℝ) = gaussianReal 0 v₀ := by
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hF).exists_seq_tendsto_ae'
  apply Measure.ext_of_charFun
  funext t
  let φ : ℝ → ℂ := fun x ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)
  have hφ : Continuous φ := by unfold φ; fun_prop
  have hn (x : ℝ) : ‖φ x‖ ≤ 1 := by
    simp [φ, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have hChar (f : Lp ℝ 2 μ) :
      charFun (μ.map (f : Ω → ℝ)) t = ∫ ω, φ (f ω) ∂μ := by
    rw [charFun_apply_real]
    change (∫ x : ℝ, φ x ∂μ.map (f : Ω → ℝ)) = _
    exact integral_map (Lp.aestronglyMeasurable f).aemeasurable hφ.measurable.aestronglyMeasurable
  have hInt : Tendsto (fun n ↦ ∫ ω, φ (F (ns n) ω) ∂μ) atTop (𝓝 (∫ ω, φ (g ω) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) (fun n ↦ ?_)
      (integrable_const 1) (fun n ↦ ae_of_all _ fun ω ↦ hn _) ?_
    · have hae' : AEMeasurable (fun ω ↦ φ (F (ns n) ω)) μ :=
        hφ.measurable.comp_aemeasurable (Lp.aestronglyMeasurable (F (ns n))).aemeasurable
      exact hae'.aestronglyMeasurable
    · filter_upwards [hae] with ω hω
      exact (hφ.tendsto _).comp hω
  simp_rw [← hChar, hLaw] at hInt
  have hCv : Continuous (fun w : ℝ≥0 ↦ charFun (gaussianReal 0 w) t) := by
    simp_rw [charFun_gaussianReal]
    fun_prop
  exact tendsto_nhds_unique hInt ((hCv.tendsto _).comp (hV.comp hns))

theorem NormalSeed.gaussianSeries_law {μ : Measure Ω} [IsProbabilityMeasure μ]
    [IsCountablyGenerated (atTop : Filter (Finset I))]
    (G : NormalSeed (I := I) μ) (c : lp (fun _ : I ↦ ℝ) 2) :
    μ.map (G.gaussianSeries c : Ω → ℝ) =
      gaussianReal 0 ⟨‖c‖ ^ 2, sq_nonneg _⟩ := by
  classical
  let F : Finset I → Lp ℝ 2 μ := fun s ↦ ∑ i ∈ s, c i • G.Z₂ i
  let v : Finset I → ℝ≥0 := fun s ↦ ∑ i ∈ s, NormalSeed.sqNN (c i)
  have ht : Tendsto F atTop (𝓝 (G.gaussianSeries c)) := G.hasSum_gaussianSeries c
  have hv : Tendsto v atTop (𝓝 ⟨‖c‖ ^ 2, sq_nonneg _⟩) := by
    apply NNReal.tendsto_coe.mp
    have h2 : ((2 : ℝ≥0∞).toReal) = (2 : ℝ) := by norm_num
    simpa [v, NormalSeed.sqNN, HasSum, Real.norm_eq_abs, h2, Real.rpow_two, sq_abs] using
      (lp.hasSum_norm (p := 2) (show 0 < (2 : ℝ≥0∞).toReal by rw [h2]; positivity) c)
  apply normal_l2_limit μ ht hv
  intro s
  rw [Measure.map_congr (G.ae_finite_Z₂ (fun i ↦ c i) s)]
  exact G.finite_Z_law (fun i ↦ c i) s

/-- Isonormal realization of *this* exact causal latent family from independent
standard normal coefficients and a Hilbert basis, rather than a supplied
Gaussian two-time transition law. -/
def latentWhiteRealization (G : NormalSeed (I := I) μ)
    (b : HilbertBasis I ℝ WhiteChannels) : WhiteChannels →ₗᵢ[ℝ] Lp ℝ 2 μ :=
  G.gaussianSeries.comp b.repr.toLinearIsometry

theorem latentWhite_cov (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)
    (H : PositiveHurst) (t s : ℝ) :
    ⟪latentWhiteRealization μ G b (aggregateX H t),
      latentWhiteRealization μ G b (aggregateX H s)⟫_ℝ =
      (1/2 : ℝ)*Real.exp (-H.h*|s-t|) + H.h*Real.exp (-(1-H.h)*|s-t|) -
        ∑' n, binomTail H.h n * Real.exp (-fastRate H.h n*|s-t|) := by
  rw [(latentWhiteRealization μ G b).inner_map_map, aggregateX_cov]

/-- Each linear observable of the latent noise realization is exactly Gaussian. -/
theorem latentWhite_law [IsCountablyGenerated (atTop : Filter (Finset I))]
    (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels) (x : WhiteChannels) :
    μ.map (latentWhiteRealization μ G b x : Ω → ℝ) =
      gaussianReal 0 ⟨‖x‖^2, sq_nonneg _⟩ := by
  change μ.map (G.gaussianSeries (b.repr x) : Ω → ℝ) = _
  rw [G.gaussianSeries_law]
  simp

/-- Finite linear combinations of realized coordinates are exactly Gaussian.
Thus this is joint Gaussianity, not merely normal one-coordinate marginals. -/
theorem latent_finite_linear_law [IsCountablyGenerated (atTop : Filter (Finset I))]
    {J : Type*} (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)
    (H : PositiveHurst) (index : J → ℝ × LatentCoordinate) (c : J → ℝ) (s : Finset J) :
    μ.map (fun ω ↦ ∑ i ∈ s, c i *
      (latentWhiteRealization μ G b (latentVector H (index i).1 (index i).2)) ω) =
      gaussianReal 0
        ⟨‖∑ i ∈ s, c i • latentVector H (index i).1 (index i).2‖^2, sq_nonneg _⟩ := by
  classical
  let V : J → WhiteChannels := fun i ↦ latentVector H (index i).1 (index i).2
  let A := latentWhiteRealization μ G b
  have hsum (t : Finset J) :
      (A (∑ i ∈ t, c i • V i) : Ω → ℝ) =ᵐ[μ]
        fun ω ↦ ∑ i ∈ t, c i * A (V i) ω := by
    induction t using Finset.induction_on with
    | empty =>
      simpa using (Lp.coeFn_zero ℝ 2 μ)
    | @insert i t hi ih =>
      simp only [Finset.sum_insert hi, map_add, map_smul]
      filter_upwards [Lp.coeFn_add (c i • A (V i)) (A (∑ j ∈ t, c j • V j)),
        Lp.coeFn_smul (c i) (A (V i)), ih] with ω hadd hmul hprev
      simp only [Pi.add_apply] at hadd
      simp only [Pi.smul_apply, smul_eq_mul] at hmul
      rw [hadd, hmul, hprev]
  change μ.map (fun ω ↦ ∑ i ∈ s, c i * A (V i) ω) = _
  rw [← Measure.map_congr (hsum s)]
  exact latentWhite_law μ G b _

#print axioms NormalSeed.gaussianSeries_law
#print axioms latentWhite_law
#print axioms latent_finite_linear_law
#print axioms latentWhite_cov

end PositiveHurstFBM
