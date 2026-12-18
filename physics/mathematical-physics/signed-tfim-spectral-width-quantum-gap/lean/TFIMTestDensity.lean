import TFIMGibbsGradientClosure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TFIMGibbsTestGraph
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

namespace SignedTFIM
open Metric Set Filter MeasureTheory
open scoped ContDiff Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Smooth compact cutoffs approximate locally while retaining a global uniform bound. -/
theorem smoothCompact_pointwiseApprox (f : E → ℝ) (hf : Continuous f)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ x, |f x| ≤ M)
    (R ε : ℝ) (hR : 0 < R) (hε : 0 < ε) :
    ∃ g : compactC1 (E := E),
      (∀ x ∈ closedBall (0 : E) R, |g.val x - f x| < ε) ∧
      (∀ x, |g.val x| ≤ M + ε) := by
  let b : ContDiffBump (0 : E) := ⟨R, R + 1, hR, by linarith⟩
  let K := closedBall (0 : E) (R+1)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hunif : UniformContinuousOn f (cthickening 1 K) :=
    hK.cthickening.uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨δ, hδ, Hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (half_pos hε)
  obtain ⟨a, ha, H⟩ := hf.exists_contDiff_dist_le_of_forall_mem_ball_dist_le (lt_min one_pos hδ)
  have happ (x : E) (hx : x ∈ K) : |a x - f x| < ε := by
    rw [← Real.dist_eq]
    refine (H x (ε/2) fun y hy => ?_).trans_lt (half_lt_self hε)
    rw [mem_ball, lt_min_iff] at hy
    exact (Hδ y (mem_cthickening_of_dist_le y x 1 K hx hy.1.le) x
      (self_subset_cthickening _ hx) hy.2).le
  refine ⟨⟨fun x => b x * a x, (b.contDiff.mul ha).of_le (by simp), b.hasCompactSupport.mul_right⟩, ?_, ?_⟩
  · intro x hx
    change |b x * a x - f x| < ε
    rw [b.one_of_mem_closedBall hx, one_mul]
    exact happ x (closedBall_subset_closedBall (by linarith) hx)
  · intro x
    change |b x * a x| ≤ M + ε
    by_cases hx : x ∈ K
    · have habs : |a x| ≤ M + ε := calc
        |a x| = |a x - f x + f x| := by rw [sub_add_cancel]
        _ ≤ |a x-f x|+|f x| := abs_add_le _ _
        _ ≤ M+ε := by linarith [happ x hx, hb x]
      rw [abs_mul, abs_of_nonneg b.nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) b.le_one).trans habs
    · have hz : b x = 0 := b.zero_of_le_dist (le_of_lt (lt_of_not_ge hx))
      rw [hz, zero_mul, abs_zero]
      linarith

variable [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [IsFiniteMeasure ν]
theorem smoothCompact_L2Approx (f : E → ℝ) (hf : Continuous f)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ x, |f x| ≤ M) :
    ∀ hfLp : MemLp f 2 ν, hfLp.toLp f ∈ closure (Set.range (testValueLp (E := E) (μ := ν))) := by
  intro hfLp
  have hex (n : ℕ) := smoothCompact_pointwiseApprox f hf M hM hb (n+1) (1/(n+1))
    (by positivity) (by positivity)
  choose g hlocal hg using hex
  let gLp := fun n => testValueLp (μ := ν) (g n)
  have hdist (x : E) : Tendsto (fun n => |(g n).val x - f x|) atTop (𝓝 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => abs_nonneg _) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨N, hN⟩ := exists_nat_ge (dist x 0)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hxr : x ∈ closedBall (0 : E) ((n : ℝ)+1) := by
      rw [mem_closedBall]
      exact hN.trans ((Nat.cast_le.mpr hn).trans (by linarith))
    exact (hlocal n x hxr).le
  have hlim (x : E) : Tendsto (fun n => ((g n).val x - f x)^2) atTop (𝓝 0) := by
    have h := (hdist x).pow 2
    simpa only [zero_pow (by decide : 2 ≠ 0), sq_abs] using h
  have hI := tendsto_integral_of_dominated_convergence (μ := ν)
    (F := fun n x => ((g n).val x - f x)^2) (f := fun _ => 0)
    (fun _ => (2*M+1)^2)
    (fun n => (((g n).property.1.continuous.sub hf).pow 2).aestronglyMeasurable)
    (integrable_const _)
    (fun n => Filter.Eventually.of_forall fun x => by
      have hεn : (1 : ℝ)/(n+1) ≤ 1 := (div_le_one₀ (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hd : |(g n).val x - f x| ≤ 2*M+1 :=
        (abs_sub _ _).trans (by linarith [hg n x, hb x])
      change |((g n).val x - f x)^2| ≤ (2*M+1)^2
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs ((g n).val x - f x)]
      nlinarith [abs_nonneg ((g n).val x - f x)])
    (Filter.Eventually.of_forall hlim)
  have hnorm (n : ℕ) :
      ‖gLp n - hfLp.toLp f‖^2 = ∫ x, ((g n).val x - f x)^2 ∂ν := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (gLp n) (hfLp.toLp f),
      (compactContinuous_memLp (μ := ν) (embedCompactTest (g n))).coeFn_toLp,
      hfLp.coeFn_toLp] with x hsub hgn hfn
    change (gLp n) x = (g n).val x at hgn
    rw [hsub]
    change ⟪(gLp n) x - (hfLp.toLp f) x, (gLp n) x - (hfLp.toLp f) x⟫_ℝ = _
    rw [hgn, hfn]
    exact real_inner_self_eq_norm_sq _ |>.trans (sq_abs _)
  have hnormLim : Tendsto (fun n => ‖gLp n - hfLp.toLp f‖ ^ 2) atTop (𝓝 0) := by
    simpa only [hnorm, integral_zero] using hI
  apply mem_closure_of_tendsto (f := gLp) (b := atTop) ?_ (Filter.Eventually.of_forall fun n => Set.mem_range.mpr ⟨g n, rfl⟩)
  have hroot := (Real.continuous_sqrt.tendsto 0).comp hnormLim
  have hd : Tendsto (fun n => dist (gLp n) (hfLp.toLp f)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), dist_eq_norm] using hroot
  exact tendsto_iff_dist_tendsto_zero.mpr hd

theorem smoothCompact_dense_L2 :
    DenseRange (testValueLp (E := E) (μ := ν)) := by
  have hd := Lp.boundedContinuousFunction_dense (p := (2 : ENNReal)) ℝ ν
    (by norm_num : (2 : ENNReal) ≠ ⊤)
  intro a
  refine closure_minimal ?_ isClosed_closure (hd a)
  intro b hb
  obtain ⟨f, he⟩ := Lp.mem_boundedContinuousFunction_iff.mp hb
  have hfLp : MemLp f 2 ν := MemLp.of_bound f.continuous.aestronglyMeasurable ‖f‖
    (Filter.Eventually.of_forall fun x => f.norm_coe_le_norm x)
  have he' : hfLp.toLp f = b := by
    apply Subtype.ext
    exact he
  rw [← he']
  exact smoothCompact_L2Approx f f.continuous ‖f‖ (norm_nonneg f)
    (fun x => by simpa only [← Real.norm_eq_abs] using f.norm_coe_le_norm x) hfLp

theorem gibbs_directionalGraph_zero (μ : Measure E) [μ.IsAddHaarMeasure]
    (V : E → ℝ) (hV : ContDiff ℝ 1 V) [IsFiniteMeasure (gibbsMeasure μ V)]
    (e : E) (s : ℝ) (hs : s ≠ 0)
    (b : Lp ℝ 2 (gibbsMeasure μ V)) :
    letI := gibbsMeasure_compact V hV.continuous (μ := μ)
    WithLp.toLp 2 ((0 : Lp ℝ 2 (gibbsMeasure μ V)), b) ∈
      (LinearMap.range (scaledEnergyGraph (testValueLp (μ := gibbsMeasure μ V))
        ((compactContinuousLp (μ := gibbsMeasure μ V)).comp (dirDTest e)) s)).topologicalClosure →
    b = 0 := by
  let ν := gibbsMeasure μ V
  letI := gibbsMeasure_compact V hV.continuous (μ := μ)
  intro H
  have htest (φ : compactC1 (E := E)) : ⟪testValueLp (μ := ν) φ, b⟫_ℝ = 0 := by
    have h := gibbs_closedGraph_directionalAdjoint μ V hV e φ s _ H
    change s * ⟪testValueLp (μ := ν) φ, b⟫_ℝ =
      ⟪compactContinuousLp (μ := ν) (formalAdjointTest V hV e φ), (0 : Lp ℝ 2 ν)⟫_ℝ at h
    rw [inner_zero_right] at h
    exact (mul_eq_zero.mp h).resolve_left hs
  have hc : IsClosed {a : Lp ℝ 2 ν | ⟪a,b⟫_ℝ = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  refine (inner_self_eq_zero (𝕜 := ℝ)).mp ?_
  apply closure_minimal _ hc (smoothCompact_dense_L2 (ν := ν) b)
  rintro _ ⟨φ, rfl⟩
  exact htest φ

variable {I : Type*} [Fintype I]

noncomputable def gradCoordLp (ν : Measure E) (i : I) :
    Lp (EuclideanSpace ℝ I) 2 ν →L[ℝ] Lp ℝ 2 ν :=
  (PiLp.proj 2 (fun _ : I => ℝ) i).compLpL 2 ν

omit [FiniteDimensional ℝ E] [IsFiniteMeasure ν] in
lemma gradCoordLp_test [IsFiniteMeasureOnCompacts ν] (e : I → E) (i : I)
    (g : compactC1 (E := E)) :
    gradCoordLp ν i (testGradLp e g) = compactContinuousLp (dirDTest (e i) g) := by
  apply Lp.ext
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (σ := RingHom.id ℝ) (PiLp.proj 2 (fun _ : I => ℝ) i) (testGradLp (μ := ν) e g),
    (testGrad_memLp (μ := ν) e g).coeFn_toLp,
    (compactContinuous_memLp (μ := ν) (dirDTest (e i) g)).coeFn_toLp] with x h₁ h₂ h₃
  change (gradCoordLp ν i (testGradLp e g)) x =
      (PiLp.proj 2 (fun _ : I => ℝ) i) ((testGradLp (μ := ν) e g) x) at h₁
  change (testGradLp (μ := ν) e g) x = testGradRaw e g x at h₂
  change (compactContinuousLp (μ := ν) (dirDTest (e i) g)) x = dirD (e i) g.val x at h₃
  rw [h₁,h₂,h₃]
  rfl

theorem gibbs_gradientGraph_zero (μ : Measure E) [μ.IsAddHaarMeasure]
    (V : E → ℝ) (hV : ContDiff ℝ 1 V) [IsFiniteMeasure (gibbsMeasure μ V)]
    (e : I → E) (s : ℝ) (hs : s ≠ 0)
    (b : Lp (EuclideanSpace ℝ I) 2 (gibbsMeasure μ V)) :
    letI := gibbsMeasure_compact V hV.continuous (μ := μ)
    WithLp.toLp 2 ((0 : Lp ℝ 2 (gibbsMeasure μ V)), b) ∈
      (LinearMap.range (scaledEnergyGraph (testValueLp (μ := gibbsMeasure μ V))
        (testGradLp (μ := gibbsMeasure μ V) e) s)).topologicalClosure → b = 0 := by
  let ν := gibbsMeasure μ V
  letI := gibbsMeasure_compact V hV.continuous (μ := μ)
  intro hb
  have hz (i : I) : gradCoordLp ν i b = 0 := by
    let F := fun a : WithLp 2 (Lp ℝ 2 ν × Lp (EuclideanSpace ℝ I) 2 ν) =>
         WithLp.toLp 2 (a.fst, gradCoordLp ν i a.snd)
    have hF : Continuous F := (WithLp.prod_continuous_toLp 2 _ _).comp
      ((continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)).prodMk
        ((gradCoordLp ν i).continuous.comp (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _))))
    let T := LinearMap.range (scaledEnergyGraph (testValueLp (μ := ν))
      ((compactContinuousLp (μ := ν)).comp (dirDTest (e i))) s)
    have hclose : F (WithLp.toLp 2 ((0 : Lp ℝ 2 ν), b)) ∈ T.topologicalClosure := by
      have hinter : IsClosed (F ⁻¹' (T.topologicalClosure : Set _)) :=
        T.isClosed_topologicalClosure.preimage hF
      refine closure_minimal ?_ hinter hb
      rintro _ ⟨g, rfl⟩
      apply T.le_topologicalClosure
      refine ⟨g, ?_⟩
      change WithLp.toLp 2 (s • testValueLp (μ := ν) g, compactContinuousLp (μ := ν) (dirDTest (e i) g)) =
        WithLp.toLp 2 (s • testValueLp (μ := ν) g, gradCoordLp ν i (testGradLp e g))
      rw [gradCoordLp_test]
    exact gibbs_directionalGraph_zero μ V hV (e i) s hs _ hclose
  apply Lp.ext
  have hae (i : I) : ∀ᵐ x ∂ν, (b x) i = 0 := by
    have hfn := ContinuousLinearMap.coeFn_compLpL (σ := RingHom.id ℝ) (PiLp.proj 2 (fun _ : I => ℝ) i) b
    change ∀ᵐ x ∂ν, (gradCoordLp ν i b) x = (b x) i at hfn
    rw [hz i] at hfn
    filter_upwards [hfn, Lp.coeFn_zero (E := EuclideanSpace ℝ I) (p := 2) (μ := ν),
      Lp.coeFn_zero (E := ℝ) (p := 2) (μ := ν)] with x h _ h0
    exact h.symm.trans (by simpa using h0)
  filter_upwards [ae_all_iff.mpr hae, Lp.coeFn_zero (E := EuclideanSpace ℝ I) (p := 2) (μ := ν)] with x h h0
  rw [show ((0 : Lp (EuclideanSpace ℝ I) 2 ν) : E → EuclideanSpace ℝ I) x = 0 by simpa using h0]
  apply WithLp.ofLp_injective
  funext i
  exact h i

/-- The full Gibbs gradient graph is single-valued as a relation on functions. -/
theorem gibbs_gradientGraph_functional (μ : Measure E) [μ.IsAddHaarMeasure]
    (V : E → ℝ) (hV : ContDiff ℝ 1 V) [IsFiniteMeasure (gibbsMeasure μ V)]
    (e : I → E) (s : ℝ) (hs : s ≠ 0)
    (a : Lp ℝ 2 (gibbsMeasure μ V))
    (b c : Lp (EuclideanSpace ℝ I) 2 (gibbsMeasure μ V)) :
    letI := gibbsMeasure_compact V hV.continuous (μ := μ)
    let G := (LinearMap.range (scaledEnergyGraph (testValueLp (μ := gibbsMeasure μ V))
        (testGradLp (μ := gibbsMeasure μ V) e) s)).topologicalClosure
    WithLp.toLp 2 (a, b) ∈ G → WithLp.toLp 2 (a,c) ∈ G → b = c := by
  let ν := gibbsMeasure μ V
  letI := gibbsMeasure_compact V hV.continuous (μ := μ)
  let G := (LinearMap.range (scaledEnergyGraph (testValueLp (μ := ν))
    (testGradLp (μ := gibbsMeasure μ V) e) s)).topologicalClosure
  change WithLp.toLp 2 (a,b) ∈ G → WithLp.toLp 2 (a,c) ∈ G → b = c
  intro hb hc
  have H := G.sub_mem (show WithLp.toLp 2 (a,b) ∈ G from hb) (show WithLp.toLp 2 (a,c) ∈ G from hc)
  have ht : WithLp.toLp 2 (a,b) - WithLp.toLp 2 (a,c) =
      WithLp.toLp 2 ((0 : Lp ℝ 2 ν), b-c) := by
    apply WithLp.ofLp_injective
    simp
  rw [ht] at H
  exact sub_eq_zero.mp (gibbs_gradientGraph_zero μ V hV e s hs (b-c) H)

#print axioms gibbs_gradientGraph_functional
#print axioms gibbs_gradientGraph_zero
#print axioms gibbs_directionalGraph_zero
#print axioms smoothCompact_dense_L2
#print axioms smoothCompact_pointwiseApprox
#print axioms smoothCompact_L2Approx
end SignedTFIM
