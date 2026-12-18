import TFIMWittenTiltedGradient
namespace SignedTFIM
open MeasureTheory
open Filter Set
open scoped Convolution Topology
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype I] [HasContDiffBump E]

theorem weakDerivative_zero_constant
    (μ : Measure E) [SFinite μ] [μ.IsAddHaarMeasure] [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (u : E → ℝ) (hu : LocallyIntegrable u μ)
    (b : I → E) (hb : Submodule.span ℝ (Set.range b) = ⊤)
    (h : ∀ i (φ : E → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∫ x, u x * dirD (b i) φ x ∂μ) = 0) :
    ∃ c : ℝ, u =ᵐ[μ] (fun _ => c) := by
  let p (n : ℕ) : ContDiffBump (0:E) := {
    rIn := ((n:ℝ)+1)⁻¹, rOut := 2*((n:ℝ)+1)⁻¹
    rIn_pos := by positivity
    rIn_lt_rOut := by have H : 0 < ((n:ℝ)+1)⁻¹ := by positivity
                      linarith }
  let y (n : ℕ) := smoothByKernel μ u ((p n).normed μ)
  have hy (n : ℕ) : Differentiable ℝ (y n) := by
    intro x
    exact ((p n).hasCompactSupport_normed.hasFDerivAt_convolution_right
      (ContinuousLinearMap.lsmul ℝ ℝ) hu ((p n).contDiff_normed (n := 1)) x).differentiableAt
  have hZero (n : ℕ) (x : E) (i : I) : dirD (b i) (y n) x = 0 := by
    let w := (p n).normed μ
    have hw := (p n).contDiff_normed (μ := μ) (n := 1)
    have hwc := (p n).hasCompactSupport_normed (μ := μ)
    let φ := fun z => w (x-z)
    have hφ : ContDiff ℝ 1 φ := hw.comp (contDiff_const.sub contDiff_id)
    have hφc : HasCompactSupport φ := by
      convert hwc.comp_homeomorph ((Homeomorph.neg E).trans (Homeomorph.addLeft x)) using 1
      funext z
      simp [φ, w, sub_eq_add_neg]
    have hh := h i φ hφ hφc
    change dirD (b i) (smoothByKernel μ u w) x = 0
    rw [smoothByKernel_dirD μ u w hu hw hwc (b i)]
    rw [dirD_translateReflect w (hw.differentiable le_rfl) x (b i)] at hh
    rw [smoothByKernel, convolution_def]
    simpa [mul_neg, integral_neg] using hh
  have hConst (n : ℕ) : y n = fun _ => y n 0 := by
    apply eq_of_fderiv_eq (hy n) (differentiable_const _) _ 0 rfl
    intro x
    change fderiv ℝ (y n) x = fderiv ℝ (Function.const E (y n 0)) x
    rw [fderiv_const]
    ext v
    change v ∈ LinearMap.ker (fderiv ℝ (y n) x).toLinearMap
    have H : Submodule.span ℝ (Set.range b) ≤ LinearMap.ker (fderiv ℝ (y n) x).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact hZero n x i
    rw [hb] at H
    exact H (Set.mem_univ v)
  have hr : ∀ᶠ n in atTop, (p n).rOut ≤ (2:ℝ)*(p n).rIn :=
    Filter.Eventually.of_forall (fun _ => le_rfl)
  have hs : Tendsto (fun n => (p n).rOut) atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => (2:ℝ)*((n:ℝ)+1)⁻¹) atTop (𝓝 0)
    have H := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1:ℝ)
      (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa using tendsto_const_nhds.mul H
  have hLim : ∀ᵐ x ∂μ, Tendsto (fun n => y n x) atTop (𝓝 (u x)) := by
    have hv := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (φ := p) (K := 2) hs hr hu
    filter_upwards [hv] with x hx
    have he (n : ℕ) : y n = ((p n).normed μ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] u := by
      rw [show y n = smoothByKernel μ u ((p n).normed μ) from rfl, smoothByKernel_eq_mollifyReal]
      rfl
    simpa only [he] using hx
  obtain ⟨x,hx⟩ := hLim.exists
  refine ⟨u x, ?_⟩
  filter_upwards [hLim] with z hz
  have hh : (fun n => y n z) = (fun n => y n x) := by
    funext n
    rw [hConst n]
  rw [hh] at hz
  exact tendsto_nhds_unique hz hx

#print axioms weakDerivative_zero_constant

theorem gibbsWeighted_weakDerivative_zero_constant
    (μ : Measure E) [SFinite μ] [μ.IsAddHaarMeasure] [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (u V : E → ℝ) (hum : Measurable u) (hV : ContDiff ℝ 1 V)
    (hu : Integrable (fun x => (u x)^2) (gibbsMeasure μ V))
    (b : I → E) (hb : Submodule.span ℝ (Set.range b) = ⊤)
    (h : ∀ i (φ : compactC1 (E := E)),
      (∫ x, u x * adjD V (b i) φ.val x ∂gibbsMeasure μ V) = 0) :
    ∃ c : ℝ, u =ᵐ[gibbsMeasure μ V] (fun _ => c) := by
  let w := gibbsWeightRoot V
  let W := gibbsUnweight V
  have hW : Continuous W := (gibbsUnweight_contDiff V hV).continuous
  have hw : Continuous w := Real.continuous_exp.comp (hV.continuous.neg.div_const _)
  have hwu : Integrable (fun x => (w x*u x)^2) μ :=
    gibbsRoot_sq_integrable μ V u hV.continuous hu
  have hMul (x : E) : W x*w x = 1 := by
    unfold W w gibbsUnweight gibbsWeightRoot
    rw [← Real.exp_add, show V x/2 + -V x/2 = 0 by ring, Real.exp_zero]
  have huLoc : LocallyIntegrable u μ := by
    rw [locallyIntegrable_iff]
    intro K hK
    letI : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hK.measure_lt_top (μ := μ)⟩
    have huK : IntegrableOn (fun x => (u x)^2) K μ := by
      have H := compactSquare_integrable_mul_continuous μ (fun x => w x*u x) W
        (hw.measurable.mul hum) hW hwu K hK
      simpa only [← mul_assoc, hMul, one_mul] using H
    exact ((integrable_const (1:ℝ)).add huK).mono' hum.aestronglyMeasurable
      (Eventually.of_forall (fun y => by
        change ‖u y‖ ≤ 1+(u y)^2
        rw [Real.norm_eq_abs]
        nlinarith [sq_nonneg (|u y|-1),sq_abs (u y)]))
  have hTest (i : I) (ψ : E → ℝ) (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
      (∫ x, u x * dirD (b i) ψ x ∂μ) = 0 := by
    let v := b i
    let H := fun x => Real.exp (V x)
    have hH : ContDiff ℝ 1 H := hV.exp
    let φ : compactC1 (E := E) := ⟨H*ψ,hH.mul hψ,hψc.mul_left⟩
    have hh := h i φ
    rw [gibbs_integral_eq μ V _ hV.continuous] at hh
    have hd (x : E) : dirD v H x = H x*dirD v V x := by
      unfold dirD H
      exact congrArg (fun T : E →L[ℝ] ℝ => T v)
        (((Real.hasDerivAt_exp (V x)).comp_hasFDerivAt x
          ((hV.differentiable le_rfl) x).hasFDerivAt).fderiv)
    have hid (x : E) : (u x*adjD V v φ.val x)*gibbsWeight V x = -(u x*dirD v ψ x) := by
      have hK : H x*gibbsWeight V x = 1 := by unfold H gibbsWeight; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      change (u x*adjD V v (H*ψ) x)*gibbsWeight V x = _
      unfold adjD
      rw [dirD_mul_of_diff v x H ψ (hH.differentiable le_rfl x) (hψ.differentiable le_rfl x), hd]
      simp only [Pi.mul_apply]
      calc
        _ = (H x*gibbsWeight V x)*(-(u x*dirD v ψ x)) := by ring
        _ = _ := by rw [hK,one_mul]
    change (∫ x, (u x*adjD V v φ.val x)*gibbsWeight V x ∂μ) = 0 at hh
    simp_rw [hid,integral_neg,neg_eq_zero] at hh
    exact hh
  obtain ⟨c,hc⟩ := weakDerivative_zero_constant μ u huLoc b hb hTest
  exact ⟨c,hc.filter_mono (withDensity_absolutelyContinuous μ _).ae_le⟩

#print axioms gibbsWeighted_weakDerivative_zero_constant

theorem gibbs_closedGraph_zeroGradient_constant
    (μ : Measure E) [SFinite μ] [μ.IsAddHaarMeasure] [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (b : I → E) (hb : Submodule.span ℝ (Set.range b) = ⊤) (V : E → ℝ)
    (hV : ContDiff ℝ 1 V) (s : ℝ)
    (a : WithLp 2 (Lp ℝ 2 (gibbsMeasure μ V) × Lp (EuclideanSpace ℝ I) 2 (gibbsMeasure μ V))) :
    let ν := gibbsMeasure μ V
    letI := gibbsMeasure_compact V hV.continuous (μ := μ)
    a ∈ (LinearMap.range (scaledEnergyGraph (testValueLp (μ := ν))
      (testGradLp (μ := ν) b) s)).topologicalClosure →
    a.snd = 0 → ∃ c : ℝ, (fun x => a.fst x) =ᵐ[ν] (fun _ => c) := by
  let ν := gibbsMeasure μ V
  letI := gibbsMeasure_compact V hV.continuous (μ := μ)
  dsimp only
  intro ha h0
  have hm := (Lp.stronglyMeasurable a.fst).measurable
  have hi := (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable a.fst)).mp (Lp.memLp a.fst)
  apply gibbsWeighted_weakDerivative_zero_constant μ (fun x => a.fst x) V hm hV hi b hb
  intro i φ
  have H := gibbs_closedGraph_coordinateAdjoint_integral μ b V hV s i φ a ha
  have hI : (∫ x, ((a.snd x) i)*φ.val x ∂ν) = 0 := by
    rw [h0]
    have he : (∫ x, (((0 : Lp (EuclideanSpace ℝ I) 2 ν) x) i)*φ.val x ∂ν) =
        ∫ _ : E, (0:ℝ) ∂ν := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_zero (E := EuclideanSpace ℝ I) (p := 2) (μ := ν)] with x hx
      rw [hx]
      simp
    simpa using he
  rw [hI,mul_zero] at H
  exact H.symm

#print axioms gibbs_closedGraph_zeroGradient_constant

noncomputable def gibbsAdjointTestSpan (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (b : I → E) (V : E → ℝ) (hV : ContDiff ℝ 1 V) :
    Submodule ℝ (Lp ℝ 2 (gibbsMeasure μ V)) :=
  let ν := gibbsMeasure μ V
  letI := gibbsMeasure_compact V hV.continuous (μ := μ)
  Submodule.span ℝ (Set.range (fun p : I × compactC1 (E := E) =>
    compactContinuousLp (μ := ν) (formalAdjointTest V hV (b p.1) p.2)))

open scoped InnerProductSpace

theorem gibbsAdjointTestSpan_dense_centered (μ : Measure E)
    [SFinite μ] [μ.IsAddHaarMeasure] [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (b : I → E) (hb : Submodule.span ℝ (Set.range b) = ⊤) (V : E → ℝ) (hV : ContDiff ℝ 1 V)
    (g : Lp ℝ 2 (gibbsMeasure μ V))
    (hg : Integrable (fun x => g x) (gibbsMeasure μ V))
    (h0 : (∫ x, g x ∂gibbsMeasure μ V) = 0) :
    g ∈ (gibbsAdjointTestSpan μ b V hV).topologicalClosure := by
  let ν := gibbsMeasure μ V
  letI := gibbsMeasure_compact V hV.continuous (μ := μ)
  let S := gibbsAdjointTestSpan μ b V hV
  change g ∈ S.topologicalClosure
  rw [← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal]
  intro u hu
  have huM := (Lp.stronglyMeasurable u).measurable
  have huI := (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have hWeak (i : I) (φ : compactC1 (E := E)) :
     (∫ x, u x*adjD V (b i) φ.val x ∂ν) = 0 := by
    have hi : compactContinuousLp (μ := ν) (formalAdjointTest V hV (b i) φ) ∈ S :=
      Submodule.subset_span ⟨(i,φ),rfl⟩
    have hU := (S.mem_orthogonal' u).mp hu _ hi
    rw [scalarLp_compactContinuous_inner_integral ν u _] at hU
    convert hU using 2
    ext x
    dsimp [adjD,formalAdjointTest]
    ring
  obtain ⟨c,hc⟩ := gibbsWeighted_weakDerivative_zero_constant μ (fun x => u x) V huM hV huI b hb hWeak
  rw [L2.inner_def]
  have hInt : (∫ x, ⟪u x,g x⟫_ℝ ∂ν) = ∫ x, c*g x ∂ν := by
    apply integral_congr_ae
    filter_upwards [hc] with x hx
    rw [hx, real_inner_comm]
    rfl
  change (∫ x, ⟪u x,g x⟫_ℝ ∂ν) = 0
  rw [hInt, integral_const_mul, h0, mul_zero]

#print axioms gibbsAdjointTestSpan_dense_centered
end SignedTFIM
