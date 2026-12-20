import FBMEndpointRegressionGeometry
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
Measurable readback of the actual two slow endpoint regression means.
The normalized real endpoint sample is not assumed to be ℓ². This proof
uses deterministic finite approximations with summable squared errors,
then the actual isonormal sample at those approximations.
-/

noncomputable section
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

variable {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)
variable [IsCountablyGenerated (atTop : Filter (Finset I))]

private theorem regression_readback_finite_sum {J : Type*} (v : J → WhiteChannels)
    (c : J → ℝ) (T : Finset J) :
    (latentWhiteRealization μ G b (∑ k ∈ T, c k • v k) : Ω → ℝ) =ᵐ[μ]
      (fun ω ↦ ∑ k ∈ T, c k * isonormalSample μ G b (v k) ω) := by
  classical
  let A := latentWhiteRealization μ G b
  induction T using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty,map_zero] using Lp.coeFn_zero ℝ 2 μ
  | @insert k T hk ih =>
    simp only [Finset.sum_insert hk,map_add,map_smul]
    filter_upwards [Lp.coeFn_add (c k • A (v k)) (A (∑ j ∈ T,c j • v j)),
      Lp.coeFn_smul (c k) (A (v k)),(ae_isonormalSample μ G b (v k)).symm,ih] with ω ha hs hv hprev
    simp only [Pi.add_apply] at ha
    simp only [Pi.smul_apply,smul_eq_mul] at hs
    rw [ha,hs,hv,hprev]

private theorem regression_ae_L2_tendsto_of_sq_sum (f : ℕ → Lp ℝ 2 μ) (g : Lp ℝ 2 μ)
    (hF : Summable (fun j ↦ ‖f j-g‖^2)) :
    ∀ᵐ ω ∂μ, Tendsto (fun j ↦ f j ω) atTop (𝓝 (g ω)) := by
  let R (j : ℕ) := f j-g
  let E (j : ℕ) (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal ((R j ω)^2)
  have hM (j : ℕ) : AEMeasurable (E j) μ :=
    ((Lp.aestronglyMeasurable (R j)).aemeasurable.pow_const 2).ennreal_ofReal
  have hI (j : ℕ) : (∫⁻ ω, E j ω ∂μ) = ENNReal.ofReal (‖R j‖^2) := by
    have hInt : Integrable (fun ω ↦ (R j ω)^2) μ :=
      (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable (R j))).1 (Lp.memLp (R j))
    have hR : (∫ ω, (R j ω)^2 ∂μ) = ‖R j‖^2 := by
      rw [← real_inner_self_eq_norm_sq,L2.inner_def]
      simp [pow_two]
    rw [← hR]
    exact (ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
  have hEnd : (∫⁻ ω, ∑' j, E j ω ∂μ) ≠ ∞ := by
    rw [lintegral_tsum hM]
    simp_rw [hI]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hF]
    exact ENNReal.ofReal_ne_top
  have hFin := ae_lt_top' (AEMeasurable.ennreal_tsum hM) hEnd
  have hSub (j : ℕ) : (R j : Ω → ℝ) =ᵐ[μ] fun ω ↦ f j ω-g ω := Lp.coeFn_sub _ _
  filter_upwards [hFin,ae_all_iff.mpr hSub] with ω hω he
  have hZ : Tendsto (fun j ↦ E j ω) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have hZ' : Tendsto (fun j ↦ (R j ω)^2) atTop (𝓝 0) := by
    have ht := (ENNReal.tendsto_toReal (show (0 : ℝ≥0∞) ≠ ∞ from ENNReal.zero_ne_top)).comp hZ
    have heq : ENNReal.toReal ∘ (fun j ↦ E j ω) = (fun j ↦ (R j ω)^2) := by
      funext j
      exact ENNReal.toReal_ofReal (sq_nonneg _)
    rw [heq,ENNReal.toReal_zero] at ht
    exact ht
  have hN : Tendsto (fun j ↦ ‖R j ω‖) atTop (𝓝 0) := by
    have ht := Real.continuous_sqrt.continuousAt.tendsto.comp hZ'
    have heq : Real.sqrt ∘ (fun j ↦ (R j ω)^2) = (fun j ↦ ‖R j ω‖) := by
      funext j
      change Real.sqrt ((R j ω)^2) = ‖R j ω‖
      rw [Real.sqrt_sq_eq_abs,Real.norm_eq_abs]
    rw [heq,Real.sqrt_zero] at ht
    exact ht
  apply tendsto_iff_norm_sub_tendsto_zero.2
  exact (tendsto_congr' (Eventually.of_forall fun j ↦ congrArg norm (he j))).1 hN

abbrev RegressionSample := RegressionIndex → ℝ

def regressionBaseSample (H : PositiveHurst) (s : ℝ) (ω : Ω) : RegressionSample :=
  fun j ↦ isonormalSample μ G b (regressionVector H s j) ω

def regressionInnovationSample (H : PositiveHurst) {s : ℝ} (hs : 0 < s) (ω : Ω) : Bool → ℝ :=
  fun j ↦ isonormalSample μ G b (regressionInnovationUnit H hs j) ω

theorem measurable_regressionBaseSample (H : PositiveHurst) (s : ℝ) :
    Measurable (regressionBaseSample μ G b H s) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_isonormalSample μ G b _

theorem measurable_regressionInnovationSample (H : PositiveHurst) {s : ℝ} (hs : 0 < s) :
    Measurable (regressionInnovationSample μ G b H hs) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_isonormalSample μ G b _

/-- A fixed Borel functional reads a regression coefficient vector in any
actual isometric realization of the same regression coordinates. -/
theorem regression_frame_fixed_Borel (q : RegressionCoeff) :
    ∃ W : RegressionSample → ℝ, Measurable W ∧
      ∀ (F : RegressionCoeff →ₗᵢ[ℝ] WhiteChannels) (v : RegressionIndex → WhiteChannels)
        (_ : ∀ i, F (lp.single 2 i (1 : ℝ) : RegressionCoeff) = v i),
        W ∘ (fun ω i ↦ isonormalSample μ G b (v i) ω) =ᵐ[μ]
          isonormalSample μ G b (F q) := by
  classical
  let p (T : Finset RegressionIndex) : RegressionCoeff := ∑ i ∈ T, lp.single 2 i (q i)
  have hq : Tendsto p atTop (𝓝 q) :=
    lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ∞) q
  have hsmall (j : ℕ) : ∃ T, ‖p T-q‖ < (1/2 : ℝ)^j := by
    exact (((tendsto_iff_norm_sub_tendsto_zero.1 hq).eventually
      (gt_mem_nhds (pow_pos (by norm_num) j))).exists)
  choose S hS using hsmall
  let pₛ (j : ℕ) (x : RegressionSample) : ℝ := ∑ i ∈ S j, q i*x i
  have hpₛ (j : ℕ) : Measurable (pₛ j) :=
    (S j).measurable_fun_sum fun i _ ↦ (measurable_pi_apply i).const_mul _
  let W (x : RegressionSample) : ℝ := Filter.limsup (fun j ↦ pₛ j x) atTop
  refine ⟨W,Measurable.limsup hpₛ,?_⟩
  intro F v hBase
  let A := latentWhiteRealization μ G b
  let f (j : ℕ) := A (F (p (S j)))
  let g := A (F q)
  have hs : Summable (fun j ↦ ‖f j-g‖^2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j ↦ ?_)
      (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/4 : ℝ)) (by norm_num))
    change ‖A (F (p (S j))) - A (F q)‖^2 ≤ (1/4 : ℝ)^j
    rw [← map_sub,← map_sub,LinearIsometry.norm_map,LinearIsometry.norm_map]
    calc
      _ ≤ ((1/2 : ℝ)^j)^2 :=
        (sq_le_sq₀ (norm_nonneg _) (pow_nonneg (by norm_num) _)).2 (hS j).le
      _ = _ := by rw [pow_right_comm]; norm_num
  have ha := regression_ae_L2_tendsto_of_sq_sum μ f g hs
  have hOne (i : RegressionIndex) : lp.single 2 i (q i) = q i • (lp.single 2 i (1 : ℝ) : RegressionCoeff) := by
    rw [← lp.single_smul]
    simp
  have hSingle (i : RegressionIndex) :
      F (lp.single 2 i (q i)) = q i • v i :=
    (congrArg F (hOne i)).trans ((map_smul F (q i) (lp.single 2 i (1 : ℝ) : RegressionCoeff)).trans
      (congrArg (fun x : WhiteChannels ↦ q i • x) (hBase i)))
  have hFrame (j : ℕ) : F (p (S j)) = ∑ i ∈ S j,q i • v i :=
    (map_sum F _ _).trans (Finset.sum_congr rfl fun i _ ↦ hSingle i)
  have hAE (j : ℕ) :
      (f j : Ω → ℝ) =ᵐ[μ] pₛ j ∘ (fun ω i ↦ isonormalSample μ G b (v i) ω) := by
    have h := regression_readback_finite_sum μ G b v q (S j)
    exact (EventuallyEq.of_eq (congrArg (fun y : WhiteChannels ↦ (A y : Ω → ℝ)) (hFrame j))).trans h
  filter_upwards [ha,ae_all_iff.mpr hAE,(ae_isonormalSample μ G b (F q)).symm] with ω hω he hg
  have hT : Tendsto (fun j ↦ pₛ j (fun i ↦ isonormalSample μ G b (v i) ω)) atTop (𝓝 (g ω)) :=
    (tendsto_congr' (Eventually.of_forall he)).1 hω
  exact hT.limsup_eq.trans hg

private theorem ae_white_add_smul (x y : WhiteChannels) (a : ℝ) :
    isonormalSample μ G b (x + a • y) =ᵐ[μ]
      (fun ω ↦ isonormalSample μ G b x ω + a*isonormalSample μ G b y ω) := by
  let A := latentWhiteRealization μ G b
  have h := ae_isonormalSample μ G b (x+a • y)
  change isonormalSample μ G b (x+a • y) =ᵐ[μ] A (x+a • y) at h
  rw [map_add,map_smul] at h
  filter_upwards [h,Lp.coeFn_add (A x) (a • A y),Lp.coeFn_smul a (A y),
    (ae_isonormalSample μ G b x).symm,(ae_isonormalSample μ G b y).symm] with ω h1 h2 h3 hx hy
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h2 h3
  rw [h1,h2,h3,hx,hy]

theorem regressionMean_measurable_readback (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    (i : Bool) :
    ∃ W : RegressionSample → ℝ, Measurable W ∧
      W ∘ regressionBaseSample μ G b H s =ᵐ[μ]
        isonormalSample μ G b (regressionMeanVector H hs i) := by
  obtain ⟨W,hW,hRead⟩ := regression_frame_fixed_Borel μ G b (regressionCoefficients H hs i)
  refine ⟨W,hW,?_⟩
  exact hRead (regressionFrame H hs) (regressionVector H s) (regressionFrame_single H hs)

theorem actual_slowEndpoint_conditional_representation (H : PositiveHurst) {s : ℝ}
    (hs : 0 < s) (hN : ‖endpointCross H s‖ < 1/8) :
    ∃ W : Bool → RegressionSample → ℝ, (∀ i, Measurable (W i)) ∧
      (∀ i, W i ∘ regressionBaseSample μ G b H s =ᵐ[μ]
        isonormalSample μ G b (regressionMeanVector H hs i)) ∧
      ∀ᵐ ω ∂μ, ∀ i, isonormalSample μ G b (aggregateU H i s) ω =
        W i (regressionBaseSample μ G b H s ω) +
          Real.sqrt (1-regressionMeanVariance H hs i) * regressionInnovationSample μ G b H hs ω i := by
  choose W hW hPull using regressionMean_measurable_readback μ G b H hs
  refine ⟨W,hW,hPull,?_⟩
  have ha (i : Bool) :
      isonormalSample μ G b (aggregateU H i s) =ᵐ[μ]
        (fun ω ↦ isonormalSample μ G b (regressionMeanVector H hs i) ω +
          Real.sqrt (1-regressionMeanVariance H hs i) * regressionInnovationSample μ G b H hs ω i) := by
    let a := regressionMeanVector H hs i
    let d := regressionInnovationUnit H hs i
    let c := Real.sqrt (1-regressionMeanVariance H hs i)
    have he : aggregateU H i s = a + c • d := regressionInnovationUnit_repr H hs hN i
    exact (EventuallyEq.of_eq (congrArg (fun v : WhiteChannels ↦ isonormalSample μ G b v) he)).trans
      (ae_white_add_smul μ G b a d c)
  filter_upwards [ae_all_iff.mpr ha,ae_all_iff.mpr hPull] with ω h1 h2 i
  simp only [Function.comp_apply] at h2
  exact (h1 i).trans (congrArg (fun x : ℝ ↦ x +
    Real.sqrt (1-regressionMeanVariance H hs i) * regressionInnovationSample μ G b H hs ω i)
    (h2 i).symm)

#print axioms regressionMean_measurable_readback
#print axioms actual_slowEndpoint_conditional_representation

end PositiveHurstFBM
