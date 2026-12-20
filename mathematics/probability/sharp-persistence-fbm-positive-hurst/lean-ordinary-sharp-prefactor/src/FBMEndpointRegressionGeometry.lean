import FBMEndpointRegression
import FBMOrthonormalGaussian

/-!
Actual triangular endpoint regression for both slow aggregate coordinates.
The basis is the old slow heads together with both infinite lists of fast
endpoint pairs in their backward-innovation coordinates. Its frame is built
from the actual white-noise vectors. A Hilbert adjoint then constructs the
conditional mean, the residual is genuinely orthogonal, and the two
standardized slow residuals complete the independent Gaussian family.
-/

noncomputable section
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

abbrev RegressionIndex := LatentCoordinate ⊕ Channel
abbrev RegressionCoeff := lp (fun _ : RegressionIndex ↦ ℝ) 2

def regressionVector (H : PositiveHurst) (s : ℝ) : RegressionIndex → WhiteChannels
  | .inl (.inl i) => aggregateU H i 0
  | .inl (.inr k) => aggregateFast H k.1 k.2 s
  | .inr k => fastBackwardUnit H s k

theorem regressionVector_orthonormal (H : PositiveHurst) {s : ℝ} (hs : 0 < s) :
    Orthonormal ℝ (regressionVector H s) := by
  rw [orthonormal_iff_ite]
  intro a b
  rcases a with (i|k)|k <;> rcases b with (j|l)|l
  · simpa only [regressionVector,latentVector,Sum.inl.injEq] using
      (orthonormal_iff_ite.1 (latent_orthonormal H 0)) (.inl i) (.inl j)
  · simp only [regressionVector,Sum.inl.injEq,Sum.inl_ne_inr,if_false]
    exact aggregateU_fast_zero_later H i l.1 l.2 hs.le
  · simp only [regressionVector,Sum.inl_ne_inr,if_false]
    exact fastBackwardUnit_orthogonal_oldSlow H hs.le l i
  · simp only [regressionVector,Sum.inl.injEq,Sum.inr_ne_inl,if_false]
    rw [real_inner_comm]
    exact aggregateU_fast_zero_later H j k.1 k.2 hs.le
  · rcases k with ⟨i,n⟩
    rcases l with ⟨j,m⟩
    simpa only [regressionVector,latentVector,Sum.inl.injEq,Sum.inr.injEq] using
      (orthonormal_iff_ite.1 (latent_orthonormal H s)) (.inr (i,n)) (.inr (j,m))
  · simp only [regressionVector,Sum.inl_ne_inr,if_false]
    rw [real_inner_comm]
    exact fastBackwardUnit_orthogonal_newFast H hs.le l k
  · simp only [regressionVector,Sum.inr_ne_inl,if_false]
    rw [real_inner_comm]
    exact fastBackwardUnit_orthogonal_oldSlow H hs.le k j
  · simp only [regressionVector,Sum.inr_ne_inl,if_false]
    exact fastBackwardUnit_orthogonal_newFast H hs.le k l
  · simpa only [regressionVector,Sum.inr.injEq] using
      (orthonormal_iff_ite.1 (fastBackwardUnit_orthonormal H hs)) k l

def regressionFrame (H : PositiveHurst) {s : ℝ} (hs : 0 < s) :
    RegressionCoeff →ₗᵢ[ℝ] WhiteChannels :=
  (regressionVector_orthonormal H hs).orthogonalFamily.linearIsometry

@[simp] theorem regressionFrame_single (H : PositiveHurst) {s : ℝ}
    (hs : 0 < s) (j : RegressionIndex) :
    regressionFrame H hs (lp.single 2 j (1 : ℝ)) = regressionVector H s j := by
  simp [regressionFrame, LinearIsometry.toSpanSingleton]

def regressionCoefficients (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    (i : Bool) : RegressionCoeff :=
  (regressionFrame H hs).toContinuousLinearMap.adjoint (aggregateU H i s)

def regressionMeanVector (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    (i : Bool) : WhiteChannels :=
  regressionFrame H hs (regressionCoefficients H hs i)

def regressionInnovation (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    (i : Bool) : WhiteChannels :=
  aggregateU H i s - regressionMeanVector H hs i

theorem regressionCoefficients_at (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    (i : Bool) (j : RegressionIndex) :
    regressionCoefficients H hs i j =
      ⟪regressionVector H s j, aggregateU H i s⟫_ℝ := by
  calc
    _ = ⟪lp.single 2 j (1 : ℝ),regressionCoefficients H hs i⟫_ℝ := by rw [lp.inner_single_left]; simp
    _ = _ := by
      rw [regressionCoefficients,ContinuousLinearMap.adjoint_inner_right]
      simp

theorem regressionCoefficients_old (H : PositiveHurst) {s : ℝ} (hs : 0 < s) (i j : Bool) :
    regressionCoefficients H hs i (.inl (.inl j)) =
      if j = i then oldSlowProjectionCoeff H s i else 0 := by
  rw [regressionCoefficients_at]
  change ⟪aggregateU H j 0,aggregateU H i s⟫_ℝ = _
  rw [aggregateU_cov H j i hs.le,sub_zero]
  by_cases h : j = i
  · subst j; rfl
  · simp [h]

theorem regressionCoefficients_newFast (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    (i : Bool) (k : Channel) :
    regressionCoefficients H hs i (.inl (.inr k)) = 0 := by
  rw [regressionCoefficients_at]
  change ⟪aggregateFast H k.1 k.2 s,aggregateU H i s⟫_ℝ = 0
  rw [real_inner_comm]
  exact aggregateU_fast_zero_later H i k.1 k.2 le_rfl

theorem regressionCoefficients_backward (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    (i : Bool) (k : Channel) :
    regressionCoefficients H hs i (.inr k) =
      if k.1 = i then slowRegressionCoeff H s i k.2 else 0 := by
  rw [regressionCoefficients_at]
  exact fastBackwardUnit_newSlow_cov H hs.le k i

def regressionSide : RegressionIndex → Bool
  | .inl (.inl i) => i
  | .inl (.inr k) => k.1
  | .inr k => k.1

theorem regressionCoefficients_eq_zero_of_other (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    (i : Bool) (k : RegressionIndex) (hk : regressionSide k ≠ i) :
    regressionCoefficients H hs i k = 0 := by
  rcases k with (j|j)|j
  · exact (regressionCoefficients_old H hs i j).trans (if_neg hk)
  · exact regressionCoefficients_newFast H hs i j
  · exact (regressionCoefficients_backward H hs i j).trans (if_neg hk)

theorem regressionMean_orthogonal_other (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    {i j : Bool} (hij : i ≠ j) :
    ⟪regressionMeanVector H hs i,regressionMeanVector H hs j⟫_ℝ = 0 := by
  rw [regressionMeanVector,regressionMeanVector,(regressionFrame H hs).inner_map_map,lp.inner_eq_tsum]
  have hz (k : RegressionIndex) :
      ⟪regressionCoefficients H hs i k,regressionCoefficients H hs j k⟫_ℝ = 0 := by
    by_cases hki : regressionSide k = i
    · rw [regressionCoefficients_eq_zero_of_other H hs j k (hki.trans_ne hij),inner_zero_right]
    · rw [regressionCoefficients_eq_zero_of_other H hs i k hki,inner_zero_left]
  simp_rw [hz]
  exact tsum_zero

theorem regressionInnovation_orthogonal_frame (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    (i : Bool) (q : RegressionCoeff) :
    ⟪regressionFrame H hs q, regressionInnovation H hs i⟫_ℝ = 0 := by
  rw [regressionInnovation,inner_sub_right,regressionMeanVector,(regressionFrame H hs).inner_map_map,
    regressionCoefficients,ContinuousLinearMap.adjoint_inner_right]
  exact sub_self _

theorem regressionInnovation_orthogonal_base (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    (i : Bool) (k : RegressionIndex) :
    ⟪regressionVector H s k, regressionInnovation H hs i⟫_ℝ = 0 := by
  rw [← regressionFrame_single H hs k,regressionInnovation_orthogonal_frame H hs]

theorem regressionInnovation_inner (H : PositiveHurst) {s : ℝ} (hs : 0 < s) (i j : Bool) :
    ⟪regressionInnovation H hs i,regressionInnovation H hs j⟫_ℝ =
      ⟪aggregateU H i s,aggregateU H j s⟫_ℝ -
        ⟪regressionMeanVector H hs i,regressionMeanVector H hs j⟫_ℝ := by
  have he (j : Bool) :
      aggregateU H j s = regressionInnovation H hs j + regressionMeanVector H hs j := by
    simp [regressionInnovation]
  have h₁ : ⟪regressionMeanVector H hs i,regressionInnovation H hs j⟫_ℝ = 0 :=
    regressionInnovation_orthogonal_frame H hs j _
  have h₂ : ⟪regressionInnovation H hs i,regressionMeanVector H hs j⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact regressionInnovation_orthogonal_frame H hs i _
  rw [he i,he j]
  simp only [inner_add_left,inner_add_right,h₁,h₂,add_zero,zero_add,add_sub_cancel_right]

theorem regressionMean_norm_sq (H : PositiveHurst) {s : ℝ} (hs : 0 < s) (i : Bool) :
    ‖regressionMeanVector H hs i‖^2 =
      oldSlowProjectionCoeff H s i ^ 2 + ∑' n, (slowRegressionCoeff H s i n)^2 := by
  let q := regressionCoefficients H hs i
  have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  have hsum : HasSum (fun j ↦ (q j)^2) (‖q‖^2) := by
    simpa only [h2,Real.rpow_two,Real.norm_eq_abs,sq_abs] using
      lp.hasSum_norm (show 0 < (2 : ℝ≥0∞).toReal by norm_num) q
  have hA : HasSum (fun j : Bool ↦ (q (.inl (.inl j)))^2)
      (oldSlowProjectionCoeff H s i ^ 2) := by
    have he (j : Bool) : (q (.inl (.inl j)))^2 =
        if j = i then oldSlowProjectionCoeff H s i ^ 2 else 0 := by
      rw [show q (.inl (.inl j)) = regressionCoefficients H hs i (.inl (.inl j)) from rfl,
        regressionCoefficients_old H hs]
      split_ifs <;> simp
    simp_rw [he]
    exact hasSum_ite_eq i _
  have hB : HasSum (fun k : Channel ↦ (q (.inl (.inr k)))^2) 0 := by
    simpa only [q,regressionCoefficients_newFast,zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using
      (hasSum_zero : HasSum (fun _ : Channel ↦ (0 : ℝ)) 0)
  have hAB : HasSum (fun a : LatentCoordinate ↦ (q (.inl a))^2)
      (oldSlowProjectionCoeff H s i ^ 2) := by
    simpa only [add_zero] using (HasSum.sum (f := fun a : LatentCoordinate ↦ (q (.inl a))^2) hA hB)
  let f : Channel → ℝ := fun k ↦ (q (.inr k))^2
  have hrow (j : Bool) : (fun n ↦ f (j,n)) =
      if j = i then (fun n ↦ (slowRegressionCoeff H s i n)^2) else (fun _ ↦ 0) := by
    funext n
    by_cases h : j = i <;> simp [f,q,regressionCoefficients_backward H hs,h]
  have hF : Summable f := (summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).2
    ⟨fun j ↦ by rw [hrow]; split_ifs; exacts [slowRegressionCoeff_sq_summable H hs i,summable_zero],
      summable_of_finite_support (Set.toFinite _)⟩
  have hFsum : HasSum f (∑' n, (slowRegressionCoeff H s i n)^2) := by
    convert hF.hasSum using 1
    rw [hF.tsum_prod]
    symm
    change (∑' j : Bool, ∑' n, f (j,n)) = _
    cases i <;> simp [tsum_fintype,Fintype.univ_bool,hrow]
  rw [regressionMeanVector,LinearIsometry.norm_map]
  exact hsum.unique (HasSum.sum (f := fun j ↦ (q j)^2) hAB hFsum)

def regressionMeanVariance (H : PositiveHurst) {s : ℝ} (hs : 0 < s) (i : Bool) : ℝ :=
  ‖regressionMeanVector H hs i‖^2

theorem regressionMeanVariance_lt_one_ninth (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    (hN : ‖endpointCross H s‖ < 1/8) (i : Bool) :
    regressionMeanVariance H hs i < 1/9 := by
  rw [regressionMeanVariance,regressionMean_norm_sq H hs]
  exact slowRegression_variance_lt_one_ninth H hs hN i

theorem regressionInnovationVariance (H : PositiveHurst) {s : ℝ} (hs : 0 < s) (i : Bool) :
    ‖regressionInnovation H hs i‖^2 = 1-regressionMeanVariance H hs i := by
  rw [← real_inner_self_eq_norm_sq,regressionInnovation_inner,regressionMeanVariance]
  have hU : ⟪aggregateU H i s,aggregateU H i s⟫_ℝ = 1 := by simp [aggregateU_cov]
  rw [hU,real_inner_self_eq_norm_sq]

def regressionInnovationUnit (H : PositiveHurst) {s : ℝ} (hs : 0 < s) (i : Bool) :
    WhiteChannels :=
  (Real.sqrt (1-regressionMeanVariance H hs i))⁻¹ • regressionInnovation H hs i

theorem regressionInnovationUnit_repr (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    (hN : ‖endpointCross H s‖ < 1/8) (i : Bool) :
    aggregateU H i s =
      regressionMeanVector H hs i +
        Real.sqrt (1-regressionMeanVariance H hs i) • regressionInnovationUnit H hs i := by
  have hp : 0 < 1-regressionMeanVariance H hs i := by
    linarith [regressionMeanVariance_lt_one_ninth H hs hN i]
  have hroot := (Real.sqrt_pos.2 hp).ne'
  rw [regressionInnovationUnit,smul_smul,mul_inv_cancel₀ hroot,one_smul,regressionInnovation]
  abel

def fullRegressionVector (H : PositiveHurst) {s : ℝ} (hs : 0 < s) :
    RegressionIndex ⊕ Bool → WhiteChannels :=
  Sum.elim (regressionVector H s) (regressionInnovationUnit H hs)

theorem fullRegressionVector_orthonormal (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    (hN : ‖endpointCross H s‖ < 1/8) :
    Orthonormal ℝ (fullRegressionVector H hs) := by
  rw [orthonormal_iff_ite]
  intro a b
  rcases a with k|i <;> rcases b with l|j
  · simpa only [fullRegressionVector,Sum.elim_inl,Sum.inl.injEq] using
      (orthonormal_iff_ite.1 (regressionVector_orthonormal H hs)) k l
  · simp [fullRegressionVector,regressionInnovationUnit,real_inner_smul_right,
      regressionInnovation_orthogonal_base H hs]
  · rw [real_inner_comm]
    simp [fullRegressionVector,regressionInnovationUnit,real_inner_smul_right,
      regressionInnovation_orthogonal_base H hs]
  · simp only [fullRegressionVector,Sum.elim_inr,Sum.inr.injEq,regressionInnovationUnit,
      real_inner_smul_right,real_inner_smul_left,regressionInnovation_inner]
    by_cases h : i = j
    · subst j
      rw [if_pos rfl]
      have hU : ⟪aggregateU H i s,aggregateU H i s⟫_ℝ = 1 := by simp [aggregateU_cov]
      have hv : 0 < 1-regressionMeanVariance H hs i := by
        linarith [regressionMeanVariance_lt_one_ninth H hs hN i]
      rw [hU,real_inner_self_eq_norm_sq,← regressionMeanVariance,← mul_assoc,← pow_two,inv_pow,
        Real.sq_sqrt hv.le,inv_mul_cancel₀ hv.ne']
    · rw [if_neg h,aggregateU_cov H i j (le_refl s),if_neg h,regressionMean_orthogonal_other H hs h,
        sub_zero,mul_zero,mul_zero]

variable {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)
variable [IsCountablyGenerated (atTop : Filter (Finset I))]

/-- Independence includes the entire countably infinite normalized fast/old
state, not only any selected pair of slow innovations. -/
theorem actual_slowInnovations_independent_all_endpoints (H : PositiveHurst) {s : ℝ}
    (hs : 0 < s) (hN : ‖endpointCross H s‖ < 1/8) :
    iIndepFun (fun j ↦ isonormalSample μ G b (fullRegressionVector H hs j)) μ :=
  isonormal_orthonormal_iIndep μ G b (fullRegressionVector_orthonormal H hs hN)

#print axioms regressionMean_norm_sq
#print axioms regressionInnovationUnit_repr
#print axioms actual_slowInnovations_independent_all_endpoints

end PositiveHurstFBM
