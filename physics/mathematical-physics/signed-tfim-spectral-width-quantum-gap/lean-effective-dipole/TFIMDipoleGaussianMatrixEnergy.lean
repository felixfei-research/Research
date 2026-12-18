import TFIMDipoleGaussianUniformEnergy

namespace SignedTFIM
open MeasureTheory Set Metric
open scoped RealInnerProductSpace
theorem gaussSmearField_l2 {ι : Type*} [Fintype ι] (r : ℝ) (c v : ι → GaussianE)
    (hdis : Pairwise fun i j => Disjoint (closedBall (c i) r) (closedBall (c j) r)) :
    ∃ h : MemLp (gaussSmearField c v r) 2 volume,
      ‖h.toLp _‖^2 ≤ (volume : Measure GaussianE).real (closedBall 0 r)*∑ i,‖v i‖^2 := by
  classical
  let B (i : ι) := closedBall (c i) r
  let p (i : ι) (x : GaussianE) := (B i).indicator (fun _ => (1 : ℝ)) x
  have hm (i : ι) : MeasurableSet (B i) := isClosed_closedBall.measurableSet
  have hp (i : ι) : Integrable (p i) := by
    dsimp only [p]
    rw [integrable_indicator_iff (hm i)]
    exact integrableOn_const measure_closedBall_lt_top.ne
  have hM (i : ι) : (∫ x, p i x) = (volume : Measure GaussianE).real (closedBall 0 r) := by
    rw [show p i = (B i).indicator (fun _ => (1 : ℝ)) by rfl,
      integral_indicator (hm i), setIntegral_const, smul_eq_mul, mul_one]
    simp only [B, measureReal_def, Measure.addHaar_closedBall_center]
  have h1 (x : GaussianE) : ∑ i, p i x ≤ 1 := by
    by_cases hx : ∃ i, x ∈ B i
    · obtain ⟨i,hi⟩ := hx
      rw [Finset.sum_eq_single i]
      · simp [p,hi]
      · intro j hj hji
        have hnj : x ∉ B j := fun hn => Set.disjoint_left.mp (hdis hji) hn hi
        simp [p,hnj]
      · simp
    · have hz (i : ι) : p i x = 0 := by
        have hi : x ∉ B i := fun h => hx ⟨i,h⟩
        simp [p, hi]
      simp [hz]
  have hP (x : GaussianE) (i : ι) : 0 ≤ p i x := indicator_nonneg (fun _ _ => zero_le_one) _
  obtain ⟨h,hb⟩ := gaussSmear_weighted_L2_integral volume p v _ hp hP h1 hM
  have he : (fun x => ∑ i, p i x • v i) = gaussSmearField c v r := by
    funext x
    unfold gaussSmearField
    apply Finset.sum_congr rfl
    intro i _
    by_cases hx : x ∈ B i <;> simp [p, Set.indicator, ← show B i = closedBall (c i) r from rfl, hx]
  rw [he] at h
  simp_rw [congr_fun he] at hb
  refine ⟨h,?_⟩
  rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]
  refine (le_of_eq ?_).trans hb
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with x hx
  exact congrArg (fun z : GaussianE => ‖z‖^2) hx
#print axioms gaussSmearField_l2
end SignedTFIM
namespace SignedTFIM
open MeasureTheory Set Metric
open scoped RealInnerProductSpace
noncomputable def gaussSmearMatrix {ι : Type*} (a b r : ℝ) (c v : ι → GaussianE) :
    Matrix ι ι ℝ :=
  fun i j => ∫ x in closedBall (c i) r, gaussBallPotentialD a b (c j) (v j) x (v i) r

theorem gaussBallPotentialD_scale (a b r s t : ℝ) (c v x w : GaussianE) :
    gaussBallPotentialD a b c (s • v) x (t • w) r =
      (s*t) * gaussBallPotentialD a b c v x w r := by
  unfold gaussBallPotentialD
  rw [← integral_const_mul]
  congr 1
  funext p
  simp only [gaussDD, real_inner_smul_left, real_inner_smul_right]
  ring

theorem gaussBallPotentialD_continuous (a b r : ℝ) (c u v : GaussianE) :
    Continuous (fun x => gaussBallPotentialD a b c u x v r) := by
  let μ := ((volume : Measure ℝ).prod (volume : Measure GaussianE)).restrict
    (Ioc a b ×ˢ closedBall c r)
  have hμ : μ.restrict (Icc a b ×ˢ closedBall c r) = μ := by
    dsimp only [μ]
    rw [Measure.restrict_restrict (measurableSet_Icc.prod isClosed_closedBall.measurableSet),
      inter_eq_right.mpr]
    exact fun p hp => ⟨⟨hp.1.1.le,hp.1.2⟩,hp.2⟩
  let f (x : GaussianE) (p : ℝ × GaussianE) : ℝ := gaussDD p.1 (x-p.2) u v
  have C : Continuous (fun p : GaussianE × (ℝ × GaussianE) => f p.1 p.2) := by
    unfold f gaussDD gaussK
    fun_prop
  have hi : μ (Icc a b ×ˢ closedBall c r) ≠ ⊤ := by
    dsimp only [μ]
    refine ne_of_lt (lt_of_le_of_lt (Measure.restrict_le_self _) ?_)
    exact (isCompact_Icc.prod (isCompact_closedBall c r)).measure_lt_top
  simpa only [hμ, f, μ, gaussBallPotentialD] using
    gaussianCompact_continuous μ (Icc a b ×ˢ closedBall c r)
      (isCompact_Icc.prod (isCompact_closedBall c r))
      (measurableSet_Icc.prod isClosed_closedBall.measurableSet) hi f C

theorem gaussSmearMatrix_apply_quad {ι : Type*} [Fintype ι]
    (a b r : ℝ) (c v : ι → GaussianE) (z : ι → ℝ) :
    dotProduct z (Matrix.mulVec (gaussSmearMatrix a b r c v) z) =
      ∑ i, ∫ x in closedBall (c i) r,
        gaussSmearPotentialD a b r c (fun j => z j • v j) x (z i • v i) := by
  classical
  unfold dotProduct Matrix.mulVec
  apply Finset.sum_congr rfl
  intro i _
  unfold gaussSmearPotentialD
  rw [integral_finset_sum]
  · simp only [dotProduct, Finset.mul_sum, gaussBallPotentialD_scale, integral_const_mul, gaussSmearMatrix]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · intro j _
    exact ((gaussBallPotentialD_continuous a b r (c j) (z j • v j) (z i • v i)).continuousOn.integrableOn_compact (isCompact_closedBall (c i) r))
#print axioms gaussSmearMatrix_apply_quad
end SignedTFIM
namespace SignedTFIM
open MeasureTheory Set Metric
open scoped RealInnerProductSpace
theorem gaussSmear_matrix_uniform_quad {ι : Type*} [Fintype ι]
    (a b r : ℝ) (ha : 0<a) (hab : a≤b) (c v : ι → GaussianE) (z : ι → ℝ)
    (hdis : Pairwise fun i j => Disjoint (closedBall (c i) r) (closedBall (c j) r)) :
    |dotProduct z (Matrix.mulVec (gaussSmearMatrix a b r c v) z)| ≤
      4*gaussNormalization*(volume : Measure GaussianE).real (closedBall 0 r)*
        (∑ i, z i ^2 * ‖v i‖^2) := by
  classical
  let w i := z i • v i
  let u := gaussSmearPotential a b r c w
  let F := gaussSmearField c w r
  let G := dipoleWeakGradient u
  let Q := (volume : Measure GaussianE).real (closedBall 0 r)*∑ i,‖w i‖^2
  have hG : MemLp G 2 volume := gaussSmearGradient_memLp a b r ha hab c w
  obtain ⟨hF,hFn⟩ := gaussSmearField_l2 r c w hdis
  change MemLp F 2 volume at hF
  have hGbound : ‖hG.toLp _‖ ≤ 4*gaussNormalization*Real.sqrt Q :=
    gaussSmearPoissonEnergy_uniform a b r ha hab c w hdis
  have hQ : 0 ≤ Q := mul_nonneg measureReal_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hFbound : ‖hF.toLp _‖ ≤ Real.sqrt Q := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg Q)).mp
    rw [Real.sq_sqrt hQ]
    exact hFn
  have hEq (x : GaussianE) (i : ι) : ⟪G x, w i⟫ =
      gaussSmearPotentialD a b r c w x (w i) := by
    change ⟪(InnerProductSpace.toDual ℝ GaussianE).symm (fderiv ℝ u x), w i⟫ = _
    rw [InnerProductSpace.toDual_symm_apply]
    exact gaussSmearPotential_fderiv_apply a b r c w x (w i)
  have hInt (i : ι) : IntegrableOn (fun x => ⟪G x, w i⟫) (closedBall (c i) r) := by
    simp only [hEq, gaussSmearPotentialD]
    apply integrable_finset_sum
    intro j _
    exact (gaussBallPotentialD_continuous a b r (c j) (w j) (w i)).continuousOn.integrableOn_compact
      (isCompact_closedBall (c i) r)
  have hInd (x : GaussianE) :
      ⟪G x,F x⟫ = ∑ i, (closedBall (c i) r).indicator (fun y => ⟪G y,w i⟫) x := by
    unfold F gaussSmearField
    rw [inner_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : x ∈ closedBall (c i) r <;> simp [hi]
  have hquad : dotProduct z (Matrix.mulVec (gaussSmearMatrix a b r c v) z) = 
      ⟪hG.toLp G,hF.toLp F⟫ := by
    rw [gaussSmearMatrix_apply_quad, MeasureTheory.L2.inner_def]
    calc
      _ = ∫ x, ⟪G x,F x⟫ := by
        simp_rw [hInd]
        rw [integral_finset_sum _ (fun i _ => (integrable_indicator_iff isClosed_closedBall.measurableSet).2 (hInt i))]
        simp_rw [integral_indicator isClosed_closedBall.measurableSet, hEq]
        rfl
      _ = _ := integral_congr_ae (by
        filter_upwards [hG.coeFn_toLp,hF.coeFn_toLp] with x hx hy
        rw [hx,hy])
  rw [hquad]
  calc
    _ ≤ ‖hG.toLp G‖ * ‖hF.toLp F‖ := abs_real_inner_le_norm _ _
    _ ≤ (4*gaussNormalization*Real.sqrt Q)*Real.sqrt Q :=
      mul_le_mul hGbound hFbound (norm_nonneg _) (by have := gaussNormalization_pos; positivity)
    _ = _ := by
      rw [mul_assoc (4*gaussNormalization) _ _, ← sq, Real.sq_sqrt hQ]
      simp only [Q,w,norm_smul,Real.norm_eq_abs, mul_pow, sq_abs]
      ring
#print axioms gaussSmear_matrix_uniform_quad
end SignedTFIM
