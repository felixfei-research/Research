import TFIMVectorCutoffGeometry
namespace SignedTFIM
open MeasureTheory Filter
open scoped Topology InnerProductSpace
variable {E I J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype I] [Fintype J]

noncomputable def schrodingerGroundPotential (b : I → E) (V : E → ℝ) (x : E) :=
  ∑ i, ((dirD (b i) V x)^2/4 - dirD (b i) (dirD (b i) V) x/2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem schrodingerGroundPotential_continuous (b : I → E) (V : E → ℝ) (hV : ContDiff ℝ 2 V) :
    Continuous (schrodingerGroundPotential b V) := by
  unfold schrodingerGroundPotential
  apply continuous_finset_sum
  intro i _
  have h₁ : ContDiff ℝ 1 (dirD (b i) V) := dirD_contDiff (b i) V hV (by norm_num)
  have h₂ : Continuous (dirD (b i) (dirD (b i) V)) :=
    (dirD_contDiff _ _ h₁ (m := 0) (by norm_num)).continuous
  exact (h₁.continuous.pow 2 |>.div_const _).sub (h₂.div_const _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem negCoordinateLap_continuous (b : I → E) (z : E → ℝ) (hz : ContDiff ℝ 2 z) :
    Continuous (negCoordinateLap b z) := by
  unfold negCoordinateLap
  exact continuous_finset_sum _ (fun i _ =>
    (dirD_contDiff _ _ (dirD_contDiff (b i) z hz (m := 1) (by norm_num))
      (m := 0) (by norm_num)).continuous.neg)

theorem scalar_groundState_smooth_form_nonneg
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ] [μ.IsAddHaarMeasure]
    (b : I → E) (V z : E → ℝ) (hV : ContDiff ℝ 2 V)
    (hz : ContDiff ℝ 2 z) (hc : HasCompactSupport z) :
    0 ≤ (∑ i, ∫ x, (dirD (b i) z x)^2 ∂μ) +
      ∫ x, (z x)^2*schrodingerGroundPotential b V x ∂μ := by
  let W := gibbsUnweight V
  let f := W*z
  have hf : ContDiff ℝ 2 f := (gibbsUnweight_contDiff V hV).mul hz
  have hfc : HasCompactSupport f := hc.mul_left
  have hid := gibbsGenerator_energy_compact μ b V f f (hV.of_le (by norm_num))
    (hf.of_le (by norm_num)) hf hfc
  have hpos : 0 ≤ ∫ x, f x*gibbsGenerator b V f x*gibbsWeight V x ∂μ := by
    rw [hid]
    exact Finset.sum_nonneg (fun i _ => integral_nonneg (fun x =>
      mul_nonneg (mul_self_nonneg _) (Real.exp_nonneg _)))
  have hConj (x : E) : gibbsGenerator b V f x =
      W x*(negCoordinateLap b z x + schrodingerGroundPotential b V x*z x) := by
    rw [show f=W*z from rfl,gibbsGenerator_conjugation b V z hV hz x]
    unfold negCoordinateLap schrodingerGroundPotential
    rw [Finset.sum_add_distrib,Finset.sum_mul]
  have hW (x : E) : W x ^ 2 * gibbsWeight V x = 1 := by
    unfold W gibbsUnweight gibbsWeight
    rw [pow_two,← Real.exp_add,← Real.exp_add,show V x/2+V x/2 + -V x = 0 by ring,Real.exp_zero]
  have hEq : (fun x => f x*gibbsGenerator b V f x*gibbsWeight V x) =
      fun x => z x*negCoordinateLap b z x + (z x)^2*schrodingerGroundPotential b V x := by
    funext x
    rw [hConj]
    calc
      _ = (W x^2*gibbsWeight V x)*(z x*negCoordinateLap b z x + (z x)^2*schrodingerGroundPotential b V x) := by
        simp only [f,Pi.mul_apply]
        ring
      _ = _ := by rw [hW,one_mul]
  have iL : Integrable (fun x => z x*negCoordinateLap b z x) μ :=
    (hz.continuous.mul (negCoordinateLap_continuous b z hz)).integrable_of_hasCompactSupport hc.mul_right
  have iP : Integrable (fun x => (z x)^2*schrodingerGroundPotential b V x) μ :=
    ((hz.continuous.pow 2).mul (schrodingerGroundPotential_continuous b V hV)).integrable_of_hasCompactSupport
      (by simp only [pow_two]; exact hc.mul_right.mul_right)
  have hL := gibbsGenerator_energy_compact μ b (fun _ : E => 0) z z
    contDiff_const (hz.of_le (by norm_num)) hz hc
  have zeroD (v x : E) : dirD v (fun _ : E => 0) x = 0 := by simp [dirD]
  simp only [gibbsGenerator,zeroD,zero_mul,zero_sub,gibbsWeight,neg_zero,Real.exp_zero,mul_one] at hL
  rw [hEq,integral_add iL iP] at hpos
  simpa only [pow_two] using hpos.trans_eq (congrArg (fun y => y + ∫ x, (z x)^2*schrodingerGroundPotential b V x ∂μ) hL)

#print axioms scalar_groundState_smooth_form_nonneg

noncomputable def schrodingerMatrix (b : I → E) (V : E → ℝ)
    [DecidableEq J] (A : J → J → E → ℝ) (i j : J) (x : E) :
    ℝ := A i j x + if i=j then schrodingerGroundPotential b V x else 0

theorem schrodinger_matrix_form_coercive
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ] [μ.IsAddHaarMeasure]
    (b : I → E) (V : E → ℝ) (hV : ContDiff ℝ 2 V) [DecidableEq J]
    (A : J → J → E → ℝ) (hA : ∀ i j, Continuous (A i j)) (κ : ℝ)
    (hκ : ∀ x (v : J → ℝ), κ*(∑ i, (v i)^2) ≤ ∑ i, ∑ j, v i*(A i j x*v j))
    (z : J → E → ℝ) (hz : ∀ i, ContDiff ℝ 2 (z i)) (hc : ∀ i, HasCompactSupport (z i)) :
    κ * (∑ i, ∫ x, (z i x)^2 ∂μ) ≤
      (∑ i, ∑ k, ∫ x, (dirD (b k) (z i) x)^2 ∂μ) +
        ∑ i, ∑ j, ∫ x, z i x*(schrodingerMatrix b V A i j x*z j x) ∂μ := by
  let Q := schrodingerGroundPotential b V
  have hQ := schrodingerGroundPotential_continuous b V hV
  have iZ (i : J) : Integrable (fun x => (z i x)^2) μ :=
    ((hz i).continuous.pow 2).integrable_of_hasCompactSupport (by
      simp only [pow_two]; exact (hc i).mul_right)
  have iA (i j : J) : Integrable (fun x => z i x*(A i j x*z j x)) μ :=
    ((hz i).continuous.mul ((hA i j).mul (hz j).continuous)).integrable_of_hasCompactSupport (hc i).mul_right
  have iQ (i : J) : Integrable (fun x => (z i x)^2*Q x) μ :=
    (((hz i).continuous.pow 2).mul hQ).integrable_of_hasCompactSupport (by
      simp only [pow_two]; exact (hc i).mul_right.mul_right)
  have hPoint : κ * (∑ i, ∫ x, (z i x)^2 ∂μ) ≤
      ∑ i, ∑ j, ∫ x, z i x*(A i j x*z j x) ∂μ := by
    rw [← integral_finset_sum _ (fun i _ => iZ i), ← integral_const_mul]
    have hInner (i : J) : (∑ j, ∫ x, z i x*(A i j x*z j x) ∂μ) =
        ∫ x, ∑ j, z i x*(A i j x*z j x) ∂μ :=
      (integral_finset_sum _ (fun j _ => iA i j)).symm
    simp_rw [hInner]
    rw [← integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => iA i j))]
    exact integral_mono ((integrable_finset_sum _ (fun i _ => iZ i)).const_mul _)
      (integrable_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => iA i j)))
      (fun x => hκ x (fun i => z i x))
  have hMat (i : J) : (∑ j, ∫ x, z i x*(schrodingerMatrix b V A i j x*z j x) ∂μ) =
      (∑ j, ∫ x, z i x*(A i j x*z j x) ∂μ) + ∫ x, (z i x)^2*Q x ∂μ := by
    have hE (j : J) : (∫ x, z i x*(schrodingerMatrix b V A i j x*z j x) ∂μ) =
        (∫ x, z i x*(A i j x*z j x) ∂μ) + if i=j then (∫ x, (z i x)^2*Q x ∂μ) else 0 := by
      by_cases h : i=j
      · subst j
        simp only [if_true]
        rw [← integral_add (iA i i) (iQ i)]
        apply integral_congr_ae
        filter_upwards with x
        simp only [schrodingerMatrix,if_true,Q]
        ring
      · simp [schrodingerMatrix,h]
    simp_rw [hE]
    rw [Finset.sum_add_distrib,Finset.sum_ite_eq]
    simp
  simp_rw [hMat]
  rw [Finset.sum_add_distrib]
  have hPos : 0 ≤ (∑ i, ∑ k, ∫ x, (dirD (b k) (z i) x)^2 ∂μ) +
      ∑ i, ∫ x, (z i x)^2 * Q x ∂μ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_nonneg (fun i _ => scalar_groundState_smooth_form_nonneg μ b V (z i) hV (hz i) (hc i))
  linarith

#print axioms schrodinger_matrix_form_coercive

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem schrodingerGroundPotential_C1 (b : I → E) (V : E → ℝ) (hV : ContDiff ℝ 3 V) :
    ContDiff ℝ 1 (schrodingerGroundPotential b V) := by
  unfold schrodingerGroundPotential
  refine ContDiff.sum (fun i _ => ?_)
  have h₁ : ContDiff ℝ 2 (dirD (b i) V) := dirD_contDiff _ _ hV (by norm_num)
  have h₂ : ContDiff ℝ 1 (dirD (b i) (dirD (b i) V)) := dirD_contDiff _ _ h₁ (by norm_num)
  exact (((h₁.of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)).pow 2).div_const _).sub (h₂.div_const _)

noncomputable def gibbsWeightRoot (V : E → ℝ) (x : E) : ℝ := Real.exp (-V x/2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem gibbsRoot_mul_unweight (V : E → ℝ) (x : E) :
    gibbsWeightRoot V x*gibbsUnweight V x = 1 := by
  rw [gibbsWeightRoot,gibbsUnweight,← Real.exp_add,show -V x/2 + V x/2 = 0 by ring,Real.exp_zero]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem gibbsRoot_sq_integrable (μ : Measure E) (V u : E → ℝ) (hV : Continuous V)
    (hu : Integrable (fun x => (u x)^2) (gibbsMeasure μ V)) :
    Integrable (fun x => (gibbsWeightRoot V x*u x)^2) μ := by
  have hm : Measurable (fun x => ENNReal.ofReal (gibbsWeight V x)) :=
    (Real.continuous_exp.comp hV.neg).measurable.ennreal_ofReal
  have H := (integrable_withDensity_iff_integrable_smul' hm
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).1 hu
  refine H.congr ?_
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (show 0 ≤ gibbsWeight V x from Real.exp_nonneg _),smul_eq_mul,mul_pow]
  unfold gibbsWeight gibbsWeightRoot
  simp only [pow_two]
  rw [← Real.exp_add,show -V x/2 + -V x/2 = -V x by ring]

theorem locallyIntegrable_of_integrable_square (μ : Measure E) [IsLocallyFiniteMeasure μ]
    (u : E → ℝ) (um : Measurable u) (iU : Integrable (fun x => (u x)^2) μ) :
    LocallyIntegrable u μ := by
  rw [locallyIntegrable_iff]
  intro s hs
  letI : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using hs.measure_lt_top (μ := μ)⟩
  exact ((integrable_const (1:ℝ)).add iU.integrableOn).mono' um.aestronglyMeasurable
    (Eventually.of_forall (fun x => by
      change ‖u x‖ ≤ 1+(u x)^2
      rw [Real.norm_eq_abs]
      nlinarith [sq_nonneg (|u x|-1),sq_abs (u x)]))

/-- The weighted Witten expression has at most one square-integrable
distributional solution, under pointwise tilted-Hessian coercivity. -/
theorem gibbsWitten_distributional_homogeneous_zero
    (μ : Measure E) [SFinite μ] [μ.IsAddHaarMeasure] [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (b : I → E) (V : E → ℝ) (hV : ContDiff ℝ 3 V) [DecidableEq J]
    (A : J → J → E → ℝ) (hA : ∀ i j, ContDiff ℝ 1 (A i j)) (κ : ℝ) (hκ : 0 < κ)
    (hPos : ∀ x (v : J → ℝ), κ*(∑ i, (v i)^2) ≤ ∑ i, ∑ j, v i*(A i j x*v j))
    (u : J → E → ℝ) (um : ∀ i, Measurable (u i))
    (iU : ∀ i, Integrable (fun x => (u i x)^2) (gibbsMeasure μ V))
    (hDist : ∀ i (φ : E → ℝ), ContDiff ℝ 3 φ → HasCompactSupport φ →
      (∫ y, u i y * gibbsGenerator b V φ y ∂gibbsMeasure μ V) =
        ∫ y, (-(∑ j, A i j y*u j y))*φ y ∂gibbsMeasure μ V) :
    ∀ i, u i =ᵐ[gibbsMeasure μ V] 0 := by
  let Q := schrodingerGroundPotential b V
  let P := schrodingerMatrix b V A
  let w := gibbsWeightRoot V
  let W := gibbsUnweight V
  let z := fun i x => w x*u i x
  have hm : Continuous w := Real.continuous_exp.comp (hV.continuous.neg.div_const _)
  have zm (i : J) : Measurable (z i) := hm.measurable.mul (um i)
  have iz (i : J) : Integrable (fun x => (z i x)^2) μ := gibbsRoot_sq_integrable μ V (u i) hV.continuous (iU i)
  have zloc (i : J) : LocallyIntegrable (z i) μ := locallyIntegrable_of_integrable_square μ _ (zm i) (iz i)
  have hQ := schrodingerGroundPotential_C1 b V hV
  have hP (i j : J) : ContDiff ℝ 1 (P i j) := by
    unfold P schrodingerMatrix
    by_cases h : i=j
    · subst j
      simp only [if_true]
      exact (hA i i).add hQ
    · simp [h,hA]
  have hMul (x : E) : W x*gibbsWeight V x = w x := by
    unfold W gibbsUnweight gibbsWeight w gibbsWeightRoot
    rw [← Real.exp_add,show V x/2 + -V x = -V x/2 by ring]
  have hTest (i : J) (φ : E → ℝ) (hφ : ContDiff ℝ 3 φ) (hcφ : HasCompactSupport φ) :
      (∫ y, z i y * negCoordinateLap b φ y ∂μ) =
        ∫ y, (-(∑ j, P i j y*z j y))*φ y ∂μ := by
    let ψ := W*φ
    have H := hDist i ψ ((gibbsUnweight_contDiff V hV).mul hφ) hcφ.mul_left
    rw [gibbs_integral_eq _ _ _ hV.continuous,gibbs_integral_eq _ _ _ hV.continuous] at H
    have hL (y : E) : u i y * gibbsGenerator b V ψ y * gibbsWeight V y =
        z i y * negCoordinateLap b φ y + z i y * Q y * φ y := by
      have J : gibbsGenerator b V ψ y = W y*(negCoordinateLap b φ y+Q y*φ y) := by
        unfold ψ W Q negCoordinateLap schrodingerGroundPotential
        rw [gibbsGenerator_conjugation b V φ (hV.of_le (by norm_num)) (hφ.of_le (by norm_num)) y,
          Finset.sum_add_distrib,Finset.sum_mul]
      rw [J]
      calc
        _ = (W y*gibbsWeight V y)*u i y*(negCoordinateLap b φ y+Q y*φ y) := by ring
        _ = _ := by rw [hMul]; unfold z; ring
    have hR (y : E) : (-(∑ j, A i j y*u j y))*ψ y*gibbsWeight V y =
        (-(∑ j, A i j y*z j y))*φ y := by
      calc
        _ = (W y*gibbsWeight V y)*(-(∑ j, A i j y*u j y))*φ y := by unfold ψ; simp only [Pi.mul_apply]; ring
        _ = _ := by
          rw [hMul,mul_neg,Finset.mul_sum]
          congr 2
          apply Finset.sum_congr rfl
          intro j _
          unfold z
          ring
    simp_rw [hL,hR] at H
    have hF1 : Integrable (fun y => z i y*negCoordinateLap b φ y) μ := by
      have ht : HasCompactSupport (negCoordinateLap b φ) := by
        unfold negCoordinateLap
        classical
        have F (s : Finset I) : HasCompactSupport (fun y => ∑ j ∈ s, -dirD (b j) (dirD (b j) φ) y) := by
          induction s using Finset.induction_on with
          | empty => simpa using (HasCompactSupport.zero : HasCompactSupport (0 : E → ℝ))
          | insert k s hk ih =>
            simp only [Finset.sum_insert hk]
            exact ((hcφ.fderiv_apply ℝ (b k)).fderiv_apply ℝ (b k)).neg.add ih
        exact F Finset.univ
      have htest : MemLp (negCoordinateLap b φ) 2 μ :=
        (negCoordinateLap_continuous b φ (hφ.of_le (by norm_num))).memLp_of_hasCompactSupport ht
      exact ((memLp_two_iff_integrable_sq (zm i).aestronglyMeasurable).2 (iz i)).integrable_mul htest
    have hF2 : Integrable (fun y => z i y*Q y*φ y) μ := by
      have htest : MemLp (Q*φ) 2 μ := (hQ.continuous.mul hφ.continuous).memLp_of_hasCompactSupport hcφ.mul_left
      have H₀ : Integrable (z i * (Q*φ)) μ :=
        ((memLp_two_iff_integrable_sq (zm i).aestronglyMeasurable).2 (iz i)).integrable_mul htest
      simpa only [Pi.mul_apply, mul_assoc] using H₀
    rw [integral_add hF1 hF2] at H
    have hD (y : E) : (-(∑ j, P i j y*z j y))*φ y =
      (-(∑ j, A i j y*z j y))*φ y - z i y*Q y*φ y := by
      unfold P schrodingerMatrix
      simp only [add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,Finset.sum_ite_eq]
      simp only [Finset.mem_univ,if_true]
      unfold Q
      ring
    simp_rw [hD]
    have hF3 : Integrable (fun y => (-(∑ j, A i j y*z j y))*φ y) μ := by
      simp only [neg_mul,Finset.sum_mul]
      apply Integrable.neg
      apply integrable_finset_sum
      intro j _
      have htest : MemLp (A i j*φ) 2 μ :=
        ((hA i j).continuous.mul hφ.continuous).memLp_of_hasCompactSupport hcφ.mul_left
      have H₀ : Integrable (z j * (A i j*φ)) μ :=
        ((memLp_two_iff_integrable_sq (zm j).aestronglyMeasurable).2 (iz j)).integrable_mul htest
      convert H₀ using 1
      funext y
      change A i j y*z j y*φ y = z j y*(A i j y*φ y)
      ring
    rw [integral_sub hF3 hF2]
    linarith
  have zeroZ := matrixSchrodinger_distributional_unique μ b P κ hκ hP
    (schrodinger_matrix_form_coercive μ b V (hV.of_le (by norm_num)) A
      (fun i j => (hA i j).continuous) κ hPos) z zm zloc iz hTest
  intro i
  have hU : u i =ᵐ[μ] 0 := by
    filter_upwards [zeroZ i] with x hx
    have hn : w x ≠ 0 := (Real.exp_pos _).ne'
    exact (mul_eq_zero.mp hx).resolve_left hn
  exact hU.filter_mono (withDensity_absolutelyContinuous μ _).ae_le
#print axioms gibbsWitten_distributional_homogeneous_zero

noncomputable def actualWittenMassCoeff {N : Type*} [Fintype N] [DecidableEq N]
    {M : ℕ} [NeZero M] (P : Matrix N N ℝ) (B h : N → ℝ) (δ γ mass : ℝ) (l : ZMod M)
    (i j : N × ZMod M) (x : EuclideanSpace ℝ (N × ZMod M)) : ℝ :=
  expTilted (fun a => cycleWeightLog l γ δ a.2) (finiteTFIMActualHessian P B h δ x) i j +
    if i=j then mass else 0

theorem actualWittenMassCoeff_C1 {N : Type*} [Fintype N] [DecidableEq N]
    {M : ℕ} [NeZero M] (P : Matrix N N ℝ) (B h : N → ℝ) (δ γ mass : ℝ) (l : ZMod M)
    (i j : N × ZMod M) : ContDiff ℝ 1 (actualWittenMassCoeff P B h δ γ mass l i j) := by
  let V := finiteTFIMGaussianPotential (M := M) P B h δ
  have hV : ContDiff ℝ 3 V := actualGaussianPotential_contDiff_all P B h δ 3
  have hH : ContDiff ℝ 1 (dirD (EuclideanSpace.single j (1:ℝ))
    (dirD (EuclideanSpace.single i (1:ℝ)) V)) :=
      dirD_contDiff _ _ (dirD_contDiff _ _ hV (m := 2) (by norm_num)) (by norm_num)
  unfold actualWittenMassCoeff expTilted finiteTFIMActualHessian
  exact (contDiff_const.mul hH).add contDiff_const

theorem actualWittenMassCoeff_coercive {N : Type*} [Fintype N] [DecidableEq N]
    {M : ℕ} [NeZero M] (P : Matrix N N ℝ) (B h : N → ℝ) (δ γ mass c : ℝ)
    (hm : 0 ≤ mass) (l : ZMod M) (x : EuclideanSpace ℝ (N × ZMod M))
    (v : (N × ZMod M) → ℝ)
    (hP : c*(∑ i, (v i)^2) ≤ quadratic (expTilted (fun a => cycleWeightLog l γ δ a.2)
        (finiteTFIMActualHessian P B h δ x)) v) :
    c*(∑ i, (v i)^2) ≤ ∑ i, ∑ j, v i*(actualWittenMassCoeff P B h δ γ mass l i j x*v j) := by
  refine hP.trans ?_
  unfold actualWittenMassCoeff quadratic
  apply Finset.sum_le_sum
  intro i _
  simp only [add_mul,mul_add,Finset.sum_add_distrib,mul_assoc]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ => by
    by_cases e : i=j
    · subst j
      simp only [if_true]
      nlinarith [mul_nonneg hm (sq_nonneg (v i))]
    · simp [e]))

set_option maxHeartbeats 1500000 in
/-- The actual shifted TFIM Witten differential equation at every sufficiently
fine mesh has no nonzero square-integrable distributional homogeneous solution. -/
theorem actualTFIM_Witten_distributional_unique {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    (J : Matrix N N ℝ) (hJ : J.IsHermitian) (B h : N → ℝ)
    (hw : interactionWidth J hJ < leastField B)
    (γ : ℝ) (hγ : 0 ≤ γ) (hg : γ < sharpRate J hJ B) :
    ∃ ε > 0, ∃ c : ℝ, 0 < c ∧ ∃ P : Matrix N N ℝ,
      let Q := J+(ε-interactionMin J hJ) • (1 : Matrix N N ℝ)
      Q.PosDef ∧ P*Q=1 ∧ Q*P=1 ∧
      ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ (M : ℕ) [NeZero M], 1 < M →
        ∀ (l : ZMod M) (mass : ℝ), 0 ≤ mass →
        let E := EuclideanSpace ℝ (N × ZMod M)
        let V := finiteTFIMGaussianPotential (M := M) P B h δ
        let A := actualWittenMassCoeff P B h δ γ mass l
        let ν := gibbsMeasure volume V
        ∀ u : (N × ZMod M) → E → ℝ, (∀ i, Measurable (u i)) →
          (∀ i, Integrable (fun x => (u i x)^2) ν) →
          (∀ i (φ : E → ℝ), ContDiff ℝ 3 φ → HasCompactSupport φ →
            (∫ y, u i y * gibbsGenerator (fun a => EuclideanSpace.single a (1:ℝ)) V φ y ∂ν) =
              ∫ y, (-(∑ j, A i j y*u j y))*φ y ∂ν) →
          ∀ i, u i =ᵐ[ν] 0 := by
  obtain ⟨ε,hε,c,hc,P,hQ,hPQ,hQP,hRate⟩ := actualTFIM_tiltedDifferentialHessian_rate J hJ B h hw γ hγ hg
  refine ⟨ε,hε,c,hc,P,hQ,hPQ,hQP,?_⟩
  filter_upwards [hRate] with δ hδ
  intro M _ hM l mass hm
  dsimp only
  intro u um iU hU
  exact gibbsWitten_distributional_homogeneous_zero volume
    (fun a => EuclideanSpace.single a (1:ℝ))
    (finiteTFIMGaussianPotential P B h δ) (actualGaussianPotential_contDiff_all P B h δ 3)
    (actualWittenMassCoeff P B h δ γ mass l) (actualWittenMassCoeff_C1 P B h δ γ mass l)
    c hc (fun x v => actualWittenMassCoeff_coercive P B h δ γ mass c hm l x v
      (@hδ M ‹NeZero M› hM x l v)) u um iU hU

#print axioms actualTFIM_Witten_distributional_unique
end SignedTFIM
