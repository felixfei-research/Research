import TFIMPointwiseWitten
import TFIMCyclePartitionCorrespondence
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace SignedTFIM
open MeasureTheory
open scoped InnerProductSpace Matrix Topology
open Filter

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def euclidMatrixCLM :
    (I → I → ℝ) →L[ℝ] (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) :=
  ((LinearMap.toContinuousLinearMap : (EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I) ≃ₗ[ℝ] _).toLinearMap.comp
    ((Matrix.toEuclideanLin : Matrix I I ℝ ≃ₗ[ℝ] _).toLinearMap)).toContinuousLinearMap

theorem euclidMatrixCLM_inner (A : Matrix I I ℝ) (z : EuclideanSpace ℝ I) :
    ⟪euclidMatrixCLM A z,z⟫_ℝ = quadratic A (fun i => z i) := by
  change ⟪Matrix.toEuclideanLin A z,z⟫_ℝ = _
  rw [PiLp.inner_apply, quadratic]
  simp only [Matrix.toEuclideanLin_apply, PiLp.toLp_apply, RCLike.inner_apply, conj_trivial,
    Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change z i * (A i j * z j) = _
  ring

theorem euclidMatrixCLM_norm_bound (A : Matrix I I ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hA : ∀ i j, |A i j| ≤ C) : ‖euclidMatrixCLM A‖ ≤ ‖euclidMatrixCLM (I := I)‖ * C := by
  have h : ‖(fun i j => A i j : I → I → ℝ)‖ ≤ C :=
    (pi_norm_le_iff_of_nonneg (x := fun i j => A i j) hC).2 (fun i =>
      (pi_norm_le_iff_of_nonneg (x := fun j => A i j) hC).2 (fun j => by simpa [Real.norm_eq_abs] using hA i j))
  exact ((euclidMatrixCLM (I := I)).le_opNorm (fun i j => A i j)).trans
    (mul_le_mul_of_nonneg_left h (norm_nonneg _))

theorem finiteTFIMPotential_contDiff2 {N : Type*} [Fintype N] [DecidableEq N]
    {M : ℕ} [NeZero M] (P : Matrix N N ℝ) (B h : N → ℝ) (δ : ℝ) :
    ContDiff ℝ 2 (finiteTFIMGaussianPotential (M := M) P B h δ) := by
  rw [show finiteTFIMGaussianPotential (M := M) P B h δ =
    fun y => quadratic (sameTimeOperator P) (fun j => y j)/2 -
      ∑ i : N, Real.log (gaussianSitePartition B h δ (fun j => y j) i) from
      funext (finiteTFIMGaussianPotential_siteForm P B h δ)]
  have hq : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (N × ZMod M) => quadratic (sameTimeOperator P) (fun j => y j)) := by
    unfold quadratic
    fun_prop
  exact (hq.div_const 2).sub (ContDiff.sum fun i _ => gaussianSiteLog_smooth B h δ i)

theorem actualTiltedMatrix_continuous {N : Type*} [Fintype N] [DecidableEq N]
    {M : ℕ} [NeZero M] (P : Matrix N N ℝ) (B h : N → ℝ) (δ γ : ℝ) (l : ZMod M) :
    Continuous (fun x : EuclideanSpace ℝ (N × ZMod M) =>
      (fun a b => expTilted (fun a => cycleWeightLog l γ δ a.2) (finiteTFIMActualHessian P B h δ x) a b :
        (N × ZMod M) → (N × ZMod M) → ℝ)) := by
  apply continuous_pi
  intro a
  apply continuous_pi
  intro b
  have hC := finiteTFIMPotential_contDiff2 (M := M) P B h δ
  have hu := dirD_contDiff (EuclideanSpace.single a (1:ℝ)) _ hC (show 1+1 ≤ (2 : WithTop ℕ∞) by norm_num)
  have hv := dirD_contDiff (EuclideanSpace.single b (1:ℝ)) _ hu (show 0+1 ≤ (1 : WithTop ℕ∞) by norm_num)
  exact continuous_const.mul hv.continuous

theorem actualTiltedMatrix_bounded {N : Type*} [Fintype N] [DecidableEq N]
    {M : ℕ} [NeZero M] (hM : 1 < M) (P : Matrix N N ℝ) (hP : Pᵀ = P)
    (B h : N → ℝ) (η δ γ : ℝ) (hη : 0 < η) (hB : ∀ i, η ≤ B i) (hδ : 0 < δ) (l : ZMod M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : EuclideanSpace ℝ (N × ZMod M)) a b,
      |expTilted (fun a => cycleWeightLog l γ δ a.2) (finiteTFIMActualHessian P B h δ x) a b| ≤ C := by
  classical
  let D := fun a b : N × ZMod M => Real.exp (cycleWeightLog l γ δ a.2 - cycleWeightLog l γ δ b.2)
  let C := ∑ a : N × ZMod M, ∑ b : N × ZMod M, D a b * (|sameTimeOperator P a b| + δ*2)
  have hBound (x : EuclideanSpace ℝ (N × ZMod M)) (a b : N × ZMod M) :
      |blockCovariance δ (fun i => cycleSpinCovariance (trotterTimeCoupling (B i * δ))
        (fun j => δ*h i+Real.sqrt δ*x (i,j))) a b| ≤ δ*2 := by
    unfold blockCovariance
    by_cases hab : a.1 = b.1
    · rw [if_pos hab, abs_mul, abs_of_nonneg hδ.le]
      apply mul_le_mul_of_nonneg_left _ hδ.le
      have H := trotterCycleSpinCovariance_bound (B a.1) η δ hη (hB a.1) hδ
        (fun j => δ*h a.1+Real.sqrt δ*x (a.1,j)) a.2 b.2
      have H1 : Real.exp (-2*η*((b.2-a.2).val*δ)) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
      have H2 : Real.exp (-2*η*((M-(b.2-a.2).val : ℕ)*δ)) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
      linarith
    · rw [if_neg hab, abs_zero]
      positivity
  have hC (a b) : 0 ≤ D a b * (|sameTimeOperator P a b| + δ*2) := by unfold D; positivity
  refine ⟨C, Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => hC a b)), ?_⟩
  intro x a b
  have hh := actualGaussianPotential_transferHessian hM P hP B h δ hδ.le a b x
  change dirD _ _ _ = _ at hh
  have hh' : finiteTFIMActualHessian P B h δ x a b = _ := hh
  rw [expTilted, hh', abs_mul, abs_of_nonneg (Real.exp_pos _).le]
  refine le_trans ?_ (show D a b * (|sameTimeOperator P a b| + δ*2) ≤ C from ?_)
  · apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    exact (abs_sub _ _).trans (add_le_add_left (hBound x a b) _)
  · exact (Finset.single_le_sum (f := fun b => D a b * (|sameTimeOperator P a b| + δ*2))
      (fun b _ => hC a b) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, D a b * (|sameTimeOperator P a b| + δ*2))
        (fun a _ => Finset.sum_nonneg (fun b _ => hC a b)) (Finset.mem_univ a))

section VectorGraph
variable {X J T : Type*} [Fintype J] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [AddCommGroup T] [Module ℝ T]
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ]

noncomputable def testCoordTuple (F : J → T →ₗ[ℝ] compactContinuous (E := X)) (t : T)
    (x : X) : EuclideanSpace ℝ J := WithLp.toLp 2 (fun j => (F j t).val x)

omit [NormedSpace ℝ X] in
theorem testCoordTuple_memLp (F : J → T →ₗ[ℝ] compactContinuous (E := X)) (t : T) :
    MemLp (testCoordTuple F t) 2 μ := by
  have h (j : J) : Continuous (F j t).val ∧ HasCompactSupport (F j t).val := (F j t).property
  have hc : Continuous (testCoordTuple F t) := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j => (h j).1)
  have hk : HasCompactSupport (testCoordTuple F t) := by
    apply IsCompact.of_isClosed_subset (isCompact_iUnion fun j => (h j).2) isClosed_closure
    unfold tsupport
    apply closure_minimal _ (isClosed_iUnion_of_finite fun j => isClosed_closure)
    intro x hx
    by_contra hn
    apply hx
    apply WithLp.ofLp_injective
    funext j
    change (F j t).val x = 0
    exact image_eq_zero_of_notMem_tsupport (fun hh => hn (Set.mem_iUnion.mpr ⟨j,hh⟩))
  exact hc.memLp_of_hasCompactSupport hk

noncomputable def testCoordTupleLp (F : J → T →ₗ[ℝ] compactContinuous (E := X)) :
    T →ₗ[ℝ] Lp (EuclideanSpace ℝ J) 2 μ where
  toFun t := (testCoordTuple_memLp F t).toLp (testCoordTuple F t)
  map_add' r t := by
    have H : testCoordTuple F (r+t) = testCoordTuple F r + testCoordTuple F t := by
      funext x
      apply WithLp.ofLp_injective
      funext j
      exact congrArg (fun a : compactContinuous (E := X) => a.val x) ((F j).map_add r t)
    simp only [H]
    exact MemLp.toLp_add (testCoordTuple_memLp F r) (testCoordTuple_memLp F t)
  map_smul' c t := by
    have H : testCoordTuple F (c • t) = c • testCoordTuple F t := by
      funext x
      apply WithLp.ofLp_injective
      funext j
      exact congrArg (fun a : compactContinuous (E := X) => a.val x) ((F j).map_smul c t)
    simp only [H]
    exact MemLp.toLp_const_smul c (testCoordTuple_memLp F t)

def vectorTestCoord (j : J) : (J → compactC1 (E := X)) →ₗ[ℝ] compactC1 (E := X) where
  toFun t := t j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def vectorTestLp : (J → compactC1 (E := X)) →ₗ[ℝ] Lp (EuclideanSpace ℝ J) 2 μ :=
  testCoordTupleLp (fun j => embedCompactTest.comp (vectorTestCoord j))

noncomputable def vectorTestGradientLp (basis : J → X) :
    (J → compactC1 (E := X)) →ₗ[ℝ] Lp (EuclideanSpace ℝ (J × J)) 2 μ :=
  testCoordTupleLp (fun j : J × J => (dirDTest (basis j.2)).comp (vectorTestCoord j.1))

noncomputable def vectorGibbsEnergyDomain (basis : J → X) :
    Submodule ℝ (WithLp 2 (Lp (EuclideanSpace ℝ J) 2 μ × Lp (EuclideanSpace ℝ (J × J)) 2 μ)) :=
  (LinearMap.range (scaledEnergyGraph vectorTestLp (vectorTestGradientLp basis) 1)).topologicalClosure

end VectorGraph

noncomputable def actualTiltedHessianCLM {N : Type*} [Fintype N] [DecidableEq N]
    {M : ℕ} [NeZero M] (P : Matrix N N ℝ) (B h : N → ℝ) (δ γ : ℝ) (l : ZMod M)
    (x : EuclideanSpace ℝ (N × ZMod M)) :
    EuclideanSpace ℝ (N × ZMod M) →L[ℝ] EuclideanSpace ℝ (N × ZMod M) :=
  euclidMatrixCLM (fun a b => expTilted (fun a => cycleWeightLog l γ δ a.2)
    (finiteTFIMActualHessian P B h δ x) a b)

def ActualWittenAvailable {N : Type*} [Fintype N] [DecidableEq N]
    {M : ℕ} [NeZero M] (P : Matrix N N ℝ) (B h : N → ℝ) (δ γ c mass : ℝ)
    (l : ZMod M) : Prop :=
    let X := EuclideanSpace ℝ (N × ZMod M)
    let ν := gibbsMeasure volume (finiteTFIMGaussianPotential (M := M) P B h δ)
    letI := gibbsMeasure_compact (μ := volume) _ (finiteTFIMPotential_contDiff2 (M := M) P B h δ).continuous
    let G := vectorGibbsEnergyDomain (μ := ν) (fun a : N × ZMod M => EuclideanSpace.single a (1:ℝ))
    ∃ A : Lp X 2 ν →L[ℝ] Lp X 2 ν,
      (∀ u : Lp X 2 ν, ∀ᵐ x ∂ν, (A u) x = actualTiltedHessianCLM P B h δ γ l x (u x)) ∧
      ∀ f : Lp X 2 ν,
        (∃! v : G, ∀ w : G,
          ⟪v.val.snd,w.val.snd⟫_ℝ + ⟪A v.val.fst,w.val.fst⟫_ℝ +
              mass*⟪v.val.fst,w.val.fst⟫_ℝ = ⟪f,w.val.fst⟫_ℝ) ∧
        ∀ v : G, (∀ w : G, ⟪v.val.snd,w.val.snd⟫_ℝ + ⟪A v.val.fst,w.val.fst⟫_ℝ +
              mass*⟪v.val.fst,w.val.fst⟫_ℝ = ⟪f,w.val.fst⟫_ℝ) → c*‖v.val.fst‖ ≤ ‖f‖

set_option maxHeartbeats 1500000 in
theorem actualTiltedWitten_solve {N : Type*} [Fintype N] [DecidableEq N]
    {M : ℕ} [NeZero M] (hM : 1 < M) (P : Matrix N N ℝ) (hP : Pᵀ = P)
    (B h : N → ℝ) (η δ γ c mass : ℝ) (hη : 0 < η) (hB : ∀ i, η ≤ B i)
    (hδ : 0 < δ) (hc : 0 < c) (hMass : 0 ≤ mass) (l : ZMod M)
    (hTilt : ∀ (x z : EuclideanSpace ℝ (N × ZMod M)),
      c*‖z‖^2 ≤ ⟪actualTiltedHessianCLM P B h δ γ l x z,z⟫_ℝ) :
    ActualWittenAvailable P B h δ γ c mass l := by
  let X := EuclideanSpace ℝ (N × ZMod M)
  let ν := gibbsMeasure volume (finiteTFIMGaussianPotential (M := M) P B h δ)
  letI := gibbsMeasure_compact (μ := volume) _ (finiteTFIMPotential_contDiff2 (M := M) P B h δ).continuous
  let G := vectorGibbsEnergyDomain (μ := ν) (fun a : N × ZMod M => EuclideanSpace.single a (1:ℝ))
  obtain ⟨C,hC0,hC⟩ := actualTiltedMatrix_bounded hM P hP B h η δ γ hη hB hδ l
  let d := ‖euclidMatrixCLM (I := N × ZMod M)‖*C
  have hd : 0 ≤ d := mul_nonneg (ContinuousLinearMap.opNorm_nonneg (euclidMatrixCLM (I := N × ZMod M))) hC0
  have hMbd (x : X) : ‖actualTiltedHessianCLM P B h δ γ l x‖ ≤ d :=
    euclidMatrixCLM_norm_bound _ _ hC0 (hC x)
  have hCont : Continuous (actualTiltedHessianCLM P B h δ γ l) :=
    (euclidMatrixCLM (I := N × ZMod M)).continuous.comp (actualTiltedMatrix_continuous P B h δ γ l)
  let A := pointwiseMultiplier (μ := ν) (actualTiltedHessianCLM P B h δ γ l) hCont d hd hMbd
  have hA := pointwiseMultiplier_formLower (μ := ν) _ hCont d c hd hMbd hTilt
  refine ⟨A, fun u => (multiplier_memLp _ hCont d hMbd u).coeFn_toLp, ?_⟩
  intro f
  exact closedEnergyGraph_wittenSolve G (Submodule.isClosed_topologicalClosure _) A
    c mass hc hMass hA f

set_option maxHeartbeats 1500000 in
/-- Uniform inverse bound on the real Gibbs vector energy domain after choosing the actual
shifted interaction. No Helffer–Sjöstrand identity is assumed or concluded. -/
theorem actualTFIM_WittenWeak_inverse {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    (J : Matrix N N ℝ) (hJ : J.IsHermitian) (B h : N → ℝ)
    (hw : interactionWidth J hJ < leastField B)
    (γ : ℝ) (hγ : 0 ≤ γ) (hg : γ < sharpRate J hJ B) :
    ∃ ε > 0, ∃ c > 0, ∃ P : Matrix N N ℝ,
      let Q := J+(ε-interactionMin J hJ) • (1 : Matrix N N ℝ)
      Q.PosDef ∧ P*Q=1 ∧ Q*P=1 ∧
      ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ (M : ℕ) [NeZero M], 1 < M →
        ∀ (l : ZMod M) (mass : ℝ), 0 ≤ mass → ActualWittenAvailable P B h δ γ c mass l := by
  obtain ⟨ε,hε,c,hc,P,hQ,hPQ,hQP,hRate⟩ := actualTFIM_tiltedDifferentialHessian_rate J hJ B h hw γ hγ hg
  let Q := J+(ε-interactionMin J hJ) • (1 : Matrix N N ℝ)
  have hQT : Qᵀ = Q := by
    have hJT : Jᵀ = J := by simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose] using hJ.eq
    simp [Q,hJT]
  have hPT : Pᵀ=P := by
    have hTP : Q*Pᵀ = 1 := by
      have hPQ0 : P*Q = 1 := hPQ
      rw [← hQT, ← Matrix.transpose_mul, hPQ0, Matrix.transpose_one]
    calc
      Pᵀ = (P*Q)*Pᵀ := by rw [hPQ, one_mul]
      _ = P*(Q*Pᵀ) := Matrix.mul_assoc _ _ _
      _ = P := by rw [hTP, mul_one]
  have hη : 0 < leastField B := (interactionWidth_nonneg J hJ).trans_lt hw
  refine ⟨ε,hε,c,hc,P,hQ,hPQ,hQP,?_⟩
  filter_upwards [hRate, (self_mem_nhdsWithin : Set.Ioi (0:ℝ) ∈ 𝓝[>] (0:ℝ))] with δ hR hδ
  intro M _ hM l mass hm
  refine actualTiltedWitten_solve hM P hPT B h (leastField B) δ γ c mass
    hη (leastField_le B) hδ hc hm l (fun x z => ?_)
  change c*‖z‖^2 ≤ ⟪euclidMatrixCLM _ z,z⟫_ℝ
  rw [euclidMatrixCLM_inner, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  exact @hR M ‹NeZero M› hM x l (fun a => z a)

#print axioms actualTFIM_WittenWeak_inverse
#print axioms actualTiltedWitten_solve
#print axioms vectorGibbsEnergyDomain
#print axioms actualTiltedMatrix_bounded
#print axioms euclidMatrixCLM_inner
#print axioms euclidMatrixCLM_norm_bound
end SignedTFIM
