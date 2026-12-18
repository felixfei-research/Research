import TFIMScalarTestedGradient
namespace SignedTFIM
open MeasureTheory
open scoped InnerProductSpace
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype I] [DecidableEq I]

theorem testedGradient_tilt
    (ν : Measure E) [IsFiniteMeasureOnCompacts ν] (b : I → E) (V F φ : E → ℝ)
    (hV : ContDiff ℝ 3 V) (hφ : ContDiff ℝ 3 φ) (hc : HasCompactSupport φ)
    (i : I) (d : I → ℝ) (m : ℝ) (q : I → E → ℝ)
    (hq : ∀ j, MemLp (q j) 2 ν)
    (H : (∫ x, q i x * (gibbsGenerator b V φ x + m * φ x) ∂ν) +
          (∑ j, ∫ x, q j x * (dirD (b j) (dirD (b i) V) x * φ x) ∂ν) =
            ∫ x, dirD (b i) F x * φ x ∂ν) :
    let w := fun j x => Real.exp (d j) * q j x
    let A := fun j x => Real.exp (d i-d j) * dirD (b j) (dirD (b i) V) x +
      if i=j then m else 0
    (∫ x, w i x * gibbsGenerator b V φ x ∂ν) =
      (∫ x, (-∑ j, A j x * w j x) * φ x ∂ν) +
        ∫ x, (Real.exp (d i) * dirD (b i) F x) * φ x ∂ν := by
  let e := Real.exp (d i)
  let G := gibbsGenerator b V φ
  let K := fun j => dirD (b j) (dirD (b i) V)
  let A := fun j x => Real.exp (d i-d j)*K j x + if i=j then m else 0
  let w := fun j x => Real.exp (d j)*q j x
  change (∫ x, w i x * G x ∂ν) = (∫ x, (-∑ j, A j x*w j x)*φ x ∂ν) +
    ∫ x, (e * dirD (b i) F x)*φ x ∂ν
  have hG := gibbsGenerator_compactC1 b V φ (hV.of_le (by norm_num)) hφ hc
  have hK (j : I) : Continuous (K j) :=
    (dirD_contDiff (b j) _ (dirD_contDiff (b i) V hV (m := 2) (by norm_num))
      (m := 1) (by norm_num)).continuous
  have hg : Integrable (fun x => q i x * G x) ν := (hq i).integrable_mul (compactContinuous_memLp (μ := ν) ⟨G,hG.1.continuous,hG.2⟩)
  have hp : Integrable (fun x => q i x * (m*φ x)) ν := (hq i).integrable_mul (compactContinuous_memLp (μ := ν)
    ⟨fun x => m*φ x, continuous_const.mul hφ.continuous,hc.mul_left⟩)
  have hk (j : I) : Integrable (fun x => q j x * (K j x*φ x)) ν := (hq j).integrable_mul (compactContinuous_memLp (μ := ν)
    ⟨fun x => K j x*φ x,(hK j).mul hφ.continuous,hc.mul_left⟩)
  have hH : (∫ x, q i x*G x ∂ν) + (∫ x, q i x*(m*φ x) ∂ν) +
      ∑ j, ∫ x, q j x*(K j x*φ x) ∂ν = ∫ x, dirD (b i) F x*φ x ∂ν := by
    convert H using 1
    have hh := integral_add hg hp
    change (∫ x, q i x * G x + q i x * (m*φ x) ∂ν) = _ at hh
    rw [← hh]
    congr 1
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by change _ = q i x*(G x + m*φ x); ring)
  have hCoeff (x : E) :
      (∑ j, A j x*w j x)*φ x = e*(q i x*(m*φ x) + ∑ j, q j x*(K j x*φ x)) := by
    simp only [A,w,add_mul,Finset.sum_add_distrib,add_mul,mul_add,Finset.sum_mul,Finset.mul_sum]
    have hFirst : (∑ j, Real.exp (d i-d j) * K j x * (Real.exp (d j)*q j x)*φ x) =
        ∑ j, e*(q j x*(K j x*φ x)) := by
      apply Finset.sum_congr rfl
      intro j _
      unfold e
      rw [Real.exp_sub]
      field_simp
      all_goals ring
    rw [hFirst]
    have hSecond : (∑ j, (if i=j then m else 0) * (Real.exp (d j)*q j x)*φ x) =
        e*(q i x*(m*φ x)) := by
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      unfold e
      ring
    rw [hSecond]
    ring
  have hInt :
      (∫ x, (-∑ j, A j x*w j x)*φ x ∂ν) =
      -(e*((∫ x, q i x*(m*φ x) ∂ν) + ∑ j, ∫ x, q j x*(K j x*φ x) ∂ν)) := by
    calc
      _ = ∫ x, -(e*(q i x*(m*φ x) + ∑ j, q j x*(K j x*φ x))) ∂ν := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun x => by change (-∑ j, A j x*w j x)*φ x = _; rw [neg_mul, hCoeff])
      _ = _ := by
        rw [integral_neg, integral_const_mul]
        have hh := integral_add hp (integrable_finset_sum Finset.univ (fun j _ => hk j))
        change (∫ x, q i x*(m*φ x)+(∑ j, q j x*(K j x*φ x)) ∂ν) = _ at hh
        rw [hh, integral_finset_sum _ (fun j _ => hk j)]
  rw [hInt]
  simp only [w, ← mul_assoc]
  rw [show Real.exp (d i) = e by rfl]
  simp only [mul_assoc, integral_const_mul]
  rw [← hH]
  ring

#print axioms testedGradient_tilt

theorem euclidMatrixCLM_component (A : Matrix I I ℝ) (z : EuclideanSpace ℝ I) (i : I) :
    euclidMatrixCLM A z i = ∑ j, A i j*z j := by
  change Matrix.toEuclideanLin A z i = _
  simp [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct]

theorem euclidLp_component_mem (ν : Measure E) (z : Lp (EuclideanSpace ℝ I) 2 ν) (i : I) :
    MemLp (fun x => z x i) 2 ν := by
  exact (Lp.memLp (gradCoordLp ν i z)).ae_eq
    (ContinuousLinearMap.coeFn_compLpL (σ := RingHom.id ℝ)
      (PiLp.proj 2 (fun _ : I => ℝ) i) z)

set_option maxHeartbeats 800000 in
theorem actualVectorWitten_mass_tested
    {N : Type*} [Fintype N] [DecidableEq N] {M : ℕ} [NeZero M]
    (P : Matrix N N ℝ) (B h : N → ℝ) (δ γ c mass : ℝ) (l : ZMod M)
    (hA : ActualWittenAvailable P B h δ γ c mass l) :
    let I := N × ZMod M
    let X := EuclideanSpace ℝ I
    let V := finiteTFIMGaussianPotential (M := M) P B h δ
    let ν := gibbsMeasure volume V
    let A := actualWittenMassCoeff P B h δ γ mass l
    let b := fun i : I => EuclideanSpace.single i (1:ℝ)
    ∀ f : Lp X 2 ν, ∃ z : Lp X 2 ν, c*‖z‖ ≤ ‖f‖ ∧
      ∀ i (φ : X → ℝ), ContDiff ℝ 2 φ → HasCompactSupport φ →
        (∫ x, z x i*gibbsGenerator b V φ x ∂ν) =
          (∫ x, (-∑ j, A i j x*z x j)*φ x ∂ν) + ∫ x, f x i * φ x ∂ν := by
  let I := N × ZMod M
  let X := EuclideanSpace ℝ I
  let V := finiteTFIMGaussianPotential (M := M) P B h δ
  let ν := gibbsMeasure volume V
  let A := actualWittenMassCoeff P B h δ γ mass l
  let b := fun i : I => EuclideanSpace.single i (1:ℝ)
  have hV := (finiteTFIMPotential_contDiff2 (M := M) P B h δ).of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)
  letI := gibbsMeasure_compact (μ := volume) V hV.continuous
  dsimp only
  intro f
  obtain ⟨L, hL, hSolve⟩ := hA
  obtain ⟨⟨v,hv,_⟩, hb⟩ := hSolve f
  let z := v.val.fst
  refine ⟨z,hb v hv,?_⟩
  intro i φ hφ hc
  have H := vectorEnergy_weak_tested volume V hV b L f mass v hv i φ hφ hc
  have hi1 : Integrable (fun x => (L z) x i * φ x) ν :=
    (euclidLp_component_mem ν (L z) i).integrable_mul
      (compactContinuous_memLp (μ := ν) ⟨φ,hφ.continuous,hc⟩)
  have hi2 : Integrable (fun x => z x i * φ x) ν :=
    (euclidLp_component_mem ν z i).integrable_mul
      (compactContinuous_memLp (μ := ν) ⟨φ,hφ.continuous,hc⟩)
  let S (x : X) := expTilted (fun a : I => cycleWeightLog l γ δ a.2)
    (finiteTFIMActualHessian P B h δ x)
  have hEq : (∫ x, (-∑ j, A i j x*z x j)*φ x ∂ν) =
      -((∫ x, (L z) x i * φ x ∂ν) + mass*(∫ x, z x i * φ x ∂ν)) := by
    rw [← integral_const_mul]
    have hh := integral_add hi1 (hi2.const_mul mass)
    change (∫ x, (L z) x i*φ x+mass*(z x i*φ x) ∂ν) = _ at hh
    rw [← hh, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [hL z] with x hx
    change (-∑ j, A i j x*z x j)*φ x = -((L z) x i*φ x + mass*(z x i*φ x))
    rw [hx]
    change (-∑ j, A i j x*z x j)*φ x =
      -(euclidMatrixCLM (S x) (z x) i*φ x + mass*(z x i*φ x))
    rw [euclidMatrixCLM_component]
    have hRow : (∑ j, A i j x*z x j) = (∑ j, S x i j*z x j) + mass*z x i := by
      change (∑ j, (S x i j + if i=j then mass else 0)*z x j) = _
      simp [add_mul,Finset.sum_add_distrib,ite_mul,Finset.sum_ite_eq]
    rw [hRow]
    ring
  rw [hEq]
  change (∫ x, z x i*gibbsGenerator b V φ x ∂ν) + (∫ x, (L z) x i*φ x ∂ν) +
    mass*(∫ x, z x i*φ x ∂ν) = ∫ x, f x i * φ x ∂ν at H
  rw [← H]
  ring

#print axioms actualVectorWitten_mass_tested

set_option maxHeartbeats 1500000 in
theorem actualScalarGradient_eq_tiltedInverse
    {N : Type*} [Fintype N] [DecidableEq N] {M : ℕ} [NeZero M]
    (P : Matrix N N ℝ) (B h : N → ℝ) (δ γ c s : ℝ) (l : ZMod M)
    (hc : 0 < c) (hs : s ≠ 0)
    (hCoercive : ∀ x (v : (N × ZMod M) → ℝ), c*(∑ i, (v i)^2) ≤
      quadratic (expTilted (fun a => cycleWeightLog l γ δ a.2)
        (finiteTFIMActualHessian P B h δ x)) v)
    (hAvailable : ActualWittenAvailable P B h δ γ c (s^2) l)
    (F : EuclideanSpace ℝ (N × ZMod M) → ℝ) (hF : ContDiff ℝ 1 F) :
    let I := N × ZMod M
    let X := EuclideanSpace ℝ I
    let V := finiteTFIMGaussianPotential (M := M) P B h δ
    let ν := gibbsMeasure volume V
    let b := fun i : I => EuclideanSpace.single i (1:ℝ)
    letI := gibbsMeasure_compact (μ := volume) V
      (finiteTFIMPotential_contDiff2 (M := M) P B h δ).continuous
    let d := fun a : I => cycleWeightLog l γ δ a.2
    let f := fun x => WithLp.toLp 2 (fun i => Real.exp (d i)*dirD (b i) F x)
    ∀ (hFLp : MemLp F 2 ν) (hf : MemLp f 2 ν),
      ∃ a : WithLp 2 (Lp ℝ 2 ν × Lp X 2 ν),
        a ∈ (LinearMap.range (scaledEnergyGraph (testValueLp (μ := ν))
          (testGradLp (μ := ν) b) s)).topologicalClosure ∧
        (∀ τ : compactC1 (E := X),
          s * ⟪a.fst,testValueLp (μ := ν) τ⟫_ℝ + ⟪a.snd,testGradLp (μ := ν) b τ⟫_ℝ =
            ⟪hFLp.toLp F,testValueLp (μ := ν) τ⟫_ℝ) ∧
        ∃ z : Lp X 2 ν, c*‖z‖ ≤ ‖hf.toLp f‖ ∧
          ∀ᵐ x ∂ν, ∀ i, Real.exp (d i)*(a.snd x) i = z x i := by
  let I := N × ZMod M
  let X := EuclideanSpace ℝ I
  let V := finiteTFIMGaussianPotential (M := M) P B h δ
  let ν := gibbsMeasure volume V
  let b := fun i : I => EuclideanSpace.single i (1:ℝ)
  let d := fun a : I => cycleWeightLog l γ δ a.2
  let f := fun x => WithLp.toLp 2 (fun i => Real.exp (d i)*dirD (b i) F x)
  let A := actualWittenMassCoeff P B h δ γ (s^2) l
  have hV : ContDiff ℝ 3 V := actualGaussianPotential_contDiff_all P B h δ 3
  letI := gibbsMeasure_compact (μ := volume) V hV.continuous
  dsimp only
  intro hFLp hf
  obtain ⟨a,ha,hWeak,hTest⟩ := gibbsWitten_gradient_tested volume b V F hV hF s hs hFLp
  obtain ⟨z,hz,hZTest⟩ := actualVectorWitten_mass_tested P B h δ γ c (s^2) l hAvailable (hf.toLp f)
  refine ⟨a,ha,hWeak,z,hz,?_⟩
  let q := fun (j : I) x => (a.snd x) j
  let u := fun j x => Real.exp (d j)*q j x
  let v := fun (j : I) x => z x j
  let g := fun i x => Real.exp (d i)*dirD (b i) F x
  have hq (j : I) : MemLp (q j) 2 ν := euclidLp_component_mem ν a.snd j
  have hu (j : I) : MemLp (u j) 2 ν := (hq j).const_mul _
  have hv (j : I) : MemLp (v j) 2 ν := euclidLp_component_mem ν z j
  have hmQ (j : I) : Measurable (q j) :=
    ((PiLp.continuous_apply 2 (fun _ : I => ℝ) j).measurable.comp (Lp.stronglyMeasurable a.snd).measurable)
  have hmV (j : I) : Measurable (v j) :=
    ((PiLp.continuous_apply 2 (fun _ : I => ℝ) j).measurable.comp (Lp.stronglyMeasurable z).measurable)
  have hZ (i : I) (φ : X → ℝ) (hφ : ContDiff ℝ 3 φ) (hφc : HasCompactSupport φ) :
      (∫ x, v i x*gibbsGenerator b V φ x ∂ν) =
        (∫ x, (-∑ j, A i j x*v j x)*φ x ∂ν) + ∫ x, g i x * φ x ∂ν := by
    have HH := hZTest i φ (hφ.of_le (by norm_num)) hφc
    have hfEq : (∫ x, (hf.toLp f) x i*φ x ∂ν) = ∫ x, g i x*φ x ∂ν := by
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with x hx
      rw [hx]
      rfl
    rw [hfEq] at HH
    exact HH
  have hU (i : I) (φ : X → ℝ) (hφ : ContDiff ℝ 3 φ) (hφc : HasCompactSupport φ) :
      (∫ x, u i x*gibbsGenerator b V φ x ∂ν) =
        (∫ x, (-∑ j, A i j x*u j x)*φ x ∂ν) + ∫ x, g i x * φ x ∂ν := by
    exact testedGradient_tilt ν b V F φ hV hφ hφc i d (s^2) q hq (hTest i φ hφ hφc)
  have HH := gibbsWitten_distributional_same_source volume b V hV A
    (actualWittenMassCoeff_C1 P B h δ γ (s^2) l) c hc
    (fun x p => actualWittenMassCoeff_coercive P B h δ γ (s^2) c
      (sq_nonneg s) l x p (hCoercive x p))
    u v g (fun j => measurable_const.mul (hmQ j)) hmV
    (fun j => (memLp_two_iff_integrable_sq (hu j).aestronglyMeasurable).mp (hu j))
    (fun j => (memLp_two_iff_integrable_sq (hv j).aestronglyMeasurable).mp (hv j)) hU hZ
  exact Filter.eventually_all.mpr HH

#print axioms actualScalarGradient_eq_tiltedInverse

def ActualScalarGradientAvailable {N : Type*} [Fintype N] [DecidableEq N] {M : ℕ} [NeZero M]
    (P : Matrix N N ℝ) (B h : N → ℝ) (δ γ c s : ℝ) (l : ZMod M) : Prop :=
    let I := N × ZMod M
    let X := EuclideanSpace ℝ I
    let V := finiteTFIMGaussianPotential (M := M) P B h δ
    let ν := gibbsMeasure volume V
    let b := fun i : I => EuclideanSpace.single i (1:ℝ)
    letI := gibbsMeasure_compact (μ := volume) V
      (finiteTFIMPotential_contDiff2 (M := M) P B h δ).continuous
    let d := fun a : I => cycleWeightLog l γ δ a.2
    ∀ (F : X → ℝ), ContDiff ℝ 1 F →
      let f := fun x => WithLp.toLp 2 (fun i => Real.exp (d i)*dirD (b i) F x)
      ∀ (hFLp : MemLp F 2 ν) (hf : MemLp f 2 ν),
        ∃ a : WithLp 2 (Lp ℝ 2 ν × Lp X 2 ν),
          a ∈ (LinearMap.range (scaledEnergyGraph (testValueLp (μ := ν))
            (testGradLp (μ := ν) b) s)).topologicalClosure ∧
          (∀ τ : compactC1 (E := X),
            s * ⟪a.fst,testValueLp (μ := ν) τ⟫_ℝ + ⟪a.snd,testGradLp (μ := ν) b τ⟫_ℝ =
              ⟪hFLp.toLp F,testValueLp (μ := ν) τ⟫_ℝ) ∧
          ∃ z : Lp X 2 ν, c*‖z‖ ≤ ‖hf.toLp f‖ ∧
            ∀ᵐ x ∂ν, ∀ i, Real.exp (d i)*(a.snd x) i = z x i

open Filter Set
open scoped Topology Matrix

set_option maxHeartbeats 1500000 in
/-- The actual tilted gradient of the regularized scalar energy resolvent, with
uniform comparison constant fixed by the original signed interaction width. -/
theorem actualTFIM_regularizedScalarGradient {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    (J : Matrix N N ℝ) (hJ : J.IsHermitian) (B h : N → ℝ)
    (hw : interactionWidth J hJ < leastField B)
    (γ : ℝ) (hγ : 0 ≤ γ) (hg : γ < sharpRate J hJ B) :
    ∃ ε > 0, ∃ c > 0, ∃ P : Matrix N N ℝ,
      let Q := J+(ε-interactionMin J hJ) • (1 : Matrix N N ℝ)
      Q.PosDef ∧ P*Q=1 ∧ Q*P=1 ∧
      ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ (M : ℕ) [NeZero M], 1 < M →
        ∀ (l : ZMod M) (s : ℝ), s ≠ 0 → ActualScalarGradientAvailable P B h δ γ c s l := by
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
  intro M _ hM l s hs
  have hCurrent := fun x v => @hR M ‹NeZero M› hM x l v
  have hA := actualTiltedWitten_solve hM P hPT B h (leastField B) δ γ c (s^2)
    hη (leastField_le B) hδ hc (sq_nonneg s) l (fun x z => by
    change c*‖z‖^2 ≤ ⟪euclidMatrixCLM _ z,z⟫_ℝ
    rw [euclidMatrixCLM_inner, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    exact hCurrent x (fun a => z a))
  intro F hF
  exact actualScalarGradient_eq_tiltedInverse P B h δ γ c s l hc hs hCurrent hA F hF

#print axioms actualTFIM_regularizedScalarGradient
end SignedTFIM
