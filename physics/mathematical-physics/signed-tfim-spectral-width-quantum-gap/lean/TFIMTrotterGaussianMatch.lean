import TFIMCycleMatrixTrace
import TFIMActualSlowCovariance
namespace SignedTFIM
open Filter Set MeasureTheory
open scoped Matrix InnerProductSpace Topology
variable {N : Type*} [Fintype N] [DecidableEq N] {M : ℕ} [NeZero M]

def spinSliceStates (σ : N × ZMod M → Bool) : ZMod M → N → Bool :=
  fun k i => σ (i,k)

def spinCycleStatesEquiv : (N × ZMod M → Bool) ≃ (ZMod M → N → Bool) where
  toFun := spinSliceStates
  invFun s := fun p => s p.2 p.1
  left_inv σ := by funext p; cases p; rfl
  right_inv s := rfl

theorem spatialAction_diagonalShift (J : Matrix N N ℝ) (h : N → ℝ) (Λ : ℝ) (s : N → Bool) :
    spatialAction (J+Λ • (1 : Matrix N N ℝ)) h s =
      spatialAction J h s + Λ*(Fintype.card N:ℝ)/2 := by
  unfold spatialAction
  have hTwo i : (∑ j, (J+Λ • (1 : Matrix N N ℝ)) i j*spinZ s i*spinZ s j) =
      (∑ j, J i j*spinZ s i*spinZ s j) + Λ := by
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,add_mul,Finset.sum_add_distrib,
      mul_ite,mul_one,mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    have hSq : spinZ s i * spinZ s i = 1 := by unfold spinZ; cases (s i) <;> norm_num
    rw [mul_assoc,hSq,mul_one]
  simp_rw [hTwo, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,nsmul_eq_mul]
  ring

theorem gaussianReducedSpinAction_shiftSum (J : Matrix N N ℝ) (B h : N → ℝ)
    (δ Λ E : ℝ) (σ : N × ZMod M → Bool) :
    gaussianReducedSpinAction (J+Λ • (1 : Matrix N N ℝ)) B h δ σ
      + (M:ℝ)*δ*(E-Λ*(Fintype.card N:ℝ)/2) =
    ∑ k : ZMod M, (δ*(spatialAction J h (spinSliceStates σ (k+1))+E) +
      ∑ i, trotterTimeCoupling (B i*δ)*spinValue (σ (i,k))*spinValue (σ (i,k+1))) := by
  let Q := J+Λ • (1 : Matrix N N ℝ)
  let T := fun (k : ZMod M) => δ*(spatialAction J h (spinSliceStates σ k)+E)
  have he := Fintype.sum_equiv (Equiv.addRight (1 : ZMod M)) (fun k => T (k+1)) T (fun _ => rfl)
  simp only [Finset.sum_add_distrib]
  change _ = (∑ k, T (k+1)) + _
  rw [he]
  unfold gaussianReducedSpinAction gaussianGlobalOffset gaussianSiteOffset
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib]
  change _ = (∑ k, T k) + _
  have hs (k : ZMod M) : T k =
      (∑ i, δ*h i*spinValue (σ (i,k))) +
      δ/2*(∑ i, ∑ j, Q i j*spinValue (σ (i,k))*spinValue (σ (j,k))) +
      δ*(E-Λ*(Fintype.card N:ℝ)/2) := by
    unfold T
    have hs2 := spatialAction_diagonalShift J h Λ (spinSliceStates σ k)
    change spatialAction Q h (spinSliceStates σ k) = _ at hs2
    rw [show spatialAction J h (spinSliceStates σ k) =
      spatialAction Q h (spinSliceStates σ k)-Λ*(Fintype.card N:ℝ)/2 by rw [hs2]; ring]
    unfold spatialAction spinSliceStates spinZ
    have he₁ : (∑ i, δ*h i*spinValue (σ (i,k))) =
      δ*(∑ i, h i*spinValue (σ (i,k))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => mul_assoc _ _ _)
    rw [he₁]
    simp only [spinValue]
    ring
  simp_rw [hs]
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]
  simp only [Finset.mul_sum]
  ring

theorem cyclicTrotterWeight_eq_gaussianReduced
    (J : Matrix N N ℝ) (B h : N → ℝ) (hB : ∀ i, 0 < B i)
    (δ Λ E : ℝ) (hδ : 0 < δ) (σ : N × ZMod M → Bool) :
    cyclicMatrixWeight (matrixTrotterStep (transverseGenerator B) (spatialGenerator J h+E • 1) δ)
      (spinSliceStates σ) =
      ((∏ i, spinTransferScalar (B i*δ))^M*Real.exp ((M:ℝ)*δ*(E-Λ*(Fintype.card N:ℝ)/2))) *
        Real.exp (gaussianReducedSpinAction (J+Λ • 1) B h δ σ) := by
  unfold cyclicMatrixWeight
  simp_rw [tfim_trotterStep_ising_kernel J h B hB E δ hδ]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,ZMod.card,← Real.exp_sum]
  change _ * Real.exp (∑ k : ZMod M, (δ*(spatialAction J h (spinSliceStates σ (k+1))+E) +
    ∑ i, trotterTimeCoupling (B i*δ)*spinValue (σ (i,k))*spinValue (σ (i,k+1)))) = _
  rw [← gaussianReducedSpinAction_shiftSum J B h δ Λ E σ, Real.exp_add]
  ring

#print axioms cyclicTrotterWeight_eq_gaussianReduced

set_option maxHeartbeats 1500000 in
theorem actualTrotter_gaussian_pair_ratio
    (J P : Matrix N N ℝ) (B h : N → ℝ) (hB : ∀ i, 0 < B i)
    (δ Λ E : ℝ) (hδ : 0 < δ) (hP : Pᵀ=P)
    (hPQ : P*(J+Λ • (1 : Matrix N N ℝ))=1) (n m : ℕ)
    (F G : (N → Bool) → ℝ)
    (hI : Integrable (fun x : EuclideanSpace ℝ (N × ZMod ((n+1)+(m+1))) =>
      Real.exp (-actualQuadraticPart P x)) volume) :
    let M' := (n+1)+(m+1)
    let A := matrixTrotterStep (transverseGenerator B) (spatialGenerator J h+E • 1) δ
    let ν := gibbsMeasure volume (finiteTFIMGaussianPotential (M := M') P B h δ)
    let f := fun σ => timeSliceObservable (M := M') (n+1:ℕ) F σ * timeSliceObservable 0 G σ
    0 < (ν Set.univ).toReal ∧
      (∫ x, gaussianObservableMean B h δ f x ∂ν)/(ν Set.univ).toReal =
        (A^(n+1)*Matrix.diagonal F*A^(m+1)*Matrix.diagonal G).trace / (A^M').trace := by
  let M' := (n+1)+(m+1)
  let Q := J+Λ • (1 : Matrix N N ℝ)
  let A := matrixTrotterStep (transverseGenerator B) (spatialGenerator J h+E • 1) δ
  let W := fun σ : N × ZMod M' → Bool => Real.exp (gaussianReducedSpinAction Q B h δ σ)
  let f := fun σ => timeSliceObservable (M := M') (n+1:ℕ) F σ*timeSliceObservable 0 G σ
  let Z := ∑ σ, W σ
  let V := finiteTFIMGaussianPotential (M := M') P B h δ
  let ν := gibbsMeasure volume V
  let X := EuclideanSpace ℝ (N × ZMod M')
  let K := ∫ x : X, Real.exp (-actualQuadraticPart P x)
  let D := (∏ i, spinTransferScalar (B i*δ))^M'*Real.exp ((M':ℝ)*δ*(E-Λ*(Fintype.card N:ℝ)/2))
  let Y := ∑ σ, f σ*W σ
  have hZ : 0 < Z := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hD : 0 < D := by
    unfold D spinTransferScalar
    exact mul_pos (pow_pos (Finset.prod_pos (fun i _ =>
      mul_pos (Real.cosh_pos _) (Real.exp_pos _))) _) (Real.exp_pos _)
  have hQc : Continuous (actualQuadraticPart (M := M') P) := by unfold actualQuadraticPart quadratic; fun_prop
  have hK : 0 < K := integral_pos_of_integrable_nonneg_nonzero (x := (0:X))
    (Real.continuous_exp.comp hQc.neg) hI (fun _ => (Real.exp_pos _).le) (Real.exp_pos _).ne'
  have hNum : (∫ x, gaussianObservableMean B h δ f x ∂ν) = Y*K :=
    actualGaussianSpin_integral_reduced P Q hP hPQ B h δ hδ.le f hI
  have hOne (x : X) : gaussianObservableMean B h δ (fun _ => 1) x = 1 := by
    unfold gaussianObservableMean affineSpinMean
    simp only [mul_one]
    change affineSpinZ _ _ _ / affineSpinZ _ _ _ = _
    exact div_self (affineSpinZ_pos _ _ _).ne'
  have hDen : (ν Set.univ).toReal = Z*K := by
    have hh := actualGaussianSpin_integral_reduced P Q hP hPQ B h δ hδ.le
      (fun (_ : N × ZMod M' → Bool) => (1:ℝ)) hI
    simp only [hOne,integral_const,smul_eq_mul,mul_one,one_mul,Measure.real] at hh
    exact hh
  have hTrNum : (A^(n+1)*Matrix.diagonal F*A^(m+1)*Matrix.diagonal G).trace = D*Y := by
    rw [trace_mul_diagonal_cut,Finset.mul_sum]
    let e := spinCycleStatesEquiv (N := N) (M := M')
    refine (Fintype.sum_equiv e
      (fun σ => D*(f σ*W σ))
      (fun s => cyclicMatrixWeight A s*(F (s (n+1:ℕ))*G (s 0))) (fun σ => ?_)).symm
    change D*(f σ*W σ) = cyclicMatrixWeight A (spinSliceStates σ) * (F (spinSliceStates σ _) * G (spinSliceStates σ _))
    rw [cyclicTrotterWeight_eq_gaussianReduced J B h hB δ Λ E hδ]
    change D*(f σ*W σ) = (D*W σ)*(f σ)
    ring
  have hTrDen : (A^M').trace = D*Z := by
    have hTrace := trace_mul_diagonal_cut A n m (fun _ => (1:ℝ)) (fun _ => (1:ℝ))
    simp only [Matrix.diagonal_one,mul_one, ← pow_add,one_mul] at hTrace
    rw [show M'=(n+1)+(m+1) from rfl,hTrace,Finset.mul_sum]
    let e := spinCycleStatesEquiv (N := N) (M := M')
    refine (Fintype.sum_equiv e (fun σ => D*W σ) (cyclicMatrixWeight A) (fun σ => ?_)).symm
    exact (cyclicTrotterWeight_eq_gaussianReduced J B h hB δ Λ E hδ σ).symm
  change 0 < (ν Set.univ).toReal ∧
    (∫ x, gaussianObservableMean B h δ f x ∂ν)/(ν Set.univ).toReal =
      (A^(n+1)*Matrix.diagonal F*A^(m+1)*Matrix.diagonal G).trace/(A^M').trace
  rw [hNum,hDen,hTrNum,hTrDen]
  refine ⟨mul_pos hZ hK,?_⟩
  field_simp [hD.ne',hZ.ne',hK.ne']

#print axioms actualTrotter_gaussian_pair_ratio

theorem actualQuadratic_integrable_shift {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    {M : ℕ} [NeZero M]
    (J P : Matrix N N ℝ) (hJ : J.IsHermitian) (ε : ℝ) (hε : 0 < ε)
    (hPQ : P*(J+(ε-interactionMin J hJ) • (1 : Matrix N N ℝ))=1) :
    Integrable (fun x : EuclideanSpace ℝ (N × ZMod M) =>
      Real.exp (-actualQuadraticPart P x)) volume := by
  let Q := J+(ε-interactionMin J hJ) • (1 : Matrix N N ℝ)
  obtain ⟨hW, _, P', hP'Q, hQP', hLow⟩ := shiftedInteraction_positive_and_inv_lower J hJ ε hε
  have he : P=P' := by
    change P*Q=1 at hPQ
    change Q*P'=1 at hQP'
    calc
      P = P*(Q*P') := by rw [hQP',mul_one]
      _ = P' := by rw [← Matrix.mul_assoc,hPQ,one_mul]
  let a := (interactionWidth J hJ+ε)⁻¹/2
  have ha : 0 < a := by unfold a; positivity
  have hL (x : EuclideanSpace ℝ (N × ZMod M)) : a*‖x‖^2 ≤ actualQuadraticPart P x := by
    have hh := sameTime_psd_shift_lower P' (interactionWidth J hJ+ε)⁻¹ hLow (fun j => x j)
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs,sq_abs]
    unfold a actualQuadraticPart
    rw [he]
    linarith
  have hc : Continuous (actualQuadraticPart (M := M) P) := by unfold actualQuadraticPart quadratic; fun_prop
  apply (integrable_radialGaussian a ha).mono (Real.continuous_exp.comp hc.neg).aestronglyMeasurable
  filter_upwards with x
  change |Real.exp (-actualQuadraticPart P x)| ≤ |Real.exp (-a * ‖x‖^2)|
  simp only [abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
  linarith [hL x]

set_option maxHeartbeats 1500000 in
theorem actualTrotter_gaussian_connected
    (J P : Matrix N N ℝ) (B h : N → ℝ) (hB : ∀ i, 0 < B i)
    (δ Λ E : ℝ) (hδ : 0 < δ) (hP : Pᵀ=P)
    (hPQ : P*(J+Λ • (1 : Matrix N N ℝ))=1) (n m : ℕ)
    (F : (N → Bool) → ℝ)
    (hI : Integrable (fun x : EuclideanSpace ℝ (N × ZMod ((n+1)+(m+1))) =>
      Real.exp (-actualQuadraticPart P x)) volume) :
    let M' := (n+1)+(m+1)
    let ν := gibbsMeasure volume (finiteTFIMGaussianPotential (M := M') P B h δ)
    let Z := (ν Set.univ).toReal
    let f0 := timeSliceObservable (M := M') 0 F
    let f1 := timeSliceObservable (M := M') (n+1:ℕ) F
    trotterTraceCovariance (transverseGenerator B) (spatialGenerator J h+E • 1) F δ (n+1) (m+1) =
      (∫ x, gaussianObservableMean B h δ (fun σ => f1 σ*f0 σ) x ∂ν)/Z -
        ((∫ x, gaussianObservableMean B h δ f1 x ∂ν)/Z) *
          ((∫ x, gaussianObservableMean B h δ f0 x ∂ν)/Z) := by
  let M' := (n+1)+(m+1)
  let ν := gibbsMeasure volume (finiteTFIMGaussianPotential (M := M') P B h δ)
  let Z := (ν Set.univ).toReal
  let f0 := timeSliceObservable (M := M') 0 F
  let f1 := timeSliceObservable (M := M') (n+1:ℕ) F
  let A := matrixTrotterStep (transverseGenerator B) (spatialGenerator J h+E • 1) δ
  let D := Matrix.diagonal F
  obtain ⟨_,hBoth⟩ := actualTrotter_gaussian_pair_ratio J P B h hB δ Λ E hδ hP hPQ n m F F hI
  obtain ⟨_,hRight⟩ := actualTrotter_gaussian_pair_ratio J P B h hB δ Λ E hδ hP hPQ n m (fun _ => 1) F hI
  obtain ⟨_,hLeft⟩ := actualTrotter_gaussian_pair_ratio J P B h hB δ Λ E hδ hP hPQ n m F (fun _ => 1) hI
  have hL : (A^(n+1)*D*A^(m+1)).trace = (A^M'*D).trace := by
    rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,← pow_add]
    rw [show m+1+(n+1)=M' by unfold M'; omega]
  have h1 : (∫ x, gaussianObservableMean B h δ f1 x ∂ν)/Z = (A^M'*D).trace/(A^M').trace := by
    simpa [timeSliceObservable, Matrix.diagonal_one, D,A,ν,Z,f1,hL] using hLeft
  have h0 : (∫ x, gaussianObservableMean B h δ f0 x ∂ν)/Z = (A^M'*D).trace/(A^M').trace := by
    simpa [timeSliceObservable, Matrix.diagonal_one, ← pow_add, D,A,ν,Z,f0] using hRight
  change (A^(n+1)*D*A^(m+1)*D).trace/(A^M').trace -
      ((A^M'*D).trace/(A^M').trace)^2 =
    (∫ x, gaussianObservableMean B h δ (fun σ => f1 σ*f0 σ) x ∂ν)/Z -
      ((∫ x, gaussianObservableMean B h δ f1 x ∂ν)/Z) *
        ((∫ x, gaussianObservableMean B h δ f0 x ∂ν)/Z)
  rw [h1,h0,hBoth,pow_two]

#print axioms actualTrotter_gaussian_connected
end SignedTFIM
