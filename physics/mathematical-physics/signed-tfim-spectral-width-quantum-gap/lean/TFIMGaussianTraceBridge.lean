import TFIMActualDrift
import TFIMWittenTiltedGradient
namespace SignedTFIM
open MeasureTheory Filter Set
open scoped InnerProductSpace Matrix
variable {E S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype S] [Nonempty S]

theorem quadraticShift_selfAdjoint (A : E →L[ℝ] E)
    (hA : ∀ x y, ⟪A x,y⟫_ℝ = ⟪A y,x⟫_ℝ) (x y : E) :
    ⟪A (x-y),x-y⟫_ℝ / 2 =
      ⟪A x,x⟫_ℝ/2 - ⟪A y,x⟫_ℝ + ⟪A y,y⟫_ℝ/2 := by
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,hA x y]
  ring

theorem integral_gaussianShift_linear
    (μ : Measure E) [SFinite μ] [μ.IsAddHaarMeasure] (A : E →L[ℝ] E)
    (hA : ∀ x y, ⟪A x,y⟫_ℝ = ⟪A y,x⟫_ℝ) (a : ℝ) (y : E) :
    (∫ x, Real.exp (-(⟪A x,x⟫_ℝ/2) + a + ⟪A y,x⟫_ℝ) ∂μ) =
      Real.exp (a+⟪A y,y⟫_ℝ/2) * ∫ x, Real.exp (-(⟪A x,x⟫_ℝ/2)) ∂μ := by
  have H (x : E) : Real.exp (-(⟪A x,x⟫_ℝ/2)+a+⟪A y,x⟫_ℝ) =
      Real.exp (a+⟪A y,y⟫_ℝ/2)*Real.exp (-(⟪A (x-y),x-y⟫_ℝ/2)) := by
    rw [← Real.exp_add,quadraticShift_selfAdjoint A hA]
    congr 1
    ring
  simp_rw [H]
  rw [integral_const_mul]
  exact congrArg (fun v : ℝ => Real.exp (a+⟪A y,y⟫_ℝ/2)*v)
    (by simpa only [sub_eq_add_neg] using (integral_add_right_eq_self
      (μ := μ) (fun x => Real.exp (-(⟪A x,x⟫_ℝ/2))) (-y)))

theorem integrable_gaussianShift_linear
    (μ : Measure E) [SFinite μ] [μ.IsAddHaarMeasure] (A : E →L[ℝ] E)
    (hA : ∀ x y, ⟪A x,y⟫_ℝ = ⟪A y,x⟫_ℝ) (a : ℝ) (y : E)
    (hI : Integrable (fun x => Real.exp (-(⟪A x,x⟫_ℝ/2))) μ) :
    Integrable (fun x => Real.exp (-(⟪A x,x⟫_ℝ/2)+a+⟪A y,x⟫_ℝ)) μ := by
  have hT : Integrable (fun x => Real.exp (-(⟪A (x-y),x-y⟫_ℝ/2))) μ := by
    simpa only [sub_eq_add_neg] using hI.comp_add_right (-y)
  convert hT.const_mul (Real.exp (a+⟪A y,y⟫_ℝ/2)) using 1
  funext x
  rw [← Real.exp_add,quadraticShift_selfAdjoint A hA]
  congr 1
  ring

/-- Integrating the genuine conditional mean against its unnormalized Gaussian
field cancels the spin partition. The Gaussian factor is common to every spin. -/
theorem gaussianMixture_integral_finiteSpin
    (μ : Measure E) [SFinite μ] [μ.IsAddHaarMeasure] (A : E →L[ℝ] E)
    (hA : ∀ x y, ⟪A x,y⟫_ℝ = ⟪A y,x⟫_ℝ) (offset : S → ℝ) (y : S → E)
    (hI : Integrable (fun x => Real.exp (-(⟪A x,x⟫_ℝ/2))) μ) (F : S → ℝ) :
    let V := fun x => ⟪A x,x⟫_ℝ/2 - Real.log (affineSpinZ offset (fun j => A (y j)) x)
    (∫ x, affineSpinMean offset (fun j => A (y j)) F x ∂gibbsMeasure μ V) =
      (∑ j, F j*Real.exp (offset j+⟪A (y j),y j⟫_ℝ/2)) *
        ∫ x, Real.exp (-(⟪A x,x⟫_ℝ/2)) ∂μ := by
  let V := fun x => ⟪A x,x⟫_ℝ/2 - Real.log (affineSpinZ offset (fun j => A (y j)) x)
  have hZ : Continuous (affineSpinZ offset (fun j => A (y j))) := by
    unfold affineSpinZ affineSpinWeight
    exact continuous_finset_sum _ (fun j _ =>
      Real.continuous_exp.comp (continuous_const.add (continuous_const.inner continuous_id)))
  have hV : Continuous V := (A.continuous.inner continuous_id).div_const _ |>.sub
    (hZ.log (fun x => (affineSpinZ_pos _ _ x).ne'))
  change (∫ x, affineSpinMean offset (fun j => A (y j)) F x ∂gibbsMeasure μ V) = _
  rw [gibbs_integral_eq μ V _ hV]
  have he (x : E) : affineSpinMean offset (fun j => A (y j)) F x * gibbsWeight V x =
      ∑ j, F j * Real.exp (-(⟪A x,x⟫_ℝ/2)+offset j+⟪A (y j),x⟫_ℝ) := by
    let Z := affineSpinZ offset (fun j => A (y j)) x
    have hZp : 0 < Z := affineSpinZ_pos _ _ _
    unfold affineSpinMean gibbsWeight V
    change ((∑ j, affineSpinWeight offset (fun j => A (y j)) x j * F j) / Z) *
      Real.exp (-(⟪A x,x⟫_ℝ/2-Real.log Z)) = _
    rw [show -(⟪A x,x⟫_ℝ/2-Real.log Z) = -(⟪A x,x⟫_ℝ/2)+Real.log Z by ring,
      Real.exp_add,Real.exp_log hZp]
    rw [show ∀ t w : ℝ, (t/Z)*(w*Z)=t*w by intro t w; field_simp]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    unfold affineSpinWeight
    simp only [Real.exp_add]
    ring
  simp_rw [he]
  have hn (j : S) := (integrable_gaussianShift_linear μ A hA (offset j) (y j) hI).const_mul (F j)
  rw [integral_finset_sum _ (fun j _ => hn j),Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul,integral_gaussianShift_linear μ A hA]
  ring

#print axioms gaussianMixture_integral_finiteSpin

variable {N : Type*} [Fintype N] [DecidableEq N] {M : ℕ} [NeZero M]

theorem blockSameTime_action (P : Matrix N N ℝ) (x : EuclideanSpace ℝ (N × ZMod M))
    (i : N) (k : ZMod M) :
    euclidMatrixCLM (sameTimeOperator P) x (i,k) = ∑ a : N, P i a*x (a,k) := by
  rw [euclidMatrixCLM_component]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  simp [sameTimeOperator,ite_mul,Finset.sum_ite_eq]

theorem blockSameTime_inverse_action (P Q : Matrix N N ℝ) (hPQ : P*Q=1)
    (x : EuclideanSpace ℝ (N × ZMod M)) :
    euclidMatrixCLM (sameTimeOperator P) (euclidMatrixCLM (sameTimeOperator Q) x) = x := by
  apply WithLp.ofLp_injective
  funext i
  change euclidMatrixCLM (sameTimeOperator P) (euclidMatrixCLM (sameTimeOperator Q) x) (i.1,i.2) = _
  simp only [blockSameTime_action,Finset.mul_sum]
  rw [Finset.sum_comm]
  have he (a : N) : (∑ j : N, P i.1 j*(Q j a*x (a,i.2))) = (P*Q) i.1 a*x (a,i.2) := by
    rw [Matrix.mul_apply,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun j _ => (mul_assoc _ _ _).symm)
  simp_rw [he,hPQ,Matrix.one_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rfl

theorem blockSameTime_selfAdjoint (P : Matrix N N ℝ) (hP : Pᵀ=P)
    (x y : EuclideanSpace ℝ (N × ZMod M)) :
    ⟪euclidMatrixCLM (sameTimeOperator P) x,y⟫_ℝ =
      ⟪euclidMatrixCLM (sameTimeOperator P) y,x⟫_ℝ := by
  let W := (sameTimeOperator P : Matrix (N × ZMod M) (N × ZMod M) ℝ)
  change ⟪euclidMatrixCLM W x,y⟫_ℝ = ⟪euclidMatrixCLM W y,x⟫_ℝ
  rw [PiLp.inner_apply,PiLp.inner_apply]
  change (∑ i, y i*euclidMatrixCLM W x i) = ∑ i, x i*euclidMatrixCLM W y i
  simp only [euclidMatrixCLM_component,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hSym : W j i = W i j := by
    have hh : P j.1 i.1 = P i.1 j.1 := congrArg (fun T : Matrix N N ℝ => T i.1 j.1) hP
    by_cases ht : i.2 = j.2
    · simp [W,sameTimeOperator,ht,hh]
    · simp [W,sameTimeOperator,ht,Ne.symm ht]
  rw [hSym]
  ring

/-- Integrated actual conditional observable on the finite space-time torus.
The cyclic temporal plus longitudinal action is the original spin offset;
the remaining quadratic finite-spin interaction is the exact matrix inverse. -/
theorem actualGaussianSpin_integral (P Q : Matrix N N ℝ) (hP : Pᵀ=P) (hPQ : P*Q=1)
    (B h : N → ℝ) (δ : ℝ) (F : (N × ZMod M → Bool) → ℝ)
    (hI : Integrable (fun x : EuclideanSpace ℝ (N × ZMod M) =>
      Real.exp (-actualQuadraticPart (M := M) P x)) volume) :
    let V := finiteTFIMGaussianPotential (M := M) P B h δ
    let A := euclidMatrixCLM (sameTimeOperator P : Matrix (N × ZMod M) (N × ZMod M) ℝ)
    let xσ := fun σ : N × ZMod M → Bool =>
      euclidMatrixCLM (sameTimeOperator Q) (gaussianGlobalFeature δ σ)
    (∫ x, gaussianObservableMean B h δ F x ∂gibbsMeasure volume V) =
      (∑ σ, F σ*Real.exp (gaussianGlobalOffset B h δ σ+⟪A (xσ σ),xσ σ⟫_ℝ/2)) *
        ∫ x, Real.exp (-actualQuadraticPart (M := M) P x) := by
  let A := euclidMatrixCLM (sameTimeOperator P : Matrix (N × ZMod M) (N × ZMod M) ℝ)
  let y := fun σ : N × ZMod M → Bool =>
    euclidMatrixCLM (sameTimeOperator Q) (gaussianGlobalFeature δ σ)
  have hFeature : (fun σ => A (y σ)) = gaussianGlobalFeature δ := by
    funext σ
    exact blockSameTime_inverse_action P Q hPQ _
  have hQuad (x : EuclideanSpace ℝ (N × ZMod M)) : ⟪A x,x⟫_ℝ/2 = actualQuadraticPart (M := M) P x := by
    rw [euclidMatrixCLM_inner]
    rfl
  have hInt : Integrable (fun x => Real.exp (-(⟪A x,x⟫_ℝ/2))) volume := by simpa only [hQuad] using hI
  have H := gaussianMixture_integral_finiteSpin volume A (blockSameTime_selfAdjoint P hP)
    (gaussianGlobalOffset B h δ) y hInt F
  change (∫ x, gaussianObservableMean B h δ F x ∂gibbsMeasure volume
      (finiteTFIMGaussianPotential (M := M) P B h δ)) =
      (∑ σ, F σ*Real.exp (gaussianGlobalOffset B h δ σ+⟪A (y σ),y σ⟫_ℝ/2)) *
        ∫ x, Real.exp (-actualQuadraticPart (M := M) P x)
  conv_rhs =>
    rw [← show (∫ x, Real.exp (-(⟪A x,x⟫_ℝ/2))) = ∫ x, Real.exp (-actualQuadraticPart (M := M) P x)
      by simp only [hQuad]]
  change (∫ x, affineSpinMean (gaussianGlobalOffset B h δ) (gaussianGlobalFeature δ) F x
    ∂gibbsMeasure volume (finiteTFIMGaussianPotential (M := M) P B h δ)) = _
  rw [actualPotential_globalPartition]
  have hV : (fun x => actualQuadraticPart (M := M) P x -
      Real.log (affineSpinZ (gaussianGlobalOffset B h δ) (gaussianGlobalFeature δ) x)) =
    (fun x => ⟪A x,x⟫_ℝ/2 - Real.log (affineSpinZ (gaussianGlobalOffset B h δ) (fun σ => A (y σ)) x)) := by
    simp only [hQuad,hFeature]
  rw [hV, ← hFeature]
  exact H

#print axioms actualGaussianSpin_integral

theorem gaussianGlobalFeature_interactionEnergy (Q : Matrix N N ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (σ : N × ZMod M → Bool) :
    ⟪gaussianGlobalFeature δ σ, euclidMatrixCLM (sameTimeOperator Q) (gaussianGlobalFeature δ σ)⟫_ℝ/2 =
      δ/2*∑ k : ZMod M, ∑ i : N, ∑ j : N, Q i j*spinValue (σ (i,k))*spinValue (σ (j,k)) := by
  let x := gaussianGlobalFeature δ σ
  rw [PiLp.inner_apply]
  change (∑ i : N × ZMod M, (euclidMatrixCLM (sameTimeOperator Q) x i)*x i)/2 = _
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [blockSameTime_action,Finset.sum_mul]
  have hExp (i j : N) (k : ZMod M) :
      Q i j*x (j,k)*x (i,k) = δ*(Q i j*spinValue (σ (i,k))*spinValue (σ (j,k))) := by
    change _ = _
    unfold x gaussianGlobalFeature
    simp only [PiLp.toLp_apply]
    calc
      _ = (Real.sqrt δ)^2*(Q i j*spinValue (σ (i,k))*spinValue (σ (j,k))) := by ring
      _ = _ := by rw [Real.sq_sqrt hδ]
  simp_rw [hExp, ← Finset.mul_sum]
  ring

noncomputable def gaussianReducedSpinAction (Q : Matrix N N ℝ) (B h : N → ℝ) (δ : ℝ)
    (σ : N × ZMod M → Bool) : ℝ :=
  gaussianGlobalOffset B h δ σ +
    δ/2*∑ k : ZMod M, ∑ i : N, ∑ j : N, Q i j*spinValue (σ (i,k))*spinValue (σ (j,k))

theorem actualGaussianSpin_integral_reduced (P Q : Matrix N N ℝ) (hP : Pᵀ=P) (hPQ : P*Q=1)
    (B h : N → ℝ) (δ : ℝ) (hδ : 0 ≤ δ) (F : (N × ZMod M → Bool) → ℝ)
    (hI : Integrable (fun x : EuclideanSpace ℝ (N × ZMod M) =>
      Real.exp (-actualQuadraticPart P x)) volume) :
    (∫ x, gaussianObservableMean B h δ F x ∂gibbsMeasure volume
        (finiteTFIMGaussianPotential (M := M) P B h δ)) =
      (∑ σ, F σ*Real.exp (gaussianReducedSpinAction Q B h δ σ)) *
        ∫ x, Real.exp (-actualQuadraticPart (M := M) P x) := by
  rw [actualGaussianSpin_integral P Q hP hPQ B h δ F hI]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  rw [blockSameTime_inverse_action P Q hPQ, gaussianGlobalFeature_interactionEnergy Q δ hδ]
  rfl

#print axioms actualGaussianSpin_integral_reduced
end SignedTFIM
