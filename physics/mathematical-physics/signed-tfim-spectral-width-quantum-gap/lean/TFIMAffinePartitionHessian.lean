import TFIMFiniteGibbsMass
import TFIMWeightedDiffusionCore
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.LinearMap

namespace SignedTFIM
open scoped InnerProductSpace

variable {E S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype S] [Nonempty S]

noncomputable def affineSpinWeight (c : S → ℝ) (v : S → E) (x : E) (j : S) :=
  Real.exp (c j + ⟪v j, x⟫_ℝ)

noncomputable def affineSpinZ (c : S → ℝ) (v : S → E) (x : E) :=
  ∑ j, affineSpinWeight c v x j

noncomputable def affineSpinMean (c : S → ℝ) (v : S → E) (a : S → ℝ) (x : E) :=
  (∑ j, affineSpinWeight c v x j * a j) / affineSpinZ c v x

theorem affineSpinZ_pos (c : S → ℝ) (v : S → E) (x : E) : 0 < affineSpinZ c v x :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

omit [Fintype S] [Nonempty S] in
theorem affineSpinWeight_hasFDerivAt (c : S → ℝ) (v : S → E) (x : E) (j : S) :
    HasFDerivAt (fun y => affineSpinWeight c v y j)
      (affineSpinWeight c v x j • innerSL ℝ (v j)) x := by
  exact ((innerSL ℝ (v j)).hasFDerivAt.const_add (c j)).exp

omit [Nonempty S] in
theorem affineSpinZ_hasFDerivAt (c : S → ℝ) (v : S → E) (x : E) :
    HasFDerivAt (affineSpinZ c v) (∑ j, affineSpinWeight c v x j • innerSL ℝ (v j)) x :=
  HasFDerivAt.fun_sum (fun j _ => affineSpinWeight_hasFDerivAt c v x j)

theorem logAffineSpinZ_dirD (c : S → ℝ) (v : S → E) (x u : E) :
    dirD u (fun y => Real.log (affineSpinZ c v y)) x =
      affineSpinMean c v (fun j => ⟪v j, u⟫_ℝ) x := by
  rw [dirD, ((affineSpinZ_hasFDerivAt c v x).log (affineSpinZ_pos c v x).ne').fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, innerSL_apply,
    smul_eq_mul, affineSpinMean]
  ring

theorem affineSpinMean_dirD (c : S → ℝ) (v : S → E) (a : S → ℝ) (x u : E) :
    dirD u (affineSpinMean c v a) x =
      affineSpinMean c v (fun j => a j * ⟪v j, u⟫_ℝ) x -
        affineSpinMean c v a x * affineSpinMean c v (fun j => ⟪v j, u⟫_ℝ) x := by
  have hnum :
      HasFDerivAt (fun x => ∑ j, affineSpinWeight c v x j * a j)
        (∑ j, a j • (affineSpinWeight c v x j • innerSL ℝ (v j))) x :=
    HasFDerivAt.fun_sum (fun j _ => (affineSpinWeight_hasFDerivAt c v x j).mul_const (a j))
  have hInv := (hasDerivAt_inv (affineSpinZ_pos c v x).ne').comp_hasFDerivAt x
    (affineSpinZ_hasFDerivAt c v x)
  have h := hnum.fun_mul hInv
  simp only [Function.comp_apply] at h
  unfold dirD affineSpinMean
  simp_rw [div_eq_mul_inv]
  rw [h.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
    smul_eq_mul, innerSL_apply]
  have hs : (∑ j, a j * (affineSpinWeight c v x j * ⟪v j, u⟫_ℝ)) =
      ∑ j, affineSpinWeight c v x j * (a j * ⟪v j, u⟫_ℝ) := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hs]
  field_simp [(affineSpinZ_pos c v x).ne] ; ring

theorem logAffineSpinZ_mixedHessian (c : S → ℝ) (v : S → E) (x u w : E) :
    dirD w (dirD u (fun y => Real.log (affineSpinZ c v y))) x =
      affineSpinMean c v (fun j => ⟪v j,u⟫_ℝ * ⟪v j,w⟫_ℝ) x -
        affineSpinMean c v (fun j => ⟪v j,u⟫_ℝ) x * affineSpinMean c v (fun j => ⟪v j,w⟫_ℝ) x := by
  rw [show dirD u (fun y => Real.log (affineSpinZ c v y)) =
      affineSpinMean c v (fun j => ⟪v j,u⟫_ℝ) from funext (fun y => logAffineSpinZ_dirD c v y u)]
  exact affineSpinMean_dirD c v _ x w

noncomputable def gaussianSiteOffset {N : Type*} {M : ℕ} [NeZero M]
    (B h : N → ℝ) (δ : ℝ) (i : N) (σ : ZMod M → Bool) : ℝ :=
  ∑ k : ZMod M, (trotterTimeCoupling (B i * δ) * spinValue (σ k) * spinValue (σ (k+1)) +
      δ*h i*spinValue (σ k))

noncomputable def gaussianSiteFeature {N : Type*} [Fintype N] [DecidableEq N] {M : ℕ} [NeZero M]
    (δ : ℝ) (i : N) (σ : ZMod M → Bool) : EuclideanSpace ℝ (N × ZMod M) :=
  WithLp.toLp 2 (fun a : N × ZMod M => if a.1 = i then Real.sqrt δ * spinValue (σ a.2) else 0)

theorem gaussianSitePartition_affine {N : Type*} [Fintype N] [DecidableEq N] {M : ℕ} [NeZero M]
    (B h : N → ℝ) (δ : ℝ) (i : N) (x : EuclideanSpace ℝ (N × ZMod M)) :
    gaussianSitePartition B h δ (fun j => x j) i =
      affineSpinZ (gaussianSiteOffset B h δ i) (gaussianSiteFeature δ i) x := by
  unfold gaussianSitePartition affineSpinZ affineSpinWeight
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  unfold gaussianSiteOffset gaussianSiteFeature
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [RCLike.inner_apply, conj_trivial]
  have hterm (j : N) (k : ZMod M) :
      x (j,k) * (WithLp.toLp 2 (fun a : N × ZMod M => if a.1 = i then Real.sqrt δ * spinValue (σ a.2) else 0) (j,k)) =
        if j = i then x (j,k) * (Real.sqrt δ * spinValue (σ k)) else 0 := by
    simp only [PiLp.toLp_apply]
    by_cases hj : j = i <;> simp [hj]
  simp_rw [hterm, Finset.sum_ite_irrel]
  simp only [Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

omit [Nonempty S] in
theorem affineSpinMean_scale (c : S → ℝ) (v : S → E) (a : S → ℝ) (x : E) (s : ℝ) :
    affineSpinMean c v (fun j => s*a j) x = s * affineSpinMean c v a x := by
  unfold affineSpinMean
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem gaussianSiteFeature_single {N : Type*} [Fintype N] [DecidableEq N] {M : ℕ} [NeZero M]
    (δ : ℝ) (i : N) (σ : ZMod M → Bool) (a : N × ZMod M) :
    ⟪gaussianSiteFeature δ i σ, EuclideanSpace.single a (1:ℝ)⟫_ℝ =
      if a.1 = i then Real.sqrt δ * spinValue (σ a.2) else 0 := by
  rw [EuclideanSpace.inner_single_right]
  simp [gaussianSiteFeature, PiLp.toLp_apply]

noncomputable def gaussianSiteMoment {N : Type*} [Fintype N] [DecidableEq N] {M : ℕ} [NeZero M]
    (B h : N → ℝ) (δ : ℝ) (i : N) (x : EuclideanSpace ℝ (N × ZMod M))
    (a : (ZMod M → Bool) → ℝ) :=
  affineSpinMean (gaussianSiteOffset B h δ i) (gaussianSiteFeature δ i) a x

theorem gaussianSiteLog_actualHessian {N : Type*} [Fintype N] [DecidableEq N]
    {M : ℕ} [NeZero M] (B h : N → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (i : N) (a b : N × ZMod M) (x : EuclideanSpace ℝ (N × ZMod M)) :
    dirD (EuclideanSpace.single b (1:ℝ))
      (dirD (EuclideanSpace.single a (1:ℝ)) (fun x => Real.log (gaussianSitePartition B h δ (fun j => x j) i))) x =
      if a.1 = i ∧ b.1 = i then δ *
        (gaussianSiteMoment B h δ i x (fun σ => spinValue (σ a.2)*spinValue (σ b.2)) -
          gaussianSiteMoment B h δ i x (fun σ => spinValue (σ a.2)) *
          gaussianSiteMoment B h δ i x (fun σ => spinValue (σ b.2)))
      else 0 := by
  simp_rw [gaussianSitePartition_affine B h δ i]
  rw [logAffineSpinZ_mixedHessian]
  simp_rw [gaussianSiteFeature_single]
  by_cases hi : a.1 = i <;> by_cases hj : b.1 = i
  · simp only [hi,hj,true_and,if_true,gaussianSiteMoment]
    rw [show (fun σ : ZMod M → Bool => Real.sqrt δ * spinValue (σ a.2) *
          (Real.sqrt δ * spinValue (σ b.2))) =
        (fun σ => δ * (spinValue (σ a.2) * spinValue (σ b.2))) by
      funext σ
      calc
        _ = (Real.sqrt δ)^2 * (spinValue (σ a.2) * spinValue (σ b.2)) := by ring
        _ = _ := by rw [Real.sq_sqrt hδ]]
    rw [affineSpinMean_scale, affineSpinMean_scale, affineSpinMean_scale]
    have H := Real.sq_sqrt hδ
    linear_combination -(affineSpinMean (gaussianSiteOffset B h δ i) (gaussianSiteFeature δ i)
      (fun σ => spinValue (σ a.2)) x *
      affineSpinMean (gaussianSiteOffset B h δ i) (gaussianSiteFeature δ i)
      (fun σ => spinValue (σ b.2)) x) * H
  all_goals simp [hi,hj,affineSpinMean]

theorem quadratic_finite_dirD {I : Type*} [Fintype I] (P : Matrix I I ℝ)
    (x u : EuclideanSpace ℝ I) :
    dirD u (fun y : EuclideanSpace ℝ I => quadratic P (fun j => y j)) x =
      ∑ j, ∑ k, (u j*P j k*x k + x j*P j k*u k) := by
  classical
  let p : I → EuclideanSpace ℝ I →L[ℝ] ℝ := fun j => PiLp.proj 2 (fun _ : I => ℝ) j
  have h := HasFDerivAt.fun_sum (fun j (_ : j ∈ Finset.univ) =>
    HasFDerivAt.fun_sum (fun k (_ : k ∈ Finset.univ) =>
      ((p j).hasFDerivAt (x := x).mul_const (P j k)).fun_mul ((p k).hasFDerivAt (x := x))))
  unfold dirD quadratic
  change fderiv ℝ (fun y => ∑ j : I, ∑ k : I, p j y*P j k*p k y) x u = _
  rw [h.fderiv]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  dsimp [p]
  ring

theorem quadratic_finite_mixed {I : Type*} [Fintype I] (P : Matrix I I ℝ)
    (x u v : EuclideanSpace ℝ I) :
    dirD v (dirD u (fun y : EuclideanSpace ℝ I => quadratic P (fun j => y j))) x =
      ∑ j, ∑ k, (u j*P j k*v k + v j*P j k*u k) := by
  classical
  let p : I → EuclideanSpace ℝ I →L[ℝ] ℝ := fun j => PiLp.proj 2 (fun _ : I => ℝ) j
  rw [show dirD u (fun y : EuclideanSpace ℝ I => quadratic P (fun j => y j)) =
      fun y => ∑ j, ∑ k, (u j*P j k*y k + y j*P j k*u k) from funext (fun y => quadratic_finite_dirD P y u)]
  have h := HasFDerivAt.fun_sum (fun j (_ : j ∈ Finset.univ) =>
    HasFDerivAt.fun_sum (fun k (_ : k ∈ Finset.univ) =>
      (((p k).hasFDerivAt (x := x).const_mul (u j*P j k)).add
        (((p j).hasFDerivAt (x := x).mul_const (P j k)).mul_const (u k)))))
  simp only [Pi.add_apply] at h
  change fderiv ℝ (fun y => ∑ j : I, ∑ k : I, (u j*P j k*p k y + p j y*P j k*u k)) x v = _
  rw [h.fderiv]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  dsimp [p]
  ring

omit [Nonempty S] in
theorem affineSpinZ_smooth (c : S → ℝ) (v : S → E) : ContDiff ℝ 2 (affineSpinZ c v) := by
  unfold affineSpinZ affineSpinWeight
  refine ContDiff.sum (fun j _ => ?_)
  exact (contDiff_const.add ((innerSL ℝ (v j)).contDiff (n := 2))).exp

theorem gaussianSiteLog_smooth {N : Type*} [Fintype N] [DecidableEq N] {M : ℕ} [NeZero M]
    (B h : N → ℝ) (δ : ℝ) (i : N) :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (N × ZMod M) =>
      Real.log (gaussianSitePartition B h δ (fun j => x j) i)) := by
  simp_rw [gaussianSitePartition_affine B h δ i]
  exact (affineSpinZ_smooth _ _).log (fun x => (affineSpinZ_pos _ _ x).ne')

theorem dirD_sub_of_diff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (u x : X) (f g : X → ℝ) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dirD u (fun y => f y-g y) x = dirD u f x-dirD u g x := by
  unfold dirD
  rw [fderiv_fun_sub hf hg, ContinuousLinearMap.sub_apply]

theorem dirD_half_of_diff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (u x : X) (f : X → ℝ) (hf : DifferentiableAt ℝ f x) :
    dirD u (fun y => f y/2) x = dirD u f x/2 := by
  have hd := hf.hasFDerivAt.mul_const (2:ℝ)⁻¹
  unfold dirD
  simp_rw [div_eq_mul_inv]
  rw [hd.fderiv, ContinuousLinearMap.smul_apply, smul_eq_mul, mul_comm]

theorem finiteTFIMGaussianPotential_mixedHessian {N : Type*} [Fintype N] [DecidableEq N]
    {M : ℕ} [NeZero M] (P : Matrix N N ℝ) (B h : N → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (a b : N × ZMod M) (x : EuclideanSpace ℝ (N × ZMod M)) :
    dirD (EuclideanSpace.single b (1:ℝ))
      (dirD (EuclideanSpace.single a (1:ℝ)) (finiteTFIMGaussianPotential P B h δ)) x =
      (sameTimeOperator P a b + sameTimeOperator P b a)/2 -
        if a.1 = b.1 then δ *
          (gaussianSiteMoment B h δ a.1 x (fun σ => spinValue (σ a.2)*spinValue (σ b.2)) -
            gaussianSiteMoment B h δ a.1 x (fun σ => spinValue (σ a.2)) *
            gaussianSiteMoment B h δ a.1 x (fun σ => spinValue (σ b.2)))
        else 0 := by
  classical
  let u : EuclideanSpace ℝ (N × ZMod M) := EuclideanSpace.single a 1
  let v : EuclideanSpace ℝ (N × ZMod M) := EuclideanSpace.single b 1
  let q := fun x : EuclideanSpace ℝ (N × ZMod M) => quadratic (sameTimeOperator P) (fun j => x j)
  let L := fun (i : N) (x : EuclideanSpace ℝ (N × ZMod M)) =>
    Real.log (gaussianSitePartition B h δ (fun j => x j) i)
  let l := fun x => ∑ i, L i x
  have hq : ContDiff ℝ 2 q := by unfold q quadratic; fun_prop
  have hL (i : N) : ContDiff ℝ 2 (L i) := gaussianSiteLog_smooth B h δ i
  have hl : ContDiff ℝ 2 l := ContDiff.sum (fun i _ => hL i)
  have hq' : ContDiff ℝ 1 (dirD u q) := dirD_contDiff _ _ hq (by norm_num)
  have hL' (i : N) : ContDiff ℝ 1 (dirD u (L i)) := dirD_contDiff _ _ (hL i) (by norm_num)
  have hfirst' : dirD u (finiteTFIMGaussianPotential P B h δ) =
      fun y => dirD u q y/2 - ∑ i, dirD u (L i) y := by
    rw [show finiteTFIMGaussianPotential P B h δ = fun y => q y/2-l y from
      funext (fun y => finiteTFIMGaussianPotential_siteForm P B h δ y)]
    funext y
    rw [dirD_sub_of_diff u y _ _ ((hq.div_const 2).differentiable (by norm_num) y)
      (hl.differentiable (by norm_num) y)]
    rw [dirD_half_of_diff _ _ _ (hq.differentiable (by norm_num) y)]
    congr 1
    exact dirD_finset_sum L u y (fun i => ((hL i).differentiable (by norm_num) y))
  change dirD v (dirD u (finiteTFIMGaussianPotential P B h δ)) x = _
  rw [hfirst', dirD_sub_of_diff v x _ _ ((hq'.div_const 2).differentiable (by norm_num) x)
    ((ContDiff.sum (fun (i : N) _ => hL' i)).differentiable (by norm_num) x)]
  rw [dirD_half_of_diff _ _ _ (hq'.differentiable (by norm_num) x),
    dirD_finset_sum (fun i => dirD u (L i)) v x (fun i => (hL' i).differentiable (by norm_num) x)]
  rw [quadratic_finite_mixed]
  congr 1
  · simp [u, v, EuclideanSpace.single_apply, mul_ite, ite_mul, Finset.sum_add_distrib]
  · simp_rw [show ∀ i, dirD v (dirD u (L i)) x = _ from fun i => gaussianSiteLog_actualHessian B h δ hδ i a b x]
    by_cases hab : a.1 = b.1
    · simp [← hab, Finset.sum_ite_eq]
    · rw [if_neg hab]
      apply Finset.sum_eq_zero
      intro i _
      exact if_neg (fun hi => hab (hi.1.trans hi.2.symm))

#print axioms finiteTFIMGaussianPotential_mixedHessian
#print axioms quadratic_finite_mixed
#print axioms gaussianSiteLog_actualHessian
#print axioms gaussianSitePartition_affine
#print axioms logAffineSpinZ_mixedHessian
end SignedTFIM
