import TFIMDirectConditionalCov
import TFIMCyclePartitionCorrespondence
import TFIMWeightedObservable

namespace SignedTFIM
open scoped InnerProductSpace
variable {N : Type*} [Fintype N] [DecidableEq N] {M : ℕ} [NeZero M]

noncomputable def gaussianGlobalOffset (B h : N → ℝ) (δ : ℝ)
    (σ : N × ZMod M → Bool) : ℝ :=
  ∑ i : N, gaussianSiteOffset B h δ i (fun j => σ (i,j))

noncomputable def gaussianGlobalFeature (δ : ℝ) (σ : N × ZMod M → Bool) :
    EuclideanSpace ℝ (N × ZMod M) :=
  WithLp.toLp 2 (fun a : N × ZMod M => Real.sqrt δ * spinValue (σ a))

noncomputable def gaussianObservableMean (B h : N → ℝ) (δ : ℝ)
    (F : (N × ZMod M → Bool) → ℝ) (x : EuclideanSpace ℝ (N × ZMod M)) : ℝ :=
  affineSpinMean (gaussianGlobalOffset B h δ) (gaussianGlobalFeature δ) F x

theorem gaussianGlobalFeature_single (δ : ℝ) (σ : N × ZMod M → Bool) (a : N × ZMod M) :
    ⟪gaussianGlobalFeature δ σ, EuclideanSpace.single a (1:ℝ)⟫_ℝ =
      Real.sqrt δ * spinValue (σ a) := by
  rw [EuclideanSpace.inner_single_right]
  simp [gaussianGlobalFeature, PiLp.toLp_apply]

/-- The actual Gaussian-field derivative of an arbitrary diagonal observable,
not just a linear test spin. Its exact coordinate is √δ times the genuine conditional covariance. -/
theorem gaussianObservableMean_actualDerivative (B h : N → ℝ) (δ : ℝ)
    (F : (N × ZMod M → Bool) → ℝ) (x : EuclideanSpace ℝ (N × ZMod M)) (a : N × ZMod M) :
    dirD (EuclideanSpace.single a (1:ℝ)) (gaussianObservableMean B h δ F) x =
      Real.sqrt δ *
        (gaussianObservableMean B h δ (fun σ => F σ * spinValue (σ a)) x -
          gaussianObservableMean B h δ F x *
          gaussianObservableMean B h δ (fun σ => spinValue (σ a)) x) := by
  unfold gaussianObservableMean
  rw [affineSpinMean_dirD]
  simp_rw [gaussianGlobalFeature_single]
  rw [show (fun j : N × ZMod M → Bool => F j * (Real.sqrt δ * spinValue (j a))) =
      (fun j => Real.sqrt δ * (F j * spinValue (j a))) by funext σ; ring]
  rw [affineSpinMean_scale, affineSpinMean_scale]
  ring

/-- Pushforward of a finite product through coordinatewise maps; unequal fiber sizes allowed. -/
def productFiberEquiv {I S A : Type*} (p : I → S → A) :
    (Σ t : I → A, ∀ i, {v : S // p i v = t i}) ≃ (I → S) where
  toFun z i := (z.2 i).val
  invFun σ := ⟨fun i => p i (σ i), fun i => ⟨σ i,rfl⟩⟩
  left_inv := by
    rintro ⟨t,v⟩
    have h : (fun i => p i (v i).val) = t := funext (fun i => (v i).property)
    apply Sigma.ext h
    have hs (i : I) (a b : A) (hab : a=b) (x : {s : S // p i s=a})
        (y : {s : S // p i s=b}) (hxy : x.val=y.val) : HEq x y := by
      subst b
      exact heq_of_eq (Subtype.ext hxy)
    apply Function.hfunext rfl
    intro i j hij
    have hij0 : i = j := eq_of_heq hij
    subst j
    exact hs i _ _ (v i).property _ _ rfl
  right_inv _ := rfl

theorem finiteProduct_pushforward {I S A : Type*} [Fintype I] [DecidableEq I] [Fintype S] [Fintype A]
    [DecidableEq A] (p : I → S → A) (w : I → S → ℝ) (F : (I → A) → ℝ) :
    (∑ σ : I → S, (∏ i, w i (σ i))*F (fun i => p i (σ i))) =
      ∑ t : I → A, (∏ i, ∑ v : {v : S // p i v = t i}, w i v.val)*F t := by
  classical
  have reindex := Fintype.sum_equiv (productFiberEquiv p)
    (fun z => (∏ i, w i (z.2 i).val)*F z.1)
    (fun σ : I → S => (∏ i, w i (σ i))*F (fun i => p i (σ i)))
    (fun z => by
      have H : (fun i => p i ((productFiberEquiv p) z i)) = z.1 := funext (fun i => (z.2 i).property)
      dsimp only
      rw [H]
      rfl)
  rw [← reindex, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.prod_sum, Finset.sum_mul]

omit [DecidableEq N] in
theorem gaussianGlobalWeight_eq_product (B h : N → ℝ) (δ : ℝ)
    (x : EuclideanSpace ℝ (N × ZMod M)) (σ : N × ZMod M → Bool) :
    affineSpinWeight (gaussianGlobalOffset B h δ) (gaussianGlobalFeature δ) x σ =
      ∏ i : N, Real.exp (rawCycleEnergy (trotterTimeCoupling (B i * δ))
          (fun j => δ*h i+Real.sqrt δ*x (i,j)) (fun j => σ (i,j))) := by
  unfold affineSpinWeight gaussianGlobalOffset gaussianGlobalFeature rawCycleEnergy gaussianSiteOffset
  rw [← Real.exp_sum]
  congr 1
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [RCLike.inner_apply, conj_trivial, PiLp.toLp_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

noncomputable def cycleEndpointPairWeight (K : ℝ) (f : ZMod M → ℝ) (k j : ZMod M) (ab : Bool × Bool) : ℝ :=
  cycleJointWeight K (f k) (f j)
    (clockwiseInterior f k ((j-k).val-1)) (clockwiseInterior f j ((k-j).val-1)) ab.1 ab.2

theorem cycleEndpointPairWeight_fiber (K : ℝ) (f : ZMod M → ℝ) (k j : ZMod M) (hne : k ≠ j)
    (ab : Bool × Bool) :
    (∑ s : {s : ZMod M → Bool // (s k,s j) = ab}, Real.exp (rawCycleEnergy K f s.val)) =
      cycleEndpointPairWeight K f k j ab := by
  classical
  have H := rawCycle_endpointObservable_distinct k j hne K f (fun a b => if (a,b) = ab then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at H
  rw [← Finset.sum_filter] at H
  rw [← Finset.subtype_univ (fun s : ZMod M → Bool => (s k,s j) = ab)]
  rw [Finset.sum_subtype_eq_sum_filter (fun s : ZMod M → Bool => Real.exp (rawCycleEnergy K f s))]
  rw [H]
  change (∑ a : Bool, ∑ b : Bool, if (a,b) = ab then cycleEndpointPairWeight K f k j (a,b) else 0) = _
  rw [← Fintype.sum_prod_type (fun ab' : Bool × Bool =>
    if ab' = ab then cycleEndpointPairWeight K f k j ab' else 0)]
  simp

noncomputable def gaussianPairWeight (B h : N → ℝ) (δ : ℝ)
    (x : EuclideanSpace ℝ (N × ZMod M)) (k j : ZMod M) (i : N) (a b : Bool) : ℝ :=
  cycleEndpointPairWeight (trotterTimeCoupling (B i*δ)) (fun t => δ*h i+Real.sqrt δ*x (i,t)) k j (a,b)

omit [Fintype N] [DecidableEq N] in
theorem gaussianPairWeight_pos (B h : N → ℝ) (δ : ℝ)
    (x : EuclideanSpace ℝ (N × ZMod M)) (k j : ZMod M) (i : N) (a b : Bool) :
    0 < gaussianPairWeight B h δ x k j i a b := cycleJointWeight_pos _ _ _ _ _ _ _

theorem gaussianEndpoint_sum (B h : N → ℝ) (δ : ℝ)
    (x : EuclideanSpace ℝ (N × ZMod M)) (k j : ZMod M) (hne : k ≠ j)
    (F : (N → Bool × Bool) → ℝ) :
    (∑ σ : N × ZMod M → Bool, affineSpinWeight (gaussianGlobalOffset B h δ) (gaussianGlobalFeature δ) x σ *
      F (fun i => (σ (i,k),σ (i,j)))) =
      ∑ t : N → Bool × Bool, (∏ i, gaussianPairWeight B h δ x k j i (t i).1 (t i).2)*F t := by
  classical
  simp_rw [gaussianGlobalWeight_eq_product]
  let p := fun (_ : N) (σ : ZMod M → Bool) => (σ k, σ j)
  let w := fun (i : N) (σ : ZMod M → Bool) =>
    Real.exp (rawCycleEnergy (trotterTimeCoupling (B i * δ))
      (fun j => δ*h i+Real.sqrt δ*x (i,j)) σ)
  let e : (N × ZMod M → Bool) ≃ (N → ZMod M → Bool) :=
    ⟨fun σ i j => σ (i,j), fun z j => z j.1 j.2, fun _ => rfl, fun _ => rfl⟩
  have hh := Fintype.sum_equiv e _ (fun σ => (∏ i, w i (σ i))*F (fun i => p i (σ i))) (fun σ => rfl)
  change (∑ σ : N × ZMod M → Bool, (∏ i, w i (e σ i))*F (fun i => p i (e σ i))) = _
  rw [hh, finiteProduct_pushforward]
  apply Finset.sum_congr rfl
  intro t _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  exact cycleEndpointPairWeight_fiber _ _ k j hne (t i)

theorem pairNormalizer_eq_sum (w : Bool → Bool → ℝ) :
    pairNormalizer w = ∑ a : Bool × Bool, w a.1 a.2 := by
  rw [Fintype.sum_prod_type]
  simp [pairNormalizer]
  ring

theorem gaussianEndpoint_mean (B h : N → ℝ) (δ : ℝ)
    (x : EuclideanSpace ℝ (N × ZMod M)) (k j : ZMod M) (hne : k ≠ j)
    (F : (N → Bool × Bool) → ℝ) :
    gaussianObservableMean B h δ (fun σ => F (fun i => (σ (i,k),σ (i,j)))) x =
      ∑ t : N → Bool × Bool, (∏ i, pairProbability (gaussianPairWeight B h δ x k j i) (t i))*F t := by
  unfold gaussianObservableMean affineSpinMean affineSpinZ
  rw [gaussianEndpoint_sum B h δ x k j hne F]
  have H := gaussianEndpoint_sum B h δ x k j hne (fun _ => 1)
  simp only [mul_one] at H
  rw [H, ← Fintype.prod_sum (fun i (t : Bool × Bool) => gaussianPairWeight B h δ x k j i t.1 t.2)]
  simp_rw [pairProbability, pairNormalizer_eq_sum, Finset.prod_div_distrib]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t _
  ring

noncomputable def pairFirst (w : Bool → Bool → ℝ) (a : Bool) :=
  (w a true+w a false)/pairNormalizer w

noncomputable def pairSecond (w : Bool → Bool → ℝ) (b : Bool) :=
  (w true b+w false b)/pairNormalizer w

theorem pairProb_first_fiber (w : Bool → Bool → ℝ) (a : Bool) :
    (∑ z : {z : Bool × Bool // z.1=a}, pairProbability w z.val) = pairFirst w a := by
  let e : {z : Bool × Bool // z.1=a} ≃ Bool :=
    ⟨fun z => z.val.2, fun b => ⟨(a,b),rfl⟩,
      fun z => Subtype.ext (Prod.ext z.property.symm rfl), fun _ => rfl⟩
  rw [Fintype.sum_equiv e _ (fun b => pairProbability w (a,b)) (fun z => by
    unfold pairProbability
    rw [z.property]
    rfl)]
  simp [pairProbability, pairFirst, add_div]

theorem pairProb_second_fiber (w : Bool → Bool → ℝ) (b : Bool) :
    (∑ z : {z : Bool × Bool // z.2=b}, pairProbability w z.val) = pairSecond w b := by
  let e : {z : Bool × Bool // z.2=b} ≃ Bool :=
    ⟨fun z => z.val.1, fun a => ⟨(a,b),rfl⟩,
      fun z => Subtype.ext (Prod.ext rfl z.property.symm), fun _ => rfl⟩
  rw [Fintype.sum_equiv e _ (fun a => pairProbability w (a,b)) (fun z => by
    unfold pairProbability
    rw [z.property]
    rfl)]
  simp [pairProbability, pairSecond, add_div]

theorem productPairExpectation_factor (w : N → Bool → Bool → ℝ)
    (F G : (N → Bool) → ℝ) :
    (∑ z : N → Bool × Bool, (∏ i, productPairMarginals (w i) (z i)) *
        (F (fun i => (z i).1) * G (fun i => (z i).2))) =
      (∑ z : N → Bool × Bool, (∏ i, pairProbability (w i) (z i))*F (fun i => (z i).1)) *
        (∑ z : N → Bool × Bool, (∏ i, pairProbability (w i) (z i))*G (fun i => (z i).2)) := by
  have hF := finiteProduct_pushforward (fun (_ : N) (ab : Bool × Bool) => ab.1)
    (fun i => pairProbability (w i)) F
  have hG := finiteProduct_pushforward (fun (_ : N) (ab : Bool × Bool) => ab.2)
    (fun i => pairProbability (w i)) G
  simp_rw [pairProb_first_fiber] at hF
  simp_rw [pairProb_second_fiber] at hG
  rw [hF,hG]
  let e : (N → Bool × Bool) ≃ (N → Bool) × (N → Bool) :=
    ⟨fun z => (fun i => (z i).1, fun i => (z i).2), fun t i => (t.1 i,t.2 i),
      fun z => funext (fun i => Prod.eta _), fun _ => rfl⟩
  have hsum := Fintype.sum_equiv e
    (fun z => (∏ i, productPairMarginals (w i) (z i)) * (F (fun i => (z i).1) * G (fun i => (z i).2)))
    (fun z => ((∏ i, pairFirst (w i) (z.1 i))*F z.1)*((∏ i, pairSecond (w i) (z.2 i))*G z.2))
    (fun z => by
      dsimp [e,productPairMarginals,pairFirst,pairSecond]
      rw [Finset.prod_mul_distrib]
      ring)
  rw [hsum, Fintype.sum_prod_type]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

noncomputable def timeSliceObservable (k : ZMod M) (F : (N → Bool) → ℝ)
    (σ : N × ZMod M → Bool) : ℝ := F (fun i => σ (i,k))

theorem gaussianSliceObservable_actualDerivative_bound_distinct (B h : N → ℝ) (δ C : ℝ)
    (hC : 0 ≤ C) (F : (N → Bool) → ℝ) (hF : ∀ a, |F a| ≤ C)
    (x : EuclideanSpace ℝ (N × ZMod M)) (k j : ZMod M) (hne : k ≠ j) (i : N) :
    |dirD (EuclideanSpace.single (i,j) (1:ℝ))
      (gaussianObservableMean B h δ (timeSliceObservable k F)) x| ≤
      Real.sqrt δ * ((Fintype.card (N → Bool × Bool) : ℝ) *
        (C * (∑ t : N, |binaryPairCovariance (gaussianPairWeight B h δ x k j t)|/4))) := by
  let w := gaussianPairWeight B h δ x k j
  let H := fun z : N → Bool × Bool => F (fun i => (z i).1) * spinValue ((z i).2)
  have hH : ∀ z, |H z| ≤ C := by
    intro z
    unfold H
    rw [abs_mul, show |spinValue ((z i).2)| = 1 by cases (z i).2 <;> simp [spinValue], mul_one]
    exact hF _
  have hraw := directConditional_productCovariance_bound w
    (gaussianPairWeight_pos B h δ x k j) H C hH hC
  have A := gaussianEndpoint_mean B h δ x k j hne H
  have Bn := gaussianEndpoint_mean B h δ x k j hne (fun z => F (fun i => (z i).1))
  have Cn := gaussianEndpoint_mean B h δ x k j hne (fun z => spinValue ((z i).2))
  rw [gaussianObservableMean_actualDerivative, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  change |gaussianObservableMean B h δ (fun σ => H (fun i => (σ (i,k),σ (i,j)))) x -
    gaussianObservableMean B h δ (fun σ => F (fun i => ((σ (i,k),σ (i,j)) : Bool × Bool).1)) x *
    gaussianObservableMean B h δ (fun σ => spinValue (((σ (i,k),σ (i,j)) : Bool × Bool).2)) x| ≤ _
  rw [A, Bn, Cn, ← productPairExpectation_factor w F (fun v => spinValue (v i))]
  rw [← Finset.sum_sub_distrib]
  convert hraw using 1
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  unfold H
  ring

theorem gaussianObservableMean_abs_le (B h : N → ℝ) (δ C : ℝ)
    (F : (N × ZMod M → Bool) → ℝ) (hF : ∀ σ, |F σ| ≤ C)
    (x : EuclideanSpace ℝ (N × ZMod M)) : |gaussianObservableMean B h δ F x| ≤ C := by
  let c := gaussianGlobalOffset (M := M) B h δ
  let v := gaussianGlobalFeature δ (N := N) (M := M)
  have hz := affineSpinZ_pos c v x
  unfold gaussianObservableMean affineSpinMean
  rw [abs_div, abs_of_pos hz]
  apply (div_le_iff₀ hz).2
  calc
    _ ≤ ∑ σ, |affineSpinWeight c v x σ * F σ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ σ, C * affineSpinWeight c v x σ := by
      apply Finset.sum_le_sum
      intro σ _
      have hp : 0 < affineSpinWeight c v x σ := Real.exp_pos _
      rw [abs_mul, abs_of_pos hp, mul_comm C]
      exact mul_le_mul_of_nonneg_left (hF σ) (Real.exp_pos _).le
    _ = _ := by rw [affineSpinZ, Finset.mul_sum]

theorem gaussianSliceObservable_uniformAbsDerivative (B h : N → ℝ) (δ C : ℝ)
    (hC : 0 ≤ C) (F : (N → Bool) → ℝ) (hF : ∀ a, |F a| ≤ C)
    (x : EuclideanSpace ℝ (N × ZMod M)) (k : ZMod M) (i : N) :
    |dirD (EuclideanSpace.single (i,k) (1:ℝ))
      (gaussianObservableMean B h δ (timeSliceObservable k F)) x| ≤ Real.sqrt δ * (2*C) := by
  have hs (r : Bool) : |spinValue r| = 1 := by cases r <;> simp [spinValue]
  rw [gaussianObservableMean_actualDerivative, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have h1 := gaussianObservableMean_abs_le B h δ C
    (fun σ => timeSliceObservable k F σ * spinValue (σ (i,k)))
    (fun σ => by rw [abs_mul,hs,mul_one]; exact hF _) x
  have h2 := gaussianObservableMean_abs_le B h δ C (timeSliceObservable k F) (fun σ => hF _) x
  have h3 := gaussianObservableMean_abs_le B h δ 1 (fun σ => spinValue (σ (i,k)))
    (fun σ => (hs _).le) x
  calc
    _ ≤ _ := abs_sub _ _
    _ ≤ C + C*1 := add_le_add h1 (by rw [abs_mul]; exact mul_le_mul h2 h3 (abs_nonneg _) hC)
    _ = _ := by ring

noncomputable def actualSliceDerivativeConstant (N : Type*) [Fintype N] [DecidableEq N] (C : ℝ) : ℝ :=
  2*C + (Fintype.card (N → Bool × Bool) : ℝ) * C * (Fintype.card N : ℝ)/4

theorem gaussianSliceObservable_weightedGradient_L2 (B h : N → ℝ) (δ C η γ : ℝ)
    (hC : 0 ≤ C) (F : (N → Bool) → ℝ) (hF : ∀ a, |F a| ≤ C)
    (hη : 0 < η) (hB : ∀ i, η ≤ B i) (hδ : 0 < δ) (hγ : 0 ≤ γ) (hγlt : γ < 2*η)
    (x : EuclideanSpace ℝ (N × ZMod M)) (k l : ZMod M) (i : N) :
    (∑ j : ZMod M, (dirD (EuclideanSpace.single (i,j) (1:ℝ))
      (gaussianObservableMean B h δ (timeSliceObservable k F)) x)^2 *
        Real.exp (-2*cycleWeightLog l γ δ j)) ≤
      (2*actualSliceDerivativeConstant N C)^2 *
        cycleWeightedRow (2*η) (2*γ) δ * Real.exp (-2*cycleWeightLog l γ δ k) := by
  let g := fun j : ZMod M => dirD (EuclideanSpace.single (i,j) (1:ℝ))
      (gaussianObservableMean B h δ (timeSliceObservable k F)) x
  let E := fun k j : ZMod M => Real.exp (-2*η*((j-k).val*δ))+
      Real.exp (-2*η*((M-(j-k).val : ℕ)*δ))
  let D := actualSliceDerivativeConstant N C
  have hD : 0 ≤ D := by unfold D actualSliceDerivativeConstant; positivity
  have H (j : ZMod M) : |g j| ≤ Real.sqrt δ * D * E k j := by
    have hE : 0 ≤ E k j := by unfold E; positivity
    by_cases he : k = j
    · subst j
      have h1 : 1 ≤ E k k := by simp [E]; positivity
      have h2 : 2*C ≤ D := by unfold D actualSliceDerivativeConstant; exact le_add_of_nonneg_right (by positivity)
      exact (gaussianSliceObservable_uniformAbsDerivative B h δ C hC F hF x k i).trans (by
        nlinarith [mul_nonneg (Real.sqrt_nonneg δ) (mul_nonneg hD (sub_nonneg.mpr h1)),
          mul_nonneg (Real.sqrt_nonneg δ) (sub_nonneg.mpr h2)])
    · have hj := gaussianSliceObservable_actualDerivative_bound_distinct B h δ C hC F hF x k j he i
      have hCov (t : N) : |binaryPairCovariance (gaussianPairWeight B h δ x k j t)| ≤ E k j := by
        have ht := trotterCycleSpinCovariance_bound (B t) η δ hη (hB t) hδ
          (fun l => δ*h t+Real.sqrt δ*x (t,l)) k j
        rwa [cycleSpinCovariance,if_neg he] at ht
      have hS : (∑ t : N, |binaryPairCovariance (gaussianPairWeight B h δ x k j t)|) ≤
          (Fintype.card N : ℝ) * E k j := by
        calc
          _ ≤ ∑ _ : N, E k j := Finset.sum_le_sum (fun t _ => hCov t)
          _ = _ := by simp
      refine hj.trans ?_
      dsimp [D,actualSliceDerivativeConstant]
      conv_rhs => rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg δ)
      calc
        _ ≤ (Fintype.card (N → Bool × Bool) : ℝ) * (C*((Fintype.card N : ℝ)*E k j)/4) := by
          gcongr
          have hS4 := div_le_div_of_nonneg_right hS (show (0:ℝ) ≤ 4 by norm_num)
          simpa only [mul_div_assoc, Finset.sum_div] using mul_le_mul_of_nonneg_left hS4 hC
        _ ≤ _ := by
          have hterm : 0 ≤ 2*C*E k j := by positivity
          nlinarith
  refine cycleObservableGradient_L2 η γ δ hη hγ hγlt hδ E k l g (2*D) (fun j => ?_) (fun j => ?_)
  · rw [abs_of_nonneg (by unfold E; positivity)]
  · have hU : 0 ≤ Real.sqrt δ*D*E k j := by unfold E; positivity
    have hs : (g j)^2 ≤ (Real.sqrt δ*D*E k j)^2 := sq_le_sq.mpr (by rw [abs_of_nonneg hU]; exact H j)
    calc
      _ ≤ (Real.sqrt δ * D * E k j)^2 := hs
      _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt hδ.le]; ring

#print axioms gaussianSliceObservable_weightedGradient_L2
#print axioms gaussianSliceObservable_uniformAbsDerivative
#print axioms gaussianSliceObservable_actualDerivative_bound_distinct
#print axioms productPairExpectation_factor
#print axioms gaussianEndpoint_mean
#print axioms cycleEndpointPairWeight_fiber
#print axioms gaussianGlobalWeight_eq_product
#print axioms finiteProduct_pushforward
#print axioms gaussianObservableMean_actualDerivative
end SignedTFIM
