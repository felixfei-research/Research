import FBMFastDensityIndependence
import FBMFastMomentProduct
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
Exact random finite-prefix likelihoods of both complete fast OU lists,
on the independent standardized reference realization. The prefix
moments and independence calculations are for the real fast coefficients,
not arbitrary supplied moments.
-/

noncomputable section
set_option maxHeartbeats 800000
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

def fastPrefix (N : ℕ) : Finset FastDiagonalIndex :=
  (Finset.univ : Finset Bool) ×ˢ ((Finset.univ : Finset Bool) ×ˢ Finset.range N)

theorem fastPrefix_mono : Monotone fastPrefix := by
  intro n m h
  change fastPrefix n ⊆ fastPrefix m
  exact Finset.product_subset_product_right (Finset.product_subset_product_right (Finset.range_mono h))

def fastModeLikelihood (H : PositiveHurst) (s : ℝ) (k : FastDiagonalIndex) : ℝ → ℝ :=
  precisionLikelihood (fastDiagVariance H s k)⁻¹

theorem fastModeLikelihood_pos (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    (k : FastDiagonalIndex) (x : ℝ) : 0 < fastModeLikelihood H s k x :=
  precisionLikelihood_pos (inv_pos.mpr (fastDiagVariance_pos H hs k)) x

theorem measurable_fastModeLikelihood_rpow (H : PositiveHurst) {s : ℝ} (hs : 0 < s)
    (k : FastDiagonalIndex) (p : ℝ) : Measurable (fun x ↦ (fastModeLikelihood H s k x)^p) := by
  have hC : Continuous (fastModeLikelihood H s k) := by
    unfold fastModeLikelihood precisionLikelihood
    fun_prop
  exact (hC.rpow_const (fun x ↦ Or.inl (fastModeLikelihood_pos H hs k x).ne')).measurable

def fastModeMoment (H : PositiveHurst) (s : ℝ) (k : FastDiagonalIndex) (p : ℝ) : ℝ :=
  ∫ x, (fastModeLikelihood H s k x)^p ∂(gaussianReal 0 1)

private theorem prod_rpow_positive {J : Type*} (T : Finset J) (g : J → ℝ) (p : ℝ)
    (hg : ∀ k ∈ T, 0 < g k) :
    (∏ k ∈ T, g k)^p = ∏ k ∈ T, (g k)^p := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    have hrest : ∀ k ∈ T, 0 < g k := fun k hk ↦ hg k (Finset.mem_insert_of_mem hk)
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      Real.mul_rpow (hg i (Finset.mem_insert_self _ _)).le
        (Finset.prod_nonneg (fun k hk ↦ (hrest k hk).le)), ih hrest]

variable {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)

def fastLikelihoodPrefix (H : PositiveHurst) (s : ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  ∏ k ∈ fastPrefix N, fastModeLikelihood H s k (fastGaussianReference μ G b H s k ω)

theorem fastLikelihoodPrefix_pos (H : PositiveHurst) {s : ℝ} (hs : 0 < s) (N : ℕ)
    (ω : Ω) : 0 < fastLikelihoodPrefix μ G b H s N ω :=
  Finset.prod_pos (fun k _ ↦ fastModeLikelihood_pos H hs k _)

/-- Exact mixed moment formula for any finite set of actual standardized
endpoint modes, before grouping into the original fast pairs. -/
theorem integral_fastFinite_likelihood [IsCountablyGenerated (atTop : Filter (Finset I))]
    (H : PositiveHurst) {s : ℝ} (hs : 0 < s) (T : Finset FastDiagonalIndex) (q : FastDiagonalIndex → ℝ) :
    (∫ ω, ∏ k ∈ T, (fastModeLikelihood H s k (fastGaussianReference μ G b H s k ω))^(q k) ∂μ) =
      ∏ k ∈ T, fastModeMoment H s k (q k) := by
  classical
  let X (k : T) := fastGaussianReference μ G b H s k
  let F (k : T) (x : ℝ) := (fastModeLikelihood H s k x)^(q k)
  have hX : iIndepFun X μ := (fastGaussianReference_indep μ G b H hs).precomp Subtype.coe_injective
  have hXm (k : T) : Measurable (X k) := measurable_isonormalSample μ G b _
  have hFm (k : T) : Measurable (F k) := measurable_fastModeLikelihood_rpow H hs k (q k)
  have hProd := hX.integral_fun_prod_comp (fun k ↦ (hXm k).aemeasurable)
    (fun k ↦ (hFm k).aestronglyMeasurable)
  have hAttach (ω : Ω) :
      (∏ k : T, F k (X k ω)) =
        ∏ k ∈ T, (fastModeLikelihood H s k (fastGaussianReference μ G b H s k ω))^(q k) := by
    simpa only [Finset.attach_eq_univ] using
      (Finset.prod_attach T fun k ↦ (fastModeLikelihood H s k
        (fastGaussianReference μ G b H s k ω))^(q k))
  have hi (k : T) : (∫ ω, F k (X k ω) ∂μ) = fastModeMoment H s k (q k) := by
    rw [← integral_map (hXm k).aemeasurable (hFm k).aestronglyMeasurable]
    change (∫ x, F k x ∂μ.map (fastGaussianReference μ G b H s k)) = _
    rw [fastGaussianReference_law μ G b H hs] <;> rfl
  simp_rw [hAttach,hi] at hProd
  refine hProd.trans ?_
  simpa only [Finset.attach_eq_univ] using (Finset.prod_attach T fun k ↦ fastModeMoment H s k (q k))

private theorem fastFactorMoment_eq_two_modes (H : PositiveHurst) {s : ℝ}
    (hs : 0 < s) (n : ℕ) (p : ℝ) :
    fastFactorMoment H s p n =
      fastModeMoment H s (true,(true,n)) p * fastModeMoment H s (false,(true,n)) p := by
  let r := fastEndpointR H s n
  have hr := fastEndpointR_pos H s n
  have hr' := fastEndpointR_lt_one H hs n
  change 0 < r at hr
  change r < 1 at hr'
  have hP : 0 < (1+r)⁻¹ := inv_pos.mpr (by linarith)
  have hM : 0 < (1-r)⁻¹ := inv_pos.mpr (by linarith)
  unfold fastFactorMoment
  have hp : (fun z : ℝ × ℝ ↦ (fastEndpointDiagonalLikelihood H s n z)^p) =
      fun z ↦ (precisionLikelihood (1+r)⁻¹ z.1)^p * (precisionLikelihood (1-r)⁻¹ z.2)^p := by
    funext z
    exact Real.mul_rpow (precisionLikelihood_pos hP z.1).le (precisionLikelihood_pos hM z.2).le
  rw [hp,integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
    (fun x : ℝ ↦ (precisionLikelihood (1+r)⁻¹ x)^p)
    (fun x : ℝ ↦ (precisionLikelihood (1-r)⁻¹ x)^p)]
  rfl

theorem integral_fastLikelihoodPrefix_rpow [IsCountablyGenerated (atTop : Filter (Finset I))]
    (H : PositiveHurst) {s : ℝ} (hs : 0 < s) (N : ℕ) (p : ℝ) :
    (∫ ω, (fastLikelihoodPrefix μ G b H s N ω)^p ∂μ) =
      (∏ n ∈ Finset.range N, fastFactorMoment H s p n)^2 := by
  have he (ω : Ω) : (fastLikelihoodPrefix μ G b H s N ω)^p =
      ∏ k ∈ fastPrefix N, (fastModeLikelihood H s k
         (fastGaussianReference μ G b H s k ω))^p :=
    prod_rpow_positive (fastPrefix N) _ p (fun k _ ↦ fastModeLikelihood_pos H hs k _)
  simp_rw [he]
  rw [integral_fastFinite_likelihood μ G b H hs]
  have hdup (e i : Bool) (n : ℕ) :
      fastModeMoment H s (e,(i,n)) p = fastModeMoment H s (e,(true,n)) p := rfl
  calc
    _ = ∏ e : Bool, ∏ i : Bool, ∏ n ∈ Finset.range N, fastModeMoment H s (e,(i,n)) p := by
      unfold fastPrefix
      rw [Finset.prod_product (Finset.univ : Finset Bool)
        ((Finset.univ : Finset Bool) ×ˢ Finset.range N)
        (fun k : FastDiagonalIndex ↦ fastModeMoment H s k p)]
      apply Finset.prod_congr rfl
      intro e _
      exact Finset.prod_product (Finset.univ : Finset Bool) (Finset.range N)
        (fun k : Channel ↦ fastModeMoment H s (e,k) p)
    _ = _ := by
      simp only [Fintype.prod_bool,hdup]
      simp_rw [fastFactorMoment_eq_two_modes H hs _ p,Finset.prod_mul_distrib]
      ring

theorem fastModeMoment_one (H : PositiveHurst) {s : ℝ} (hs : 0 < s) (k : FastDiagonalIndex) :
    fastModeMoment H s k 1 = 1 := by
  let a := (fastDiagVariance H s k)⁻¹
  have ha : 0 < a := inv_pos.mpr (fastDiagVariance_pos H hs k)
  have he : momentPrecision a 1 = a := by unfold momentPrecision; ring
  have h := integral_precisionLikelihood_rpow ha (he.symm ▸ ha)
  change (∫ x, (precisionLikelihood a x)^(1 : ℝ) ∂(gaussianReal 0 1)) = 1
  rw [h, he, Real.rpow_one, div_self (Real.sqrt_pos.2 ha).ne']

theorem integral_fastLikelihoodPrefix_mixed [IsCountablyGenerated (atTop : Filter (Finset I))]
    (H : PositiveHurst) {s : ℝ} (hs : 0 < s) {N M : ℕ} (hNM : N ≤ M) (a b' : ℝ) :
    (∫ ω, (fastLikelihoodPrefix μ G b H s N ω)^a *
        (fastLikelihoodPrefix μ G b H s M ω)^b' ∂μ) =
      (∏ k ∈ fastPrefix N, fastModeMoment H s k (a+b')) *
        ∏ k ∈ fastPrefix M \ fastPrefix N, fastModeMoment H s k b' := by
  classical
  let A := fastPrefix N
  let B := fastPrefix M
  let q (k : FastDiagonalIndex) := if k ∈ A then a+b' else b'
  have hAB : A ⊆ B := fastPrefix_mono hNM
  have hSplit (f : FastDiagonalIndex → ℝ) :
      (∏ k ∈ B, f k^(q k)) =
        (∏ k ∈ A, f k^(a+b'))*(∏ k ∈ B \ A, f k^b') := by
    have hW := (Finset.prod_sdiff (f := fun k ↦ f k^(q k)) hAB).symm
    have hA' : (∏ k ∈ A, f k^(q k)) = ∏ k ∈ A, f k^(a+b') :=
      Finset.prod_congr rfl fun k hk ↦ by simp [q,hk]
    have hB' : (∏ k ∈ B \ A, f k^(q k)) = ∏ k ∈ B \ A, f k^b' :=
      Finset.prod_congr rfl fun k hk ↦ by simp [q,(Finset.mem_sdiff.mp hk).2]
    rw [hA',hB'] at hW
    exact hW.trans (mul_comm _ _)
  have hMatch (ω : Ω) :
      (fastLikelihoodPrefix μ G b H s N ω)^a *
          (fastLikelihoodPrefix μ G b H s M ω)^b' =
        ∏ k ∈ B, (fastModeLikelihood H s k (fastGaussianReference μ G b H s k ω))^(q k) := by
    let f (k : FastDiagonalIndex) := fastModeLikelihood H s k (fastGaussianReference μ G b H s k ω)
    have hf (k) : 0 < f k := fastModeLikelihood_pos H hs k _
    have hPA : 0 < ∏ k ∈ A, f k := Finset.prod_pos (fun k _ ↦ hf k)
    have hTail : 0 < ∏ k ∈ B \ A, f k := Finset.prod_pos (fun k _ ↦ hf k)
    change (∏ k ∈ A, f k)^a * (∏ k ∈ B, f k)^b' = _
    rw [hSplit f, ← prod_rpow_positive A f (a+b') (fun k _ ↦ hf k),
      ← prod_rpow_positive (B \ A) f b' (fun k _ ↦ hf k),
      ← Finset.prod_sdiff (f := f) hAB, Real.mul_rpow hTail.le hPA.le, Real.rpow_add hPA]
    ring
  simp_rw [hMatch]
  rw [integral_fastFinite_likelihood μ G b H hs]
  change (∏ k ∈ B, fastModeMoment H s k (q k)) = _
  have hW := (Finset.prod_sdiff (f := fun k ↦ fastModeMoment H s k (q k)) hAB).symm
  have hA' : (∏ k ∈ A, fastModeMoment H s k (q k)) = ∏ k ∈ A, fastModeMoment H s k (a+b') :=
    Finset.prod_congr rfl fun k hk ↦ by simp [q,hk]
  have hB' : (∏ k ∈ B \ A, fastModeMoment H s k (q k)) = ∏ k ∈ B \ A, fastModeMoment H s k b' :=
    Finset.prod_congr rfl fun k hk ↦ by simp [q,(Finset.mem_sdiff.mp hk).2]
  rw [hA',hB'] at hW
  exact hW.trans (mul_comm _ _)

theorem integral_fastLikelihoodPrefix_cross [IsCountablyGenerated (atTop : Filter (Finset I))]
    (H : PositiveHurst) {s : ℝ} (hs : 0 < s) {N M : ℕ} (hNM : N ≤ M) :
    (∫ ω, fastLikelihoodPrefix μ G b H s N ω *
        fastLikelihoodPrefix μ G b H s M ω ∂μ) =
      ∫ ω, (fastLikelihoodPrefix μ G b H s N ω)^2 ∂μ := by
  have hC := integral_fastLikelihoodPrefix_mixed μ G b H hs hNM (1 : ℝ) (1 : ℝ)
  have hS := integral_fastLikelihoodPrefix_mixed μ G b H hs (le_refl N) (1 : ℝ) (1 : ℝ)
  simp only [Real.rpow_one,fastModeMoment_one H hs,Finset.prod_const_one, mul_one] at hC hS
  simpa only [pow_two] using hC.trans hS.symm

#print axioms integral_fastFinite_likelihood
#print axioms integral_fastLikelihoodPrefix_rpow
#print axioms integral_fastLikelihoodPrefix_cross

end PositiveHurstFBM
