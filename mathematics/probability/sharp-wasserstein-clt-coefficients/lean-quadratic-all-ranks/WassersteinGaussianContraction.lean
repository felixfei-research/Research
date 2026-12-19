import WassersteinQuadraticGaussian
open MeasureTheory
open scoped BigOperators RealInnerProductSpace
namespace WassersteinHermite
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable [IsProbabilityMeasure (standardGaussianMeasure E)]

def qpoly (b : OrthonormalBasis ι ℝ E) (C : ι → ι → ℝ) (x : E) :=
  ∑ i, ∑ j, C i j*eta b i j x

lemma qpoly_sq_int {b : OrthonormalBasis ι ℝ E} (h : GaussianRawMoments b)
    (C : ι → ι → ℝ) :
    Integrable (fun x => qpoly b C x ^2) (standardGaussianMeasure E) := by
  let f := fun i j k l x => (C i j * C k l) * (eta b i j x * eta b k l x)
  have hf (i j k l : ι) : Integrable (f i j k l) (standardGaussianMeasure E) :=
    (gaussian_eta_int h i j k l).const_mul _
  have hs : Integrable (fun x => ∑ i, ∑ j, ∑ k, ∑ l, f i j k l x) (standardGaussianMeasure E) :=
    integrable_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ =>
      integrable_finset_sum _ (fun k _ => integrable_finset_sum _ (fun l _ => hf i j k l))))
  convert hs using 1
  funext x
  simp only [qpoly,pow_two,Finset.sum_mul,Finset.mul_sum]
  simp only [f]
  congr 1
  funext i
  congr 1
  funext j
  congr 1
  funext k
  congr 1
  funext l
  ring

lemma qpoly_square {b : OrthonormalBasis ι ℝ E} (h : GaussianRawMoments b)
    (C : ι → ι → ℝ) (hsym : ∀ i j,C i j=C j i) :
    (∫ x, qpoly b C x ^2 ∂standardGaussianMeasure E) = 2*(∑ i, ∑ j,(C i j)^2) := by
  let f := fun i j k l x => (C i j * C k l) * (eta b i j x * eta b k l x)
  have hf (i j k l : ι) : Integrable (f i j k l) (standardGaussianMeasure E) :=
    (gaussian_eta_int h i j k l).const_mul _
  have he (x : E) : qpoly b C x^2 = ∑ i, ∑ j, ∑ k, ∑ l, f i j k l x := by
    simp only [qpoly,pow_two,Finset.sum_mul,Finset.mul_sum]
    simp only [f]
    congr 1
    funext i
    congr 1
    funext j
    congr 1
    funext k
    congr 1
    funext l
    ring
  simp_rw [he]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ =>
      integrable_finset_sum _ (fun k _ => integrable_finset_sum _ (fun l _ => hf i j k l))))]
  simp_rw [integral_finset_sum _ (fun j _ => integrable_finset_sum _ (fun k _ =>
      integrable_finset_sum _ (fun l _ => hf _ j k l))),
    integral_finset_sum _ (fun k _ => integrable_finset_sum _ (fun l _ => hf _ _ k l)),
    integral_finset_sum _ (fun l _ => hf _ _ _ l)]
  simp_rw [f,integral_const_mul,gaussian_eta_cov h]
  have hs (i j : ι) :
      (∑ k,∑ l, C i j*C k l*(dlt i k*dlt j l+dlt i l*dlt j k)) = 2*(C i j)^2 := by
    simp only [mul_add,Finset.sum_add_distrib]
    have ha : (∑ k,∑ l,C i j*C k l*(dlt i k*dlt j l)) = (C i j)^2 := by
      simp [dlt,mul_ite,mul_assoc,pow_two,eq_comm]
    have hb : (∑ k,∑ l,C i j*C k l*(dlt i l*dlt j k)) = (C i j)^2 := by
      simp [dlt,mul_ite,mul_assoc,pow_two,eq_comm,←hsym i j]
    rw [ha,hb]
    ring
  simp_rw [hs,Finset.mul_sum]
end
end WassersteinHermite
