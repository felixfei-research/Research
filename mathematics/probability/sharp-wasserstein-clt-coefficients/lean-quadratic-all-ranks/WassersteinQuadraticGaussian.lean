import WassersteinHermiteOriginalDraft
import WassersteinCellMain

open MeasureTheory
open scoped BigOperators RealInnerProductSpace
namespace WassersteinHermite
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def dlt (i j : ι) : ℝ := if i=j then 1 else 0
def eta (b : OrthonormalBasis ι ℝ E) (i j : ι) (x : E) : ℝ :=
  b.repr x i * b.repr x j - dlt i j

structure GaussianRawMoments (b : OrthonormalBasis ι ℝ E) : Prop where
  secondInt : ∀ i j, Integrable (fun x => b.repr x i * b.repr x j) (standardGaussianMeasure E)
  fourthInt : ∀ i j k l, Integrable
    (fun x => b.repr x i * b.repr x j * (b.repr x k * b.repr x l)) (standardGaussianMeasure E)
  orderTwo : ∀ i j, (∫ x, b.repr x i * b.repr x j ∂standardGaussianMeasure E) = dlt i j
  orderFour : ∀ i j k l,
    (∫ x, b.repr x i * b.repr x j * (b.repr x k * b.repr x l) ∂standardGaussianMeasure E) =
      dlt i j * dlt k l + dlt i k * dlt j l + dlt i l * dlt j k

lemma gaussian_eta_expand (b : OrthonormalBasis ι ℝ E) (i j k l : ι) (x : E) :
    eta b i j x * eta b k l x =
      (b.repr x i * b.repr x j * (b.repr x k * b.repr x l) - dlt i j * (b.repr x k * b.repr x l)) -
      dlt k l * (b.repr x i * b.repr x j) + dlt i j * dlt k l := by
  unfold eta
  ring

variable [IsProbabilityMeasure (standardGaussianMeasure E)]

lemma gaussian_eta_int {b : OrthonormalBasis ι ℝ E} (h : GaussianRawMoments b) (i j k l : ι) :
    Integrable (fun x => eta b i j x * eta b k l x) (standardGaussianMeasure E) := by
  simp_rw [gaussian_eta_expand]
  exact (((h.fourthInt i j k l).sub ((h.secondInt k l).const_mul _)).sub
    ((h.secondInt i j).const_mul _)).add (integrable_const _)

lemma gaussian_eta_cov {b : OrthonormalBasis ι ℝ E} (h : GaussianRawMoments b) (i j k l : ι) :
    (∫ x, eta b i j x * eta b k l x ∂standardGaussianMeasure E) =
      dlt i k * dlt j l + dlt i l * dlt j k := by
  let μ := standardGaussianMeasure E
  let f := fun x : E=> b.repr x i*b.repr x j*(b.repr x k*b.repr x l)
  let g := fun x : E=> dlt i j*(b.repr x k*b.repr x l)
  let t := fun x : E=> dlt k l*(b.repr x i*b.repr x j)
  have hf : Integrable f μ := h.fourthInt _ _ _ _
  have hg : Integrable g μ := (h.secondInt _ _).const_mul _
  have ht : Integrable t μ := (h.secondInt _ _).const_mul _
  simp_rw [gaussian_eta_expand]
  change (∫ x, f x-g x-t x+dlt i j*dlt k l ∂μ) = _
  have hs : Integrable (fun x => f x-g x-t x) μ := (hf.sub hg).sub ht
  have hs' : Integrable (fun x => f x-g x) μ := hf.sub hg
  rw [integral_add hs (integrable_const _),integral_sub hs' ht,integral_sub hf hg]
  dsimp [μ,f,g,t]
  rw [integral_const_mul,integral_const_mul,h.orderFour,h.orderTwo,h.orderTwo]
  simp
  ring
end
end WassersteinHermite
