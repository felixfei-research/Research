import ChasmanActualAngularFactors

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 600000

def plateSqRadial {d:ℕ}(h:ℝ→ℝ)(x:Fin d→ℝ):ℝ:=h ((actualRadius x)^2)
def plateSqRadialTest {d:ℕ}(h:ℝ→ℝ)(i:Fin d)(x:Fin d→ℝ):ℝ:=x i*plateSqRadial h x
def plateSqRadialOperator (d:ℕ)(h:ℝ→ℝ)(t:ℝ):ℝ:=4*t*deriv (deriv h) t+(2*(d:ℝ)+4)*deriv h t

lemma plate_sq_radius_smooth (d:ℕ):ContDiff ℝ plateSmoothOrder (fun x:Fin d→ℝ=>(actualRadius x)^2):=by
  simp_rw [←plate_poly_radius_eval]
  exact (plate_poly_eval_smooth _).of_le le_top

lemma plate_sq_radial_smooth {d:ℕ}{h:ℝ→ℝ}(hh:ContDiff ℝ plateSmoothOrder h):
    ContDiff ℝ plateSmoothOrder (plateSqRadial (d:=d) h):=
  hh.comp (plate_sq_radius_smooth d)

lemma plate_smooth_deriv {h:ℝ→ℝ}(hh:ContDiff ℝ plateSmoothOrder h):
    ContDiff ℝ plateSmoothOrder (deriv h):=(hh.of_le plate_smooth_order_succ).deriv'

lemma plate_sq_radial_test_smooth {d:ℕ}{h:ℝ→ℝ}(hh:ContDiff ℝ plateSmoothOrder h)(i:Fin d):
    ContDiff ℝ plateSmoothOrder (plateSqRadialTest h i):=
  (contDiff_apply ℝ ℝ i).mul (plate_sq_radial_smooth hh)

lemma plate_sq_radial_partial {d:ℕ}{h:ℝ→ℝ}(hh:ContDiff ℝ plateSmoothOrder h)(j:Fin d)(x:Fin d→ℝ):
    platePartial (plateSqRadial h) j x=(2*x j)*plateSqRadial (deriv h) x:=by
  have hF:HasDerivAt h (deriv h ((actualRadius x)^2)) ((actualRadius x)^2):=
    ((hh.differentiable plate_smooth_order_one) _).hasDerivAt
  have hC:HasDerivAt (fun t:ℝ=>(actualRadius (actualRadialCoordinate x j t))^2) (2*x j) 0:=by
    simp_rw [actual_radius_sq]
    exact actual_radius_sq_coordinate_deriv x j
  have E:HasDerivAt h (deriv h ((actualRadius x)^2)) ((actualRadius (actualRadialCoordinate x j 0))^2):=by
    rw [actual_radial_coordinate_zero];exact hF
  have H:=E.comp 0 hC
  simpa [plateSqRadial,mul_comm (2*x j)] using
    (plate_partial_line_derivative ((plate_sq_radial_smooth (d:=d) hh).differentiable plate_smooth_order_one) x j).unique H

lemma plate_sq_radial_test_partial {d:ℕ}{h:ℝ→ℝ}(hh:ContDiff ℝ plateSmoothOrder h)(i j:Fin d):
    platePartial (plateSqRadialTest h i) j=
      (fun x=>actualDelta i j*plateSqRadial h x+2*x i*x j*plateSqRadial (deriv h) x):=by
  funext x
  unfold plateSqRadialTest
  rw [plate_partial_product (differentiable_apply i) ((plate_sq_radial_smooth hh).differentiable plate_smooth_order_one),
    plate_partial_coordinate,plate_sq_radial_partial hh]
  ring

lemma plate_sq_radial_test_second_diagonal {d:ℕ}{h:ℝ→ℝ}(hh:ContDiff ℝ plateSmoothOrder h)(i j:Fin d)(x:Fin d→ℝ):
    platePartial (platePartial (plateSqRadialTest h i) j) j x=
      4*actualDelta i j*x j*plateSqRadial (deriv h) x+
        2*x i*plateSqRadial (deriv h) x+4*x i*(x j)^2*plateSqRadial (deriv (deriv h)) x:=by
  rw [plate_sq_radial_test_partial hh]
  have hg:=plate_sq_radial_smooth (d:=d) hh
  have hg':=plate_sq_radial_smooth (d:=d) (plate_smooth_deriv hh)
  have A:Differentiable ℝ (fun y:Fin d→ℝ=>actualDelta i j*plateSqRadial h y):=
    (differentiable_const _).mul (hg.differentiable plate_smooth_order_one)
  have B:Differentiable ℝ (fun y:Fin d→ℝ=>2*y i*y j):=by fun_prop
  have C:Differentiable ℝ (fun y:Fin d→ℝ=>2*y i*y j*plateSqRadial (deriv h) y):=
    B.mul (hg'.differentiable plate_smooth_order_one)
  rw [plate_partial_add A C,plate_partial_product (differentiable_const _) (hg.differentiable plate_smooth_order_one),
    plate_partial_const,plate_sq_radial_partial hh,plate_partial_product B (hg'.differentiable plate_smooth_order_one),
    plate_sq_radial_partial (plate_smooth_deriv hh)]
  have E:platePartial (fun y:Fin d→ℝ=>2*y i*y j) j x=2*actualDelta i j*x j+2*x i:=by
    rw [plate_partial_product (by fun_prop:Differentiable ℝ (fun y:Fin d→ℝ=>2*y i)) (differentiable_apply j),
      plate_partial_product (differentiable_const _) (differentiable_apply i),plate_partial_const,
      plate_partial_coordinate,plate_partial_coordinate]
    simp [actualDelta]
  rw [E]
  ring

/-- On literal degree-one probes, the physical Euclidean Laplacian
is exactly the squared-radius differential operator. This holds at
the origin as well, since the probes are polynomial-coordinate compositions. -/
theorem plate_actual_squared_radial_laplace {d:ℕ}{h:ℝ→ℝ}
    (hh:ContDiff ℝ plateSmoothOrder h)(i:Fin d):
    plateLaplace (plateSqRadialTest h i)=plateSqRadialTest (plateSqRadialOperator d h) i:=by
  funext x
  unfold plateLaplace
  simp_rw [plate_sq_radial_test_second_diagonal hh,Finset.sum_add_distrib]
  have E:(∑j:Fin d,4*actualDelta i j*x j*plateSqRadial (deriv h) x)=4*x i*plateSqRadial (deriv h) x:=by
    simp [actualDelta,ite_mul,mul_ite]
  rw [E,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have J:(∑j:Fin d,4*x i*x j^2*plateSqRadial (deriv (deriv h)) x)=
    4*x i*(actualRadius x)^2*plateSqRadial (deriv (deriv h)) x:=by
    rw [actual_radius_sq,Finset.mul_sum,Finset.sum_mul]
  rw [J]
  unfold plateSqRadialTest plateSqRadialOperator plateSqRadial
  ring

lemma plate_squared_radial_support {d:ℕ}{h:ℝ→ℝ}(hc:tsupport h⊆Ioo (0:ℝ) 1)
    (hS:HasCompactSupport h)(i:Fin d):
    ∃K:Set (Fin d→ℝ),IsCompact K∧K⊆actualOriginBall d∧tsupport (plateSqRadialTest h i)⊆K:=by
  let K: Set (Fin d→ℝ):=(fun x=>(actualRadius x)^2)⁻¹' tsupport h
  have hKc:IsClosed K:=isClosed_closure.preimage (actual_radius_continuous.pow 2)
  have hKB:K⊆actualOriginBall d:=by
    intro x hx
    have ht:actualRadius x^2∈Ioo (0:ℝ) 1:=hc hx
    rw [actual_originBall_eq_radiusBall]
    change actualRadius x<1
    by_contra! hz
    nlinarith only [ht.2,hz,sq_nonneg (actualRadius x-1)]
  have hK:IsCompact K:=(actual_originBall_bounded d).isCompact_closure.of_isClosed_subset hKc (hKB.trans subset_closure)
  refine ⟨K,hK,hKB,closure_minimal ?_ hKc⟩
  intro x hx
  change actualRadius x^2∈tsupport h
  apply subset_tsupport
  by_contra H
  apply hx
  have Hz:h (actualRadius x^2)=0:=not_not.mp H
  simp [plateSqRadialTest,plateSqRadial,Hz]

def plateMakeSquaredRadialTest {d:ℕ}{h:ℝ→ℝ}(hh:ContDiff ℝ plateSmoothOrder h)
    (hc:tsupport h⊆Ioo (0:ℝ) 1)(hS:HasCompactSupport h)(i:Fin d):PlateCompactTest d where
  f:=plateSqRadialTest h i
  smooth:=plate_sq_radial_test_smooth hh i
  compact:=by
    obtain ⟨K,hK,_,hSub⟩:=plate_squared_radial_support hc hS i
    exact HasCompactSupport.of_support_subset_isCompact hK ((subset_tsupport _).trans hSub)
  inside:=by
    obtain ⟨K,_,hKB,hSub⟩:=plate_squared_radial_support hc hS i
    exact hSub.trans hKB

#print axioms plate_actual_squared_radial_laplace
#print axioms plate_squared_radial_support
end
end ChasmanFreePlate
