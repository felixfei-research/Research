import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.FactorizedRational
import Mathlib.Tactic

noncomputable section
namespace MZPoleCluster
open Set Filter Metric Complex
open scoped BigOperators Topology

theorem contour_inv_sub (c w : ℂ) {R : ℝ} (hw : w ∈ ball c R) :
    (∮ z in C(c,R), (z-w)⁻¹) = 2*Real.pi*Complex.I := by
  have H : DiffContOnCl ℂ (fun _ : ℂ => (1:ℂ)) (ball c R) :=
    ⟨differentiableOn_const _,continuousOn_const⟩
  simpa only [smul_eq_mul,mul_one] using H.circleIntegral_sub_inv_smul hw

theorem logarithmic_derivative_mul {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z)
    (hf0 : f z ≠ 0) (hg0 : g z ≠ 0) :
    deriv (fun w => f w*g w) z/(f z*g z) = deriv f z/f z + deriv g z/g z := by
  change deriv (f*g) z/(f z*g z) = _
  rw [deriv_mul hf hg]
  field_simp

theorem logarithmic_derivative_pow_sub {a z : ℂ} (hz : z≠a) (n : ℕ) :
    deriv (fun w : ℂ => (w-a)^n) z / (z-a)^n = (n:ℂ)/(z-a) := by
  induction n with
  | zero => simp
  | succ n IH =>
    have HA : DifferentiableAt ℂ (fun w : ℂ => (w-a)^n) z :=
      ((differentiableAt_id.sub_const a).pow _)
    have HB : DifferentiableAt ℂ (fun w : ℂ => w-a) z := differentiableAt_id.sub_const a
    simp only [pow_succ]
    rw [logarithmic_derivative_mul HA HB (pow_ne_zero _ (sub_ne_zero.mpr hz)) (sub_ne_zero.mpr hz),IH]
    simp only [deriv_sub_const,deriv_id'',Nat.cast_succ,add_div]

theorem logarithmic_derivative_poly {T : Type*} (s : Finset T) (a : T→ℂ) (m : T→ℕ) (z : ℂ)
    (hz : ∀ i∈s, z≠a i) :
    deriv (fun w : ℂ => ∏ i∈s,(w-a i)^m i) z / (∏ i∈s,(z-a i)^m i) =
      ∑ i∈s, (m i:ℂ)/(z-a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi IH =>
    simp only [Finset.prod_insert hi,Finset.sum_insert hi]
    have H : DifferentiableAt ℂ (fun w : ℂ => ∏ j∈s,(w-a j)^m j) z := by
      fun_prop
    have B : ∏ j∈s,(z-a j)^m j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj =>
      pow_ne_zero _ (sub_ne_zero.mpr (hz j (Finset.mem_insert_of_mem hj)))
    have Hi := hz i (Finset.mem_insert_self _ _)
    have HA : DifferentiableAt ℂ (fun w : ℂ => (w-a i)^m i) z := by fun_prop
    rw [logarithmic_derivative_mul HA H (pow_ne_zero _ (sub_ne_zero.mpr Hi)) B,
      logarithmic_derivative_pow_sub Hi,IH (fun j hj => hz j (Finset.mem_insert_of_mem hj))]

#print axioms logarithmic_derivative_poly
end MZPoleCluster

namespace MZPoleCluster
open Set Filter Metric Complex
open scoped BigOperators Topology

set_option maxHeartbeats 600000 in
theorem contour_finset_sum {T : Type*} (s : Finset T) (w : T → ℂ → ℂ) (c : ℂ) (R : ℝ)
    (h : ∀ i∈s,CircleIntegrable (w i) c R) :
    (∮ z in C(c,R), ∑ i∈s,w i z) = ∑ i∈s,(∮ z in C(c,R),w i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [circleIntegral]
  | insert i t hi IH =>
    simp only [Finset.sum_insert hi]
    have H (j : T) (hj : j∈t) := h j (Finset.mem_insert_of_mem hj)
    have Ht : CircleIntegrable (fun z => ∑ j∈t,w j z) c R := by
      rw [show (fun z => ∑ j∈t,w j z) = (∑ j∈t,w j) by funext z; simp only [Finset.sum_apply]]
      exact CircleIntegrable.sum t H
    rw [circleIntegral.integral_add (h i (Finset.mem_insert_self _ _)) Ht,IH H]

set_option maxHeartbeats 600000 in
theorem contour_integral_factorization {T : Type*} (s : Finset T) (a : T→ℂ) (m : T→ℕ)
    (c : ℂ) {R : ℝ} (hR : 0<R) (ha : ∀ i∈s, a i∈ball c R)
    (v : ℂ→ℂ) (hv : AnalyticOnNhd ℂ v (closedBall c R))
    (hv₀ : ∀ z∈closedBall c R, v z≠0) :
    let f := fun w : ℂ => (∏ i∈s,(w-a i)^m i)*v w
    (∮ z in C(c,R), deriv f z/f z) = (2*Real.pi*Complex.I)*(∑ i∈s,(m i:ℂ)) := by
  classical
  let f := fun w : ℂ => (∏ i∈s,(w-a i)^m i)*v w
  let w i := fun z : ℂ => (m i:ℂ)/(z-a i)
  have hw (z : ℂ) (hz : z∈sphere c R) (i : T) (hi : i∈s) : z≠a i := by
    intro eq
    have K := ha i hi
    rw [← eq,mem_ball] at K
    exact (not_lt_of_ge (mem_sphere.mp hz).ge) K
  have he : EqOn (fun z => deriv f z/f z) (fun z => (∑ i∈s,w i z)+deriv v z/v z) (sphere c R) := by
    intro z hz
    have hD : DifferentiableAt ℂ (fun z : ℂ => ∏ i∈s,(z-a i)^m i) z := by fun_prop
    have B : ∏ i∈s,(z-a i)^m i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi => pow_ne_zero _ (sub_ne_zero.mpr (hw z hz i hi))
    have hvz := hv z (sphere_subset_closedBall hz)
    change deriv (fun w : ℂ => (∏ i∈s,(w-a i)^m i)*v w) z / ((∏ i∈s,(z-a i)^m i)*v z) = _
    rw [logarithmic_derivative_mul hD hvz.differentiableAt B (hv₀ z (sphere_subset_closedBall hz)),
      logarithmic_derivative_poly s a m z (hw z hz)]
  have hwi (i : T) (hi : i∈s) : CircleIntegrable (w i) c R :=
    (continuousOn_const.div (continuousOn_id.sub continuousOn_const) (fun z hz => sub_ne_zero.mpr (hw z hz i hi))).circleIntegrable hR.le
  have hV : AnalyticOnNhd ℂ (fun z => deriv v z/v z) (closedBall c R) :=
    hv.deriv.div hv hv₀
  have I₀ : (∮ z in C(c,R), deriv v z/v z)=0 :=
    Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable (s:=∅) hR.le Set.countable_empty
      hV.continuousOn (fun z hz => (hV z (ball_subset_closedBall hz.1)).differentiableAt)
  have Iw (i : T) (hi : i∈s) : (∮ z in C(c,R), w i z) = (2*Real.pi*Complex.I)*(m i:ℂ) := by
    unfold w
    simp_rw [div_eq_mul_inv]
    rw [circleIntegral.integral_const_mul,contour_inv_sub c (a i) (ha i hi),mul_comm]
  have Hi : CircleIntegrable (fun z => ∑ i∈s,w i z) c R := by
    rw [show (fun z => ∑ j∈s,w j z) = (∑ j∈s,w j) by funext z; simp only [Finset.sum_apply]]
    exact CircleIntegrable.sum s hwi
  have Sum := contour_finset_sum s w c R hwi
  change (∮ z in C(c,R), deriv f z/f z) = _
  rw [circleIntegral.integral_congr hR.le he,circleIntegral.integral_add Hi
    ((hV.continuousOn.mono sphere_subset_closedBall).circleIntegrable hR.le),I₀,add_zero,Sum,Finset.mul_sum]
  exact Finset.sum_congr rfl Iw

#print axioms contour_integral_factorization
end MZPoleCluster
