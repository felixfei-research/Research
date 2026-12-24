import WallHeatPrefixCost
import Mathlib.Analysis.InnerProductSpace.Basic
open Finset Real
noncomputable section
namespace PlanarWallHeat
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The exact orthogonal-family sum of squares used separately for R_j
and S_j. No cross-family orthogonality is imposed. -/
theorem orthogonal_family_energy {ι : Type*} [DecidableEq ι]
    (G : Finset ι) (f : ι→E)
    (horth : ∀ i∈G, ∀ j∈G, i≠j → inner ℝ (f i) (f j)=0) :
    ‖∑ i∈G,f i‖^2=∑ i∈G,‖f i‖^2 := by
  classical
  induction G using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hS : ∀ k∈S, ∀ j∈S, k≠j → inner ℝ (f k) (f j)=0 := by
      intro k hk j hj hne
      exact horth k (mem_insert_of_mem hk) j (mem_insert_of_mem hj) hne
    have hx : inner ℝ (f i) (∑ j∈S,f j)=0 := by
      rw [inner_sum]
      apply Finset.sum_eq_zero
      intro j hj
      exact horth i (mem_insert_self _ _) j (mem_insert_of_mem hj) (by
        intro h; subst j; exact hi hj)
    rw [Finset.sum_insert hi,Finset.sum_insert hi,norm_add_sq_real,hx,ih hS]
    ring

/-- Actual gradient decomposition ∇F_j=R_j+S_j in a real Hilbert space.
The two families each have disjoint support, but R_i may overlap S_j. -/
theorem actual_gradient_cross_cost {ι : Type*} [DecidableEq ι]
    (G : Finset ι) (R S : ι→E) (c d : ι→ℝ) (C : ℝ)
    (hR : ∀ i∈G, ∀ j∈G, i≠j → inner ℝ (R i) (R j)=0)
    (hS : ∀ i∈G, ∀ j∈G, i≠j → inner ℝ (S i) (S j)=0)
    (hcost : ∀ i∈G, ‖R i‖^2+‖S i‖^2≤C*d i) :
    ‖∑ i∈G,c i • (R i+S i)‖^2≤2*C*(∑ i∈G,(c i)^2*d i) := by
  let X := ∑ i∈G,c i • R i
  let Y := ∑ i∈G,c i • S i
  have he : (∑ i∈G,c i • (R i+S i))=X+Y := by unfold X Y; simp only [smul_add,Finset.sum_add_distrib]
  have hRX := orthogonal_family_energy G (fun i=>c i • R i) (by
    intro i hi j hj hne
    rw [real_inner_smul_left,real_inner_smul_right,hR i hi j hj hne]
    ring)
  have hSX := orthogonal_family_energy G (fun i=>c i • S i) (by
    intro i hi j hj hne
    rw [real_inner_smul_left,real_inner_smul_right,hS i hi j hj hne]
    ring)
  change ‖X‖^2=∑ i∈G,‖c i • R i‖^2 at hRX
  change ‖Y‖^2=∑ i∈G,‖c i • S i‖^2 at hSX
  simp_rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at hRX hSX
  have hs : ‖X+Y‖^2≤2*(‖X‖^2+‖Y‖^2) := by
    have hh := sq_nonneg ‖X-Y‖
    rw [norm_sub_sq_real] at hh
    rw [norm_add_sq_real]
    linarith
  rw [hRX,hSX] at hs
  have hs' : ‖X+Y‖^2≤2*(∑ i∈G,((c i)^2*‖R i‖^2+(c i)^2*‖S i‖^2)) := by
    rw [Finset.sum_add_distrib]
    exact hs
  have hSum : (∑ i∈G,((c i)^2*‖R i‖^2+(c i)^2*‖S i‖^2))≤
      C*∑ i∈G,(c i)^2*d i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hh := mul_le_mul_of_nonneg_left (hcost i hi) (sq_nonneg (c i))
    nlinarith only [hh]
  rw [he]
  linarith only [hs',hSum]

/-- True Cauchy--Schwarz harmonic-mean bound for the actual positive
costs d_j used in (3.5). -/
theorem reciprocal_cost_cauchy {ι : Type*} (G : Finset ι) (d : ι→ℝ)
    (hd : ∀ i∈G,0<d i) :
    (G.card:ℝ)^2≤(∑ i∈G,d i)*(∑ i∈G,(d i)⁻¹) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq G
    (fun i => Real.sqrt (d i)) (fun i => (Real.sqrt (d i))⁻¹)
  have h1 : (∑ i∈G,Real.sqrt (d i)*(Real.sqrt (d i))⁻¹)=(G.card:ℝ) := by
    calc
      _ = ∑ _i∈G,(1:ℝ) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (hd i hi))
      _ = _ := by simp
  have h2 : (∑ i∈G,(Real.sqrt (d i))^2)=∑ i∈G,d i := by
    apply Finset.sum_congr rfl
    intro i hi
    exact Real.sq_sqrt (hd i hi).le
  have h3 : (∑ i∈G,((Real.sqrt (d i))⁻¹)^2)=∑ i∈G,(d i)⁻¹ := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [inv_pow,Real.sq_sqrt (hd i hi).le]
  rwa [h1,h2,h3] at h

/-- Combining the actual good-scale pairings and actual split gradient
cost, choose c_j=1/d_j. The bound corresponds to the squared dual
norm A of the genuine linear functional. -/
theorem actual_dual_cost_lower {ι : Type*} [DecidableEq ι]
    (G : Finset ι) (R S : ι→E) (d : ι→ℝ) (C A : ℝ) (φ : E→ₗ[ℝ]ℝ)
    (hG : G.Nonempty) (hd : ∀ i∈G,0<d i) (hC : 0<C) (hA : 0≤A)
    (hR : ∀ i∈G, ∀ j∈G, i≠j → inner ℝ (R i) (R j)=0)
    (hS : ∀ i∈G, ∀ j∈G, i≠j → inner ℝ (S i) (S j)=0)
    (hcost : ∀ i∈G, ‖R i‖^2+‖S i‖^2≤C*d i)
    (hpair : ∀ i∈G, 1/2≤φ (R i+S i))
    (hdual : ∀ w, (φ w)^2≤A*‖w‖^2) :
    (∑ i∈G,(d i)⁻¹)≤8*C*A ∧ (G.card:ℝ)^2≤8*C*A*(∑ i∈G,d i) := by
  let w := ∑ i∈G,(d i)⁻¹ • (R i+S i)
  let Q := ∑ i∈G,(d i)⁻¹
  have hQ : 0<Q := Finset.sum_pos (fun i hi => inv_pos.mpr (hd i hi)) hG
  have hgrad := actual_gradient_cross_cost G R S (fun i => (d i)⁻¹) d C hR hS hcost
  change ‖w‖^2≤2*C*(∑ i∈G,((d i)⁻¹)^2*d i) at hgrad
  have hq : (∑ i∈G,((d i)⁻¹)^2*d i)=Q := by
    unfold Q
    apply Finset.sum_congr rfl
    intro i hi
    field_simp [(hd i hi).ne']
  rw [hq] at hgrad
  have hP : Q/2≤φ w := by
    unfold Q w
    rw [map_sum]
    simp only [map_smul,smul_eq_mul]
    rw [div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    simpa [one_div] using mul_le_mul_of_nonneg_left (hpair i hi) (inv_nonneg.mpr (hd i hi).le)
  have hPP := pow_le_pow_left₀ (by positivity : 0≤Q/2) hP 2
  have hd1 := mul_le_mul_of_nonneg_left hgrad hA
  have hdu := hdual w
  have hq2 : Q^2≤8*C*A*Q := by nlinarith only [hPP,hd1,hdu]
  have hq3 : Q≤8*C*A := by
    apply le_of_mul_le_mul_right _ hQ
    nlinarith only [hq2]
  have hcs := reciprocal_cost_cauchy G d hd
  change (G.card:ℝ)^2≤(∑ i∈G,d i)*Q at hcs
  have hdpos : 0≤∑ i∈G,d i := Finset.sum_nonneg (fun i hi => (hd i hi).le)
  refine ⟨hq3,?_⟩
  nlinarith only [hcs,mul_le_mul_of_nonneg_left hq3 hdpos]

#print axioms orthogonal_family_energy
#print axioms actual_gradient_cross_cost
#print axioms reciprocal_cost_cauchy
#print axioms actual_dual_cost_lower
end PlanarWallHeat

