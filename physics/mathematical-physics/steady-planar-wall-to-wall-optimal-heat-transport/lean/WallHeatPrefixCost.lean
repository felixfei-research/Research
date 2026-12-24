import WallHeatActualScales
open Finset Real
noncomputable section
namespace PlanarWallHeat

/-- The actual geometric convolution with weight 4^{i-j} on the
prefixConvolution energy square roots, with zero extension. -/
def prefixConvolution (a : ℕ→ℝ) (j : ℕ) :=
   ∑ i∈Finset.range (j+1),(1/4:ℝ)^(j-i)*a i

theorem prefix_zero (a : ℕ→ℝ) : prefixConvolution a 0=a 0 := by simp [prefixConvolution]

theorem actual_prefix_recurrence (a : ℕ→ℝ) (j : ℕ) :
    prefixConvolution a (j+1)=a (j+1)+(1/4)*prefixConvolution a j := by
  unfold prefixConvolution
  rw [Finset.sum_range_succ]
  simp only [Nat.sub_self,pow_zero,one_mul]
  rw [Finset.mul_sum]
  have he : (∑ i∈Finset.range (j+1),(1/4:ℝ)^(j+1-i)*a i)=
      ∑ i∈Finset.range (j+1),(1/4:ℝ)*((1/4:ℝ)^(j-i)*a i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i≤j := by have := mem_range.mp hi; omega
    rw [show j+1-i=(j-i)+1 by omega,pow_succ]
    ring
  rw [he]
  ring

theorem prefix_nonnegative (a : ℕ→ℝ) (j : ℕ) (ha : ∀ i,0≤a i) :
    0≤prefixConvolution a j := by
  unfold prefixConvolution
  apply Finset.sum_nonneg
  intro i hi
  exact mul_nonneg (by positivity) (ha i)

/-- A direct finite convolution estimate for the actual weight, avoiding
an abstract or assumed Young inequality. Includes the endpoint remainder. -/
theorem actual_prefix_square_sum (a : ℕ→ℝ) (m : ℕ) :
    (∑ j∈Finset.range (m+1),(prefixConvolution a j)^2)+(prefixConvolution a m)^2/7≤
      (16/7:ℝ)*∑ j∈Finset.range (m+1),(a j)^2 := by
  induction m with
  | zero =>
      simp [prefix_zero]
      nlinarith [sq_nonneg (a 0)]
  | succ j ih =>
      rw [Finset.sum_range_succ (f:=fun x => (prefixConvolution a x)^2),
        Finset.sum_range_succ (f:=fun x => (a x)^2)]
      have he : (prefixConvolution a (j+1))^2≤2*(a (j+1))^2+(prefixConvolution a j)^2/8 := by
        rw [actual_prefix_recurrence]
        nlinarith [sq_nonneg (a (j+1)-prefixConvolution a j/4)]
      linarith

/-- The precise prefixConvolution integral bound r_j≤√2∑4^{i-j}a_i leads
to Σ r_j² ≤ (32/7) E_u. It suffices for the paper's universal constant. -/
theorem actual_prefix_energy_bound (a r : ℕ→ℝ) (m : ℕ) (Eu : ℝ)
    (ha : ∀ j,0≤a j) (hr : ∀ j∈Finset.range m,0≤r j ∧ r j≤Real.sqrt 2*prefixConvolution a j)
    (hE : ∑ j∈Finset.range m,(a j)^2≤Eu) :
    (∑ j∈Finset.range m,(r j)^2)≤(32/7:ℝ)*Eu := by
  by_cases hm : m=0
  · subst m
    simp at hE ⊢
    linarith
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  have hp := actual_prefix_square_sum a k
  have hpt := sq_nonneg (prefixConvolution a k)
  have hs : (∑ j∈Finset.range (k+1),(r j)^2)≤
      ∑ j∈Finset.range (k+1),2*(prefixConvolution a j)^2 := by
    apply Finset.sum_le_sum
    intro j hj
    have hh := pow_le_pow_left₀ (hr j hj).1 (hr j hj).2 2
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)] at hh
    exact hh
  rw [← Finset.mul_sum] at hs
  nlinarith only [hp,hpt,hs,hE]

/-- Total reciprocal interval lengths in the paper, with exact geometric
factor 16/15 and starting scale L_0=16A. -/
theorem actual_geometric_inverse_lengths (A : ℝ) (m : ℕ) (hA : 0<A) :
    (∑ j∈Finset.range m,(L A j)⁻¹)≤1/(15*A) := by
  have hL (j : ℕ) : (L A j)⁻¹=(1/(16*A))*(1/16:ℝ)^j := by
    unfold L
    rw [mul_inv_rev,div_eq_mul_inv,one_mul,div_pow,one_pow,one_div]
    ring
  simp_rw [hL]
  rw [← Finset.mul_sum]
  have hgeom : (∑ j∈Finset.range m,(1/16:ℝ)^j)≤16/15 := by
    have hh := geom_sum_mul (1/16:ℝ) m
    have hp : 0≤(1/16:ℝ)^m := by positivity
    change (∑ i∈Finset.range m,(1/16:ℝ)^i)*((1/16:ℝ)-1)=(1/16:ℝ)^m-1 at hh
    linarith
  calc
    _ ≤ (1/(16*A))*(16/15) := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = _ := by ring

#print axioms actual_prefix_recurrence
#print axioms actual_prefix_square_sum
#print axioms actual_prefix_energy_bound
#print axioms actual_geometric_inverse_lengths
end PlanarWallHeat

