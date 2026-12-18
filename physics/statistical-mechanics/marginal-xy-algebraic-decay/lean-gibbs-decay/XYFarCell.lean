import XYNearAggregate
open Finset
noncomputable section
namespace MarginalXY

theorem separated_cell_cost {V : Type*} (P : Finset (V × V))
    (r : V → ℝ) (dist K : V → V → ℝ)
    (ε B : ℝ) (he : 0 ≤ ε) (hB : 0 ≤ B)
    (m j d : ℕ) (hd : 2 ≤ d) (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i) (hg' : ∀ i, g i ≤ 1)
    (hcount : (P.card:ℝ) ≤ 625*((2:ℝ)^j)^2*((2:ℝ)^(j+d))^2)
    (hbind : ∀ p ∈ P, (2:ℝ)^j ≤ r p.1 ∧ r p.1 ≤ (2:ℝ)^(j+1) ∧
       (2:ℝ)^(j+d) ≤ r p.2 ∧ r p.2 ≤ (2:ℝ)^(j+d+1) ∧
       r p.2-r p.1 ≤ dist p.1 p.2 ∧
       0 ≤ K p.1 p.2 ∧ K p.1 p.2 ≤ B/(1+dist p.1 p.2)^4) :
    (∑ p ∈ P, K p.1 p.2 *
      (Real.cosh (radialShift ε m g (r p.1)-radialShift ε m g (r p.2))-1)) ≤
      (10000*B*ε^2)*(1/4:ℝ)^d*Real.exp (ε*((d:ℝ)+1))*((d:ℝ)+1)*
        ∑ i ∈ Icc j (j+d), XYShell.profile m g i := by
  let R := ε^2 * Real.exp (ε*((d:ℝ)+1))*((d:ℝ)+1) * ∑ i ∈ Icc j (j+d), XYShell.profile m g i
  have hsum : 0 ≤ ∑ i ∈ Icc j (j+d), XYShell.profile m g i := by
    apply sum_nonneg
    intro i _
    unfold XYShell.profile
    split <;> positivity
  have hR : 0 ≤ R := by unfold R; positivity
  have hpow : (2:ℝ)^(j+d) = (2:ℝ)^(j+d-1)*2 := by
    rw [← pow_succ, show j+d-1+1=j+d by omega]
  have hpoint (p : V × V) (hp : p ∈ P) :
      K p.1 p.2 * (Real.cosh (radialShift ε m g (r p.1)-radialShift ε m g (r p.2))-1) ≤
      B / ((2:ℝ)^(j+d-1))^4 * R := by
    obtain ⟨hr,hr',hs,hs',hdist,hK,hK'⟩ := hbind p hp
    have hx : (2:ℝ)^(j+1) ≤ (2:ℝ)^(j+d-1) :=
      pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega)
    have hy : (2:ℝ)^(j+d-1) ≤ 1+dist p.1 p.2 := by linarith
    have hc : K p.1 p.2 ≤ B/((2:ℝ)^(j+d-1))^4 :=
      hK'.trans (div_le_div_of_nonneg_left hB (by positivity) (pow_le_pow_left₀ (by positivity) hy _))
    have hprof := separated_pair_cosh_bound ε he m j d g hg hg' _ _ hr hr' hs hs'
    exact mul_le_mul hc hprof (sub_nonneg.mpr (Real.one_le_cosh _)) (by positivity)
  calc
    _ ≤ ∑ _p ∈ P, B/((2:ℝ)^(j+d-1))^4*R := sum_le_sum hpoint
    _ = (P.card:ℝ)*(B/((2:ℝ)^(j+d-1))^4*R) := by simp
    _ ≤ (625*((2:ℝ)^j)^2*((2:ℝ)^(j+d))^2) * (B/((2:ℝ)^(j+d-1))^4*R) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = _ := by
      have he1 : (2:ℝ)^(j+d-1) = (2:ℝ)^(j+d)/2 := by linarith
      rw [he1,pow_add,div_pow,div_pow,one_pow]
      unfold R
      field_simp
      ring_nf
      rw [show (4:ℝ)^d = (2:ℝ)^(d*2) by rw [mul_comm d 2,pow_mul]; norm_num]

#print axioms separated_cell_cost
end MarginalXY
