import NonMongeWaveSquare

noncomputable section
open scoped BigOperators
namespace NonMongeCoulomb

/-- The Hessian root acts only on the normal bundle. The array dN gives
the displacement derivatives from the tubular footpoint. -/
theorem normal_root_divergence_from_raw_jets
    (root P dN dA : Cartesian→Cartesian→ℝ)
    (n : Cartesian→ℝ) (r L : ℝ)
    (hL : 0≤L)
    (hRoot : ∀ i j, |root i j|≤L)
    (hDx : ∀ i j, |dA i j|≤L)
    (hn : ∀ j, |n j|≤r)
    (hDist : ∀ i j, |dN i j-P i j|≤L*r)
    (hProj : ∀ i, ∑ j, root i j * P i j = root i i) :
    |(∑ i, ∑ j, (dA i j*n j+root i j*dN i j)) - ∑ i, root i i|
      ≤ 81*(L+L^2)*r := by
  have he : ((∑ i, ∑ j, (dA i j*n j+root i j*dN i j)) - ∑ i, root i i) =
      ∑ i, ∑ j, (dA i j*n j+root i j*(dN i j-P i j)) := by
    rw [show (∑ i, root i i) = ∑ i, ∑ j, root i j*P i j by simp [hProj]]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hb (i j : Cartesian) :
      |dA i j*n j+root i j*(dN i j-P i j)|≤(L+L^2)*r := by
    calc
      _ ≤ |dA i j*n j|+|root i j*(dN i j-P i j)| := abs_add_le _ _
      _ ≤ L*r+L*(L*r) := by
        rw [abs_mul,abs_mul]
        exact add_le_add (mul_le_mul (hDx i j) (hn j) (abs_nonneg _) hL)
          (mul_le_mul (hRoot i j) (hDist i j) (abs_nonneg _) hL)
      _ = _ := by ring
  rw [he]
  calc
    _ ≤ ∑ i : Cartesian, |∑ j : Cartesian, (dA i j*n j+root i j*(dN i j-P i j))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Cartesian, ∑ j : Cartesian, (L+L^2)*r := by
      apply Finset.sum_le_sum
      intro i _
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (fun j _ => hb i j))
    _ = _ := by norm_num [Cartesian,Fintype.card_prod]; ring

theorem normal_radius_cross_from_raw_jets
    (root : Cartesian→Cartesian→ℝ) (n dr : Cartesian→ℝ) (r L : ℝ)
    (hL : 0≤L) (hRoot : ∀ i j, |root i j|≤L)
    (hn : ∀ j, |n j|≤r) (hDr : ∀ i, |dr i|≤L) :
    |∑ i, dr i*(∑ j, root i j*n j)|≤81*L^2*r := by
  simp only [Finset.mul_sum]
  have hh (i j : Cartesian) : |dr i*(root i j*n j)|≤L^2*r := by
    rw [abs_mul,abs_mul]
    calc
      _ ≤ L*(L*r) := mul_le_mul (hDr i) (mul_le_mul (hRoot i j) (hn j) (abs_nonneg _) hL) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hL
      _ = _ := by ring
  calc
    _ ≤ ∑ i : Cartesian, |∑ j : Cartesian, dr i*(root i j*n j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Cartesian, ∑ j : Cartesian, L^2*r := by
      apply Finset.sum_le_sum
      intro i _
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hh i j)
    _ = _ := by norm_num [Cartesian,Fintype.card_prod]; ring

end NonMongeCoulomb
