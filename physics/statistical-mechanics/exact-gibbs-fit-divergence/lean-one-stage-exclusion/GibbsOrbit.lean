import GibbsPenaltyCompare
open scoped BigOperators
namespace GibbsFit.Binary
structure OrbitTerm where
  supp : Finset ℕ
  nonempty : supp.Nonempty
  value : (supp → Bool) → ℝ

noncomputable def OrbitTerm.cap (d : OrbitTerm) : ℝ := by
  classical
  exact Finset.univ.sup' Finset.univ_nonempty (fun x => |d.value x|)
theorem OrbitTerm.le_cap (d : OrbitTerm) (x : d.supp → Bool) : |d.value x| ≤ d.cap := by
  classical
  exact Finset.le_sup' (fun x => |d.value x|) (Finset.mem_univ x)
theorem OrbitTerm.cap_nonneg (d : OrbitTerm) : 0 ≤ d.cap :=
  (abs_nonneg _).trans (d.le_cap (fun _ => false))
noncomputable def OrbitTerm.normB (d : OrbitTerm) : ℝ := (d.supp.card:ℝ)*d.cap

def sampleOrbit {N : ℕ} [NeZero N] (d : OrbitTerm) (u : Fin N → Bool) (i : Fin N) : d.supp → Bool :=
  fun j => u (i+Fin.ofNat N j.val)
noncomputable def orbitCircleEnergy {N : ℕ} [NeZero N] (d : OrbitTerm) (u : Fin N → Bool) : ℝ :=
  ∑ i, d.value (sampleOrbit d u i)

theorem one_orbit_circle_bound {N : ℕ} [NeZero N] (d : OrbitTerm) (u : Fin N → Bool) :
    |orbitCircleEnergy d u| ≤ (N:ℝ) * d.cap := by
  calc
    _ ≤ ∑ i : Fin N, |d.value (sampleOrbit d u i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin N, d.cap := Finset.sum_le_sum (fun i _ => d.le_cap _)
    _ = _ := by simp

theorem one_orbit_circle_flip {N : ℕ} [NeZero N] (d : OrbitTerm)
    (u : Fin N → Bool) (z : Fin N) :
    |orbitCircleEnergy d (flip z u)-orbitCircleEnergy d u| ≤ 2*d.normB := by
  classical
  let p (i : Fin N) (j : d.supp) : ℝ := if i+Fin.ofNat N j.val=z then 1 else 0
  have hp₀ (i : Fin N) (j : d.supp) : 0 ≤ p i j := by dsimp [p]; split <;> norm_num
  have hrow (i : Fin N) :
      |d.value (sampleOrbit d (flip z u) i)-d.value (sampleOrbit d u i)| ≤
        (2*d.cap) * ∑ j : d.supp, p i j := by
    by_cases he : ∃ j : d.supp, i+Fin.ofNat N j.val=z
    · obtain ⟨j,hj⟩ := he
      have h₁ : 1 ≤ ∑ j : d.supp, p i j := by
        have hh := Finset.single_le_sum (f:=p i) (fun j _ => hp₀ i j) (Finset.mem_univ j)
        have hh' : p i j = 1 := by simp only [p,hj,if_true]
        rwa [hh'] at hh
      calc
        _ ≤ |d.value (sampleOrbit d (flip z u) i)| + |d.value (sampleOrbit d u i)| := abs_sub _ _
        _ ≤ 2*d.cap := by linarith [d.le_cap (sampleOrbit d (flip z u) i),d.le_cap (sampleOrbit d u i)]
        _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left h₁ (mul_nonneg (by norm_num) d.cap_nonneg)
    · have hEq : sampleOrbit d (flip z u) i = sampleOrbit d u i := by
        funext j
        exact flip_off (fun hh => he ⟨j,hh⟩) u
      rw [hEq,sub_self,abs_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) d.cap_nonneg)
        (Finset.sum_nonneg (fun j _ => hp₀ i j))
  have hcol (j : d.supp) : ∑ i : Fin N, p i j = 1 := by
    let a := Fin.ofNat N j.val
    have he (i : Fin N) : i+a=z ↔ i = z-a := eq_sub_iff_add_eq.symm
    dsimp [p,a] at he ⊢
    simp [he]
  unfold orbitCircleEnergy
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |d.value (sampleOrbit d (flip z u) i)-d.value (sampleOrbit d u i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (2*d.cap) * ∑ j : d.supp, p i j := Finset.sum_le_sum (fun i _ => hrow i)
    _ = 2*d.normB := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp [hcol,OrbitTerm.normB,Fintype.card_coe]
      ring
end GibbsFit.Binary
