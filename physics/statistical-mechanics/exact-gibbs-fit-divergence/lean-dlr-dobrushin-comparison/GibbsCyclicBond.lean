import GibbsFiniteComparison
open scoped BigOperators
open Function Set
namespace GibbsFit.Binary
variable {k n : ℕ}
local notation "N" => n+k+1
def bondOffset (r : Fin (k+1)) : Fin N := Fin.castLE (by omega) r
theorem cyclicWindow_eval_add (x : Word (Fin N)) (i : Fin N) (r : Fin (k+1)) :
    cyclicWindow x i r = x (i + bondOffset r) := rfl
theorem cyclic_bond_energy (x : Word (Fin N)) (r : Fin (k+1)) :
    cyclicEnergy (bond r) x = ∑ j : Fin N,
      -(GibbsFlip.spin (x j) * GibbsFlip.spin (x (j+bondOffset r))) := by
  unfold cyclicEnergy
  apply Finset.sum_congr rfl
  intro j _
  unfold bond
  rw [cyclicWindow_eval_add,cyclicWindow_eval_add]
  have hz : bondOffset (0 : Fin (k+1)) = (0 : Fin N) := by
    apply Fin.ext
    simp [bondOffset]
  rw [hz,add_zero]
theorem cyclic_bond_energy_difference (x : Word (Fin N)) (i : Fin N)
    (r : Fin (k+1)) (hr : 0<r.val) :
    cyclicEnergy (bond r) (update x i true) - cyclicEnergy (bond r) (update x i false) =
      -2*(GibbsFlip.spin (x (i+bondOffset r)) + GibbsFlip.spin (x (i-bondOffset r))) := by
  rw [cyclic_bond_energy,cyclic_bond_energy,← Finset.sum_sub_distrib]
  let R : Fin N := bondOffset r
  have hR : R ≠ 0 := by
    intro h
    have h₀ := congrArg Fin.val h
    change r.val=(0 : Fin N).val at h₀
    rw [Fin.val_zero] at h₀
    omega
  have h₁ : i+R ≠ i := by simpa using hR
  have h₂ : i-R ≠ i := by simpa using hR
  let T : Finset (Fin N) := {i,i-R}
  let F (j : Fin N) : ℝ :=
    -(GibbsFlip.spin ((update x i true) j) * GibbsFlip.spin ((update x i true) (j+R))) -
    -(GibbsFlip.spin ((update x i false) j) * GibbsFlip.spin ((update x i false) (j+R)))
  change (∑ j, F j) = _
  have ho (j : Fin N) (hj : j ∉ T) : F j = 0 := by
    have hji : j≠i := fun h => hj (by simp [T,h])
    have hjp : j+R≠i := by
      intro h
      have he : j=i-R := (eq_sub_iff_add_eq).mpr h
      exact hj (by simp [T,he])
    simp [F,Function.update_of_ne hji,Function.update_of_ne hjp]
  rw [← Finset.sum_subset (Finset.subset_univ T) (fun j _ hj => ho j hj)]
  have hsum : ∑ j ∈ T, F j = F i + F (i-R) := by simp [T,h₂.symm]
  rw [hsum]
  have he : i-R+R=i := by exact sub_add_cancel i R
  have hu (b : Bool) : update x i b (i-R+R) = b := by rw [he,update_self]
  simp only [F,hu,Function.update_self,Function.update_of_ne h₁,Function.update_of_ne h₂]
  change _ = -2*(GibbsFlip.spin (x (i+R))+GibbsFlip.spin (x (i-R)))
  have hT : GibbsFlip.spin true=1 := by norm_num [GibbsFlip.spin]
  have hF : GibbsFlip.spin false = -1 := by norm_num [GibbsFlip.spin]
  rw [hT,hF]
  ring
#print axioms cyclic_bond_energy_difference
end GibbsFit.Binary

