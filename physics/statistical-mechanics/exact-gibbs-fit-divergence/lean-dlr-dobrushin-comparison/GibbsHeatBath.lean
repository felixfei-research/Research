import GibbsThermalLaw
open scoped BigOperators
open Function
namespace GibbsFit.Binary
variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev Word (I : Type*) := I → Bool
def agreesAway (i : I) (x y : Word I) : Prop := ∀ j, j ≠ i → x j=y j
instance (i : I) (x y : Word I) : Decidable (agreesAway i x y) := by
  unfold agreesAway
  infer_instance
theorem agreesAway_symm {i : I} {x y : Word I} (h : agreesAway i x y) :
    agreesAway i y x := fun j hj => (h j hj).symm
theorem agreesAway_trans {i : I} {x y z : Word I}
    (h : agreesAway i x y) (h' : agreesAway i y z) : agreesAway i x z :=
  fun j hj => (h j hj).trans (h' j hj)
theorem agreesAway_update (i : I) (x : Word I) (b : Bool) :
    agreesAway i x (Function.update x i b) := by
  intro j hj
  rw [Function.update_of_ne hj]
theorem agreesAway_update_eq {i : I} {x y : Word I} (h : agreesAway i x y) :
    Function.update x i (y i) = y := by
  funext j
  by_cases hj : j=i
  · subst j
    simp
  · rw [Function.update_of_ne hj, h j hj]

noncomputable def fiberMass (w : Word I → ℝ) (i : I) (x : Word I) : ℝ :=
  ∑ y, if agreesAway i x y then w y else 0
theorem fiberMass_invariant (w : Word I → ℝ) {i : I} {x y : Word I}
    (h : agreesAway i x y) : fiberMass w i x = fiberMass w i y := by
  unfold fiberMass
  apply Finset.sum_congr rfl
  intro z _
  have hh : agreesAway i x z ↔ agreesAway i y z :=
    ⟨agreesAway_trans (agreesAway_symm h),agreesAway_trans h⟩
  by_cases hz : agreesAway i x z
  · rw [if_pos hz, if_pos (hh.mp hz)]
  · rw [if_neg hz, if_neg (fun h' => hz (hh.mpr h'))]
theorem fiberMass_pos (w : Word I → ℝ) (hw : ∀ x, 0 < w x) (i : I) (x : Word I) :
    0 < fiberMass w i x := by
  have hh : agreesAway i x x := fun _ _ => rfl
  have hb := Finset.single_le_sum (f:=fun y => if agreesAway i x y then w y else 0)
    (fun y _ => by dsimp only; split; exact (hw y).le; exact le_rfl) (Finset.mem_univ x)
  exact (hw x).trans_le (by simpa only [hh,if_true,fiberMass] using hb)
noncomputable def gibbsHeatBath (w : Word I → ℝ) (i : I) (x y : Word I) : ℝ :=
  (if agreesAway i x y then w y else 0) / fiberMass w i x

theorem gibbsHeatBath_nonneg (w : Word I → ℝ) (hw : ∀ x, 0 < w x) (i : I) (x y : Word I) :
    0 ≤ gibbsHeatBath w i x y := by
  unfold gibbsHeatBath
  exact div_nonneg (by split; exact (hw y).le; exact le_rfl) (fiberMass_pos w hw i x).le

theorem gibbsHeatBath_sum (w : Word I → ℝ) (hw : ∀ x, 0 < w x) (i : I) (x : Word I) :
    (∑ y, gibbsHeatBath w i x y) = 1 := by
  unfold gibbsHeatBath
  rw [← Finset.sum_div, ← fiberMass, div_self (fiberMass_pos w hw i x).ne']

theorem gibbsHeatBath_weighted_balance (w : Word I → ℝ) (i : I) (x y : Word I) :
    w x * gibbsHeatBath w i x y = w y * gibbsHeatBath w i y x := by
  unfold gibbsHeatBath
  by_cases h : agreesAway i x y
  · rw [if_pos h,if_pos (agreesAway_symm h),fiberMass_invariant w h]
    simp only [← mul_div_assoc,mul_comm (w x) (w y)]
  · have h' : ¬ agreesAway i y x := fun hn => h (agreesAway_symm hn)
    simp [h,h']
theorem actual_gibbsHeatBath_weight_invariant (w : Word I → ℝ) (hw : ∀ x, 0 < w x)
    (i : I) (y : Word I) :
    (∑ x, w x * gibbsHeatBath w i x y) = w y := by
  calc
    _ = ∑ x, w y * gibbsHeatBath w i y x :=
      Finset.sum_congr rfl (fun x _ => gibbsHeatBath_weighted_balance w i x y)
    _ = _ := by rw [← Finset.mul_sum,gibbsHeatBath_sum w hw i y,mul_one]
theorem actual_periodic_gibbs_one_site_update_invariant {k : ℕ} (f : Block k → ℝ)
    (n : ℕ) (i : Fin (n+k+1)) (y : Word (Fin (n+k+1))) :
    (∑ x, thermalWeight f n x * gibbsHeatBath (thermalWeight f n) i x y) =
      thermalWeight f n y := by
  apply actual_gibbsHeatBath_weight_invariant
  intro x
  exact div_pos (Real.exp_pos _) (cycZ_pos (cyclicEnergy f (n:=n)))
#print axioms actual_periodic_gibbs_one_site_update_invariant
end GibbsFit.Binary

