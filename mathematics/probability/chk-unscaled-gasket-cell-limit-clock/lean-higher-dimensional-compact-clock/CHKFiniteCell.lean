import CHKPortTrace
import Mathlib.Data.ENNReal.BigOperators
open Finset
open scoped ENNReal
namespace CHKClock

abbrev CellVertex (d l : ℕ) := {v : ConeNode d // cellNode l v }

noncomputable instance finiteCell (d l : ℕ) : Fintype (CellVertex d l) :=
  let f : CellVertex d l → (Fin d→Fin (l+1)) := fun v i =>
    ⟨v.val i, Nat.lt_succ_of_le ((Finset.single_le_sum (f:=v.val) (fun _ _=>Nat.zero_le _) (mem_univ i)).trans v.property)⟩
  Fintype.ofInjective f (fun a b h=>Subtype.ext (funext (fun i=>congrArg Fin.val (congrFun h i))))

noncomputable def unitCellWeight {d l : ℕ} (v w : CellVertex d l) : ℝ :=
  if displacementSq v.val w.val=1 then 1 else 0

theorem unitCellWeight_symm {d l : ℕ} (v w : CellVertex d l) :
    unitCellWeight v w=unitCellWeight w v := by simp [unitCellWeight,displacement_symm v.val w.val]

theorem cellEnergy_eq_finite {d l : ℕ} (u : ConeNode d→ℝ) :
    cellEnergy l u=ENNReal.ofReal (greenEnergy (@unitCellWeight d l)
      (u ∘ Subtype.val) (u ∘ Subtype.val)) := by
  classical
  have sub (f : ConeNode d → ℝ≥0∞) :
      (∑' v : ConeNode d,if cellNode l v then f v else 0)=∑ v : CellVertex d l,f v.val := by
    calc
      _ = ∑' v : ConeNode d,({v | cellNode l v} : Set (ConeNode d)).indicator f v := by
        apply tsum_congr
        intro v
        by_cases h : cellNode l v <;> simp [h]
      _ = ∑' v : CellVertex d l,f v.val := (_root_.tsum_subtype {v | cellNode l v} f).symm
      _ = _ := tsum_fintype (fun v : CellVertex d l=>f v.val)
  unfold cellEnergy
  simp_rw [ite_and]
  have e : (∑' v,∑' w,if cellNode l v then if cellNode l w then edgeContribution u v w else 0 else 0) =
      ∑ v : CellVertex d l,∑ w : CellVertex d l,edgeContribution u v.val w.val := by
    trans ∑' v : ConeNode d, if cellNode l v then (∑' w,if cellNode l w then edgeContribution u v w else 0) else 0
    · apply tsum_congr
      intro v
      by_cases h : cellNode l v <;> simp [h]
    · simp_rw [sub]
  rw [e]
  let g (v w : CellVertex d l) :=
    unitCellWeight v w*(u v.val-u w.val)*(u v.val-u w.val)/2
  have hg (v w) : 0≤g v w := by
    unfold g unitCellWeight
    split <;> simp only [one_mul,zero_mul,zero_div,le_rfl]
    rw [←pow_two]
    positivity
  have hGe : greenEnergy (@unitCellWeight d l) (u ∘ Subtype.val) (u ∘ Subtype.val) =
      ∑ v,∑ w,g v w := by
    unfold greenEnergy
    simp_rw [Finset.sum_div]
    rfl
  rw [hGe,ENNReal.ofReal_sum_of_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>hg i j))]
  apply Finset.sum_congr rfl
  intro v _
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _=>hg v j)]
  apply Finset.sum_congr rfl
  intro w _
  unfold edgeContribution g unitCellWeight
  split <;> simp [pow_two]

end CHKClock
