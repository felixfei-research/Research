import FHChords
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
open Set Filter
open scoped Topology BigOperators
namespace FHActual
noncomputable section

def pairSet (n : ℕ) := (Finset.univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2)
def pairPower {n : ℕ} (γ : Fin n→ℝ) (ij : Fin n×Fin n) := γ ij.1*γ ij.2/2
def pairTotal {n : ℕ} (γ : Fin n→ℝ) := ∑ ij ∈ pairSet n, pairPower γ ij

lemma total_polarization {n : ℕ} (γ : Fin n→ℝ) :
    (∑ i,γ i)^2/8 = (∑ i,(γ i)^2/8)+pairTotal γ/2 := by
  classical
  let C := fun ij : Fin n×Fin n => γ ij.1*γ ij.2
  let P := pairSet n
  let Q := (Finset.univ : Finset (Fin n×Fin n)).filter (fun ij=>ij.2 < ij.1)
  let D := (Finset.univ : Finset (Fin n×Fin n)).filter (fun ij=>ij.1=ij.2)
  have hPQ : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro w hp hq
    exact lt_asymm (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
  have hD : Disjoint (P∪Q) D := by
    apply Finset.disjoint_left.mpr
    intro w h h'
    have he := (Finset.mem_filter.mp h').2
    rcases Finset.mem_union.mp h with hp|hq
    · exact (Finset.mem_filter.mp hp).2.ne he
    · exact (Finset.mem_filter.mp hq).2.ne he.symm
  have hFull : P∪Q∪D = Finset.univ := by
    ext w
    simp [P,Q,D,pairSet]
    rcases lt_trichotomy w.1 w.2 with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  have hFlip : (∑ w ∈ P,C w) = ∑ w ∈ Q,C w := by
    apply Finset.sum_bij (fun w _=>w.swap)
    · intro w hw; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hw).2⟩
    · intro a ha b hb hab; exact Prod.swap_injective hab
    · intro w hw; exact ⟨w.swap,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hw).2⟩,by simp⟩
    · intro w _; exact mul_comm _ _
  have hDiag : (∑ w ∈ D,C w) = ∑ i, (γ i)^2 := by
    apply Finset.sum_bij (fun p _=>p.1)
    · intro p _; exact Finset.mem_univ _
    · intro a ha b hb h
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      exact Prod.ext h (ha'.symm.trans (h.trans hb'))
    · intro i _; exact ⟨(i,i),Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,rfl⟩
    · intro w hw
      unfold C
      rw [← (Finset.mem_filter.mp hw).2,pow_two]
  have hc : (∑ w,C w) = (∑ w∈P,C w)+(∑ w∈Q,C w)+(∑ w∈D,C w) := by
    rw [←Finset.sum_union hPQ,← Finset.sum_union hD,hFull]
  have hAll : (∑ i,γ i)^2 = ∑ w, C w := by
    rw [pow_two,Finset.sum_mul_sum,←Finset.univ_product_univ,Finset.sum_product]
  rw [hAll,hc,←hFlip,hDiag]
  have hP : pairTotal γ = (∑ w∈P,C w)/2 := by simp [pairTotal,pairPower,Finset.sum_div,C,P]
  rw [hP,← Finset.sum_div]
  ring
end
end FHActual
