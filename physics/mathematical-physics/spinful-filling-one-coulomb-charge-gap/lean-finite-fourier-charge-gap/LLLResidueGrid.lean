import LLLDetectorWeylEntries
import LLLActualPolar
import Mathlib.Data.ZMod.Basic

namespace LLLCharge
noncomputable section

def centeredResidue {M : ℕ} [NeZero M] (z : ZMod M) : ℤ :=
  if z.val < M-M/2 then z.val else (z.val:ℤ)-M

theorem centeredResidue_mem {M : ℕ} [NeZero M] (z : ZMod M) :
    centeredResidue z ∈ centeredWindow M := by
  have hz := ZMod.val_lt z
  simp only [centeredWindow,Finset.mem_Ico,centeredResidue]
  split <;> omega

@[simp] theorem centeredResidue_cast {M : ℕ} [NeZero M] (z : ZMod M) :
    (centeredResidue z : ZMod M) = z := by
  unfold centeredResidue
  split <;> push_cast <;> simp [ZMod.natCast_val]

theorem centeredResidue_unique {M : ℕ} [NeZero M] {u v : ℤ}
    (hu : u ∈ centeredWindow M) (hv : v ∈ centeredWindow M)
    (h : (u:ZMod M) = (v:ZMod M)) : u = v := by
  have H := (ZMod.intCast_eq_intCast_iff_dvd_sub u v M).mp h
  obtain ⟨d,hd⟩ := H
  obtain ⟨ul,uu⟩ := Finset.mem_Ico.mp hu
  obtain ⟨vl,vu⟩ := Finset.mem_Ico.mp hv
  change -((M/2 : ℕ):ℤ) ≤ u at ul
  change u < (M:ℤ)-((M/2 : ℕ):ℤ) at uu
  change -((M/2 : ℕ):ℤ) ≤ v at vl
  change v < (M:ℤ)-((M/2 : ℕ):ℤ) at vu
  have hm : 0 < (M:ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hzero : d = 0 := by
    by_contra hn
    by_cases hp : 0 < d
    · have H := mul_le_mul_of_nonneg_left (show 1 ≤ d by omega) hm.le
      rw [mul_one, ← hd] at H
      omega
    · have H := mul_le_mul_of_nonneg_left (show d ≤ -1 by omega) hm.le
      rw [mul_neg_one, ← hd] at H
      omega
  simpa [hzero,sub_eq_zero,eq_comm] using hd

def centeredResidueEquiv (M : ℕ) [NeZero M] :
    ZMod M ≃ {z // z ∈ centeredWindow M} where
  toFun z := ⟨centeredResidue z,centeredResidue_mem z⟩
  invFun z := z.val
  left_inv := centeredResidue_cast
  right_inv z := Subtype.ext (centeredResidue_unique (centeredResidue_mem _) z.property (centeredResidue_cast _))

theorem physical_integer_shift_support {M : ℕ} [NeZero M] (u v : ZMod M) (q : ℤ) :
    (M:ℤ) ∣ q-(centeredResidue v-centeredResidue u) ↔ v=u+(q:ZMod M) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  simp only [centeredResidue_cast,sub_eq_zero]
  constructor <;> intro h
  · rw [h]; abel
  · rw [h]; abel

/-- Exact relabeling of the earlier verified sample matrix; no choice
of its prior cardinality-based row labels enters the Weyl phases. -/
theorem relabel_sampledColumns {M : ℕ} [NeZero M] (C L a : ℝ)
    (u : ZMod M) (j : Fin (logWindow C M)) :
    sampledColumns C M L a ((centeredRow M).symm (centeredResidueEquiv M u)) j =
      (periodize L a j.val (a*(centeredResidue u:ℝ)) : ℂ) := by
  simp [sampledColumns,centeredResidueEquiv]

#print axioms centeredResidueEquiv
#print axioms physical_integer_shift_support
#print axioms relabel_sampledColumns
end
end LLLCharge
