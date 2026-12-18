import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic
open Finset
noncomputable section
namespace OnlineTreeControl

def smallMass (K : ℕ) (z : Fin K → ℝ) : ℝ :=
  ∑ i, ((i.val+1:ℕ):ℝ) * z i

def giantMass (K : ℕ) (z : Fin K → ℝ) : ℝ := 1-smallMass K z

def atom {K : ℕ} (i : Fin K) (j : Fin K) : ℝ := if j=i then 1 else 0

def mergedAtom {K : ℕ} (i j k : Fin K) : ℝ :=
  if k.val+1 = (i.val+1)+(j.val+1) then 1 else 0

def smallJump {K : ℕ} (i j k : Fin K) : ℝ :=
  mergedAtom i j k - atom i k - atom j k

def giantJump {K : ℕ} (i k : Fin K) : ℝ := -atom i k

def pairRate {K : ℕ} (z : Fin K → ℝ) (i j : Fin K) : ℝ :=
  if i=j then (((i.val+1:ℕ):ℝ)*z i)^2/2
  else if i<j then ((i.val+1:ℕ):ℝ)*z i*((j.val+1:ℕ):ℝ)*z j else 0

def giantRate {K : ℕ} (z : Fin K → ℝ) (i : Fin K) : ℝ :=
  giantMass K z * ((i.val+1:ℕ):ℝ) * z i

theorem atom_mass {K : ℕ} (i : Fin K) :
    smallMass K (atom i) = ((i.val+1:ℕ):ℝ) := by
  unfold smallMass atom
  simp

theorem mergedAtom_mass {K : ℕ} (i j : Fin K) :
    smallMass K (mergedAtom i j) =
      if (i.val+1)+(j.val+1) ≤ K then (((i.val+1)+(j.val+1):ℕ):ℝ) else 0 := by
  split
  · rename_i h
    let s : Fin K := ⟨i.val+j.val+1, by omega⟩
    have he : mergedAtom i j = atom s := by
      funext k
      unfold mergedAtom atom
      congr 1
      apply propext
      constructor
      · intro hk
        apply Fin.ext
        dsimp [s]
        omega
      · intro hk
        subst k
        dsimp [s]
        omega
    rw [he, atom_mass]
    congr 1
    dsimp [s]
    omega
  · rename_i h
    have he (k : Fin K) : k.val+1 ≠ (i.val+1)+(j.val+1) := by
      have h' := k.isLt
      omega
    simp [smallMass, mergedAtom, he]

theorem smallJump_mass_nonpos {K : ℕ} (i j : Fin K) :
    smallMass K (smallJump i j) ≤ 0 := by
  have he : smallMass K (smallJump i j) =
      smallMass K (mergedAtom i j) - smallMass K (atom i) - smallMass K (atom j) := by
    simp only [smallMass, smallJump, mul_sub, Finset.sum_sub_distrib]
  rw [he, mergedAtom_mass, atom_mass, atom_mass]
  split
  · push_cast
    linarith
  · push_cast; linarith [(Nat.cast_nonneg i.val : (0:ℝ) ≤ i.val), (Nat.cast_nonneg j.val : (0:ℝ) ≤ j.val)]

#print axioms smallJump_mass_nonpos
end OnlineTreeControl
