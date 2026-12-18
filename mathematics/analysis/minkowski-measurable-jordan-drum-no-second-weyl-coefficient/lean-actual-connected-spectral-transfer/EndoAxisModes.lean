import EndoSpectrum
import Mathlib.Data.Finset.Prod

open scoped BigOperators
open Set Finset
noncomputable section
namespace EndoConnected

open EndoSpray

def plusPlus : (ℕ×ℕ) ↪ ℕ×ℕ where
  toFun xy := (xy.1+1,xy.2+1)
  inj' := by rintro ⟨a,b⟩ ⟨c,d⟩ h; cases h; rfl

def axisX : ℕ ↪ ℕ×ℕ where
  toFun n := (n+1,0)
  inj' := by intro a b h; simpa using congrArg Prod.fst h

def axisY : ℕ ↪ ℕ×ℕ where
  toFun n := (0,n+1)
  inj' := by intro a b h; simpa using congrArg Prod.snd h

def xModes (a v : ℝ) : Finset (ℕ×ℕ) := (range ⌊Real.sqrt v/a⌋₊).map axisX
def yModes (b v : ℝ) : Finset (ℕ×ℕ) := (range ⌊Real.sqrt v/b⌋₊).map axisY
def interiorModes (a b v : ℝ) : Finset (ℕ×ℕ) := (rectModes a b v).map plusPlus

def neumannModes (a b v : ℝ) : Finset (ℕ×ℕ) :=
  if 0≤v then insert (0,0) (interiorModes a b v ∪ xModes a v ∪ yModes b v) else ∅

def windowSquareModes (a v : ℝ) : Finset (ℕ×ℕ) := interiorModes a a v ∪ xModes a v

theorem xModes_mem {a v : ℝ} (ha : 0<a) {n : ℕ} :
    (n+1,0) ∈ xModes a v ↔ (a*((n:ℝ)+1))^2≤v := by
  have ha0 : 0≤Real.sqrt v/a := by positivity
  have hPos : 0≤a*((n:ℝ)+1) := by positivity
  have he : (n+1,0)∈xModes a v ↔ n∈range ⌊Real.sqrt v/a⌋₊ := by
    change axisX n∈(range ⌊Real.sqrt v/a⌋₊).map axisX ↔ _
    exact Finset.mem_map' axisX
  rw [he,Finset.mem_range,←Nat.succ_le_iff,Nat.le_floor_iff ha0,Nat.cast_succ,le_div_iff₀ ha,mul_comm]
  by_cases hv : 0≤v
  · exact Real.le_sqrt hPos hv
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hv)]
    exact iff_of_false (not_le.mpr (by positivity)) (by nlinarith)

theorem yModes_mem {b v : ℝ} (hb : 0<b) {n : ℕ} :
    (0,n+1) ∈ yModes b v ↔ (b*((n:ℝ)+1))^2≤v := by
  have he : (0,n+1)∈yModes b v ↔ (n+1,0)∈xModes b v := by
    simp [yModes,xModes,mem_map,axisX,axisY]
  rw [he,xModes_mem hb]

theorem mem_neumannModes {a b v : ℝ} (ha : 0<a) (hb : 0<b) (i j : ℕ) :
    (i,j)∈neumannModes a b v ↔ (a*(i:ℝ))^2+(b*(j:ℝ))^2≤v := by
  by_cases hv : 0≤v
  · simp only [neumannModes,hv,if_true,mem_insert,mem_union]
    cases i with
    | zero =>
      cases j with
      | zero => simp [hv]
      | succ n =>
        have hY := yModes_mem hb (n:=n) (v:=v)
        simp only [Nat.cast_succ, Nat.cast_zero,mul_zero,zero_pow (show (2:ℕ)≠0 by decide),zero_add]
        rw [←hY]
        simp [interiorModes,xModes,plusPlus,axisX]
    | succ m =>
      cases j with
      | zero =>
        have hX := xModes_mem ha (n:=m) (v:=v)
        simp only [Nat.cast_succ,Nat.cast_zero,mul_zero,zero_pow (show (2:ℕ)≠0 by decide),add_zero]
        rw [←hX]
        simp [interiorModes,yModes,plusPlus,axisY]
      | succ n =>
        have hi : (m+1,n+1)∈interiorModes a b v ↔ (m,n)∈rectModes a b v := by
          change plusPlus (m,n)∈(rectModes a b v).map plusPlus ↔ _
          exact Finset.mem_map' plusPlus
        simp only [Nat.cast_succ]
        rw [←show rectEigen a b (m,n)=(a*((m:ℝ)+1))^2+(b*((n:ℝ)+1))^2 from rfl,
          ←mem_rectModes ha hb,←hi]
        simp [xModes,yModes,axisX,axisY]
  · simp [neumannModes,hv,show ¬((a*(i:ℝ))^2+(b*(j:ℝ))^2≤v) by nlinarith]

theorem neumann_card {a b v : ℝ} (hv : 0≤v) :
    (neumannModes a b v).card = rectCount a b v + ⌊Real.sqrt v/a⌋₊ + ⌊Real.sqrt v/b⌋₊ + 1 := by
  classical
  rw [neumannModes,if_pos hv,Finset.card_insert_of_notMem]
  · rw [Finset.card_union_of_disjoint,Finset.card_union_of_disjoint]
    · simp [interiorModes,xModes,yModes,card_modes]
    · exact Finset.disjoint_left.mpr (by intro x h₁ h₂; rcases (mem_map.mp h₁) with ⟨⟨i,j⟩,_,rfl⟩; simp [xModes,axisX,plusPlus] at h₂)
    · exact Finset.disjoint_left.mpr (by intro x h₁ h₂; rcases (mem_map.mp h₂) with ⟨n,_,rfl⟩; simp [interiorModes,xModes,axisY,axisX,plusPlus] at h₁)
  · simp [interiorModes,xModes,yModes,axisX,axisY,plusPlus]

theorem window_card (a v : ℝ) :
    (windowSquareModes a v).card = rectCount a a v + ⌊Real.sqrt v/a⌋₊ := by
  unfold windowSquareModes
  rw [Finset.card_union_of_disjoint]
  · simp [interiorModes,xModes,card_modes]
  · exact Finset.disjoint_left.mpr (by intro x h₁ h₂; rcases (mem_map.mp h₁) with ⟨⟨i,j⟩,_,rfl⟩; simp [xModes,axisX,plusPlus] at h₂)

#print axioms neumann_card
#print axioms window_card
end EndoConnected
