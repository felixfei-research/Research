import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.Defs
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
namespace AxisTagged
abbrev Site := ℤ × ℤ
abbrev Puncture := {z : Site // z ≠ (0,0)}
def squeeze (z : Site) : Site :=
  if z.2=0 ∧ 0<z.1 then (z.1-1,z.2) else z
def unsqueeze (z : Site) : Site :=
  if z.2=0 ∧ 0≤z.1 then (z.1+1,z.2) else z
theorem unsqueeze_ne (z : Site) : unsqueeze z ≠ (0,0) := by
  rcases z with ⟨x,y⟩
  unfold unsqueeze
  split <;> simp_all [Prod.mk.injEq] <;> omega
theorem squeeze_unsqueeze (z : Site) : squeeze (unsqueeze z) = z := by
  rcases z with ⟨x,y⟩
  by_cases h : y = 0 ∧ 0 ≤ x
  · have h' : y=0 ∧ 0 < x+1 := ⟨h.1, by omega⟩
    simp [unsqueeze,squeeze,h,h'] <;> omega
  · have h' : ¬ (y=0 ∧ 0<x) := by omega
    simp [unsqueeze,squeeze,h,h'] <;> omega
theorem unsqueeze_squeeze (z : Puncture) : unsqueeze (squeeze z.val) = z.val := by
  obtain ⟨⟨x,y⟩,hz⟩ := z
  simp only [ne_eq,Prod.mk.injEq] at hz
  by_cases h : y=0 ∧ 0<x
  · have h' : y=0 ∧ 0≤x-1 := ⟨h.1, by omega⟩
    simp [unsqueeze,squeeze,h,h'] <;> omega
  · have h' : ¬(y=0 ∧ 0≤x) := by omega
    simp [unsqueeze,squeeze,h,h'] <;> omega

def S : Puncture ≃ Site where
  toFun z := squeeze z.val
  invFun z := ⟨unsqueeze z,unsqueeze_ne z⟩
  left_inv z := Subtype.ext (unsqueeze_squeeze z)
  right_inv := squeeze_unsqueeze

def north (z : Site) : Site :=
  if z=(0,-1) then (0,1) else (z.1,z.2+1)
def south (z : Site) : Site :=
  if z=(0,1) then (0,-1) else (z.1,z.2-1)

theorem north_ne (z : Puncture) : north z.val ≠ (0,0) := by
  obtain ⟨⟨x,y⟩,hz⟩ := z
  unfold north
  split <;> simp_all [Prod.mk.injEq] <;> omega
theorem south_ne (z : Puncture) : south z.val ≠ (0,0) := by
  obtain ⟨⟨x,y⟩,hz⟩ := z
  unfold south
  split <;> simp_all [Prod.mk.injEq] <;> omega
theorem south_north (z : Puncture) : south (north z.val) = z.val := by
  obtain ⟨⟨x,y⟩,hz⟩ := z
  simp only [ne_eq,Prod.mk.injEq] at hz
  by_cases h : x=0 ∧ y = -1
  · simp [north,south,Prod.mk.injEq,h,h.1,h.2]
  · have h' : ¬(x=0 ∧ y+1=1) := by omega
    simp [north,south,Prod.mk.injEq,h,h']
theorem north_south (z : Puncture) : north (south z.val) = z.val := by
  obtain ⟨⟨x,y⟩,hz⟩ := z
  simp only [ne_eq,Prod.mk.injEq] at hz
  by_cases h : x=0 ∧ y=1
  · simp [north,south,Prod.mk.injEq,h,h.1,h.2]
  · have h' : ¬(x=0 ∧ y-1 = -1) := by omega
    simp [north,south,Prod.mk.injEq,h,h']

def J : Puncture ≃ Puncture where
  toFun z := ⟨north z.val,north_ne z⟩
  invFun z := ⟨south z.val,south_ne z⟩
  left_inv z := Subtype.ext (south_north z)
  right_inv z := Subtype.ext (north_south z)

def Ty (t : ℤ) (z : Site) : Site := (z.1,z.2+t)
def U : Site ≃ Site := (S.symm.trans J).trans S
def conveyor (z : Site) : Site :=
  if z.2 = -1 ∧ 0 ≤ z.1 then
    if z.1 = 0 then (0,0) else (z.1-1,-1)
  else if z.2=0 ∧ 0≤z.1 then (z.1+1,0) else z

theorem decompose (z : Site) : U z = Ty 1 (conveyor z) := by
  obtain ⟨x,y⟩ := z
  change squeeze (north (unsqueeze (x,y))) = _
  unfold squeeze north unsqueeze Ty conveyor
  simp only [Prod.fst,Prod.snd,Prod.mk.injEq]
  split <;> split <;> split <;> split <;> simp_all [Prod.mk.injEq] <;> omega

theorem lower_ray (j : ℕ) : conveyor ((j:ℤ)+1,-1) = ((j:ℤ),-1) := by
  have h : (0:ℤ) ≤ j := Int.natCast_nonneg j
  have h' : (j:ℤ)+1 ≠ 0 := by omega
  simp [conveyor,h',show (0:ℤ) ≤ (j:ℤ)+1 by omega]
theorem upper_ray (j : ℕ) : conveyor ((j:ℤ),0) = ((j:ℤ)+1,0) := by
  simp [conveyor]
theorem connector : conveyor (0,-1) = (0,0) ∧ U (0,-1) = (0,1) := by
  rw [decompose]
  decide
theorem fixed_outside (z : Site) (h : ¬ ((z.2 = -1 ∨ z.2 = 0) ∧ 0≤z.1)) :
    conveyor z = z := by
  unfold conveyor
  split <;> simp_all

/-- Every vertical translate hitting an affected half-row occurs in one of these two images. -/
def offsets (cloud : Finset Site) : Finset ℤ :=
  (cloud.image fun z => -1-z.2) ∪ (cloud.image fun z => -z.2)
theorem hit_mem (cloud : Finset Site) (t : ℤ)
    (h : ∃ z ∈ cloud, conveyor (Ty t z) ≠ Ty t z) : t ∈ offsets cloud := by
  obtain ⟨z,hz,hh⟩ := h
  have hc : ((Ty t z).2 = -1 ∨ (Ty t z).2=0) ∧ 0≤(Ty t z).1 := by
    by_contra hn
    exact hh (fixed_outside _ hn)
  rcases hc.1 with h|h
  · change z.2+t = -1 at h
    have ht : t = -1-z.2 := by omega
    rw [ht]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz)
  · change z.2+t=0 at h
    have ht : t= -z.2 := by omega
    rw [ht]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)

theorem offsets_bound (cloud : Finset Site) : (offsets cloud).card ≤ 2*cloud.card := by
  unfold offsets
  exact le_trans (Finset.card_union_le _ _) (by
    have h1 := Finset.card_image_le (s := cloud) (f := fun z => -1-z.2)
    have h2 := Finset.card_image_le (s := cloud) (f := fun z => -z.2)
    omega)
#print axioms decompose
#print axioms offsets_bound
end AxisTagged
