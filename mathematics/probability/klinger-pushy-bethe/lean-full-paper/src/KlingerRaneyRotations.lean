import KlingerRaneyPrefix

noncomputable section
open Set
namespace PushyBethe
namespace RaneyPrefix
variable (P : RaneyPrefix)

def Good (i : ℤ) : Prop := ∀ j : ℤ, i < j → j ≤ i+P.L → P.S i < P.S j

theorem good_all_future {i : ℤ} (hi : P.Good i) {j : ℤ} (hj : i < j) :
    P.S i < P.S j := by
  let t : ℤ := j-i-1
  let q : ℤ := t/P.L
  let r : ℤ := t%P.L+1
  have ht : 0≤t := by dsimp [t]; omega
  have hq : 0≤q := Int.ediv_nonneg ht P.Lpos.le
  have hr : 0<r := by dsimp [r]; have := Int.emod_nonneg t (ne_of_gt P.Lpos); omega
  have hr' : r≤P.L := by dsimp [r]; have := Int.emod_lt_of_pos t P.Lpos; omega
  have he : j=i+r+q*P.L := by
    have h := Int.emod_add_mul_ediv t P.L
    dsimp [t] at h
    dsimp [q,r]
    rw [mul_comm (t/P.L) P.L]
    dsimp [t]
    omega
  have hgood := hi (i+r) (by omega) (by omega)
  rw [he,P.shift]
  have hmul := mul_nonneg hq P.Cpos.le
  omega

theorem good_iff_last {i : ℤ} : P.Good i ↔ i=P.lastAt (P.S i) := by
  constructor
  · intro hi
    exact P.lastAt_unique rfl (fun j hj => P.good_all_future hi hj)
  · intro he j hj hj'
    have hh : P.lastAt (P.S i) < j := by omega
    exact P.lastAt_after hh

theorem good_lastAt (h : ℤ) : P.Good (P.lastAt h) := by
  rw [P.good_iff_last,P.lastAt_exact]

theorem good_shift {i : ℤ} (hi : P.Good i) (q : ℤ) :
    P.Good (i+q*P.L) := by
  rw [P.good_iff_last,P.shift,P.lastAt_shift]
  rw [←(P.good_iff_last.mp hi)]

def finRem (n : ℤ) (hn : 0<n) (i : ℤ) : Fin n.toNat :=
  ⟨(i%n).toNat, by
    have hh := Int.emod_lt_of_pos i hn
    have hh' := Int.emod_nonneg i hn.ne'
    omega⟩

theorem cast_finRem (n : ℤ) (hn : 0<n) (i : ℤ) :
    ((finRem n hn i).val:ℤ)=i%n := Int.toNat_of_nonneg (Int.emod_nonneg i hn.ne')

theorem finRem_cast_fin (n : ℤ) (hn : 0<n) (i : Fin n.toNat) :
    finRem n hn (i.val:ℤ)=i := by
  apply Fin.ext
  have hi : (i.val:ℤ)<n := by have := i.isLt; omega
  have h := Int.emod_eq_of_lt (Int.natCast_nonneg i.val) hi
  simp [finRem,h]

abbrev GoodIndex := {i : Fin P.L.toNat // P.Good (i.val:ℤ)}

def goodToHeight (i : P.GoodIndex) : Fin P.C.toNat :=
  finRem P.C P.Cpos (P.S (i.val.val:ℤ))

def heightToGood (h : Fin P.C.toNat) : P.GoodIndex := by
  let i := P.lastAt (h.val:ℤ)
  refine ⟨finRem P.L P.Lpos i,?_⟩
  rw [cast_finRem]
  have hi : P.Good i := P.good_lastAt _
  have hs := P.good_shift hi (-(i/P.L))
  have he : i+(-(i/P.L))*P.L=i%P.L := by
    have hh := Int.emod_add_mul_ediv i P.L
    rw [neg_mul,mul_comm (i/P.L) P.L]
    omega
  rwa [he] at hs

theorem goodToHeight_leftInverse (i : P.GoodIndex) :
    P.heightToGood (P.goodToHeight i)=i := by
  apply Subtype.ext
  apply Fin.ext
  let t : ℤ := i.val.val
  let h : ℤ := P.S t
  have hi : P.Good t := i.property
  have hi' : P.lastAt h=t := (P.good_iff_last.mp hi).symm
  have hh : h%P.C=h+(-(h/P.C))*P.C := by
    have hh := Int.emod_add_mul_ediv h P.C
    rw [neg_mul,mul_comm (h/P.C) P.C]
    omega
  have hlast : P.lastAt (h%P.C)=t+(-(h/P.C))*P.L := by
    rw [hh,P.lastAt_shift,hi']
  have hm : (t+(-(h/P.C))*P.L)%P.L=t := by
    rw [Int.add_emod,Int.mul_emod,Int.emod_self]
    simp only [mul_zero,Int.zero_emod,add_zero]
    have ht : 0≤t ∧ t<P.L := ⟨by dsimp [t]; positivity,by dsimp [t]; have := i.val.isLt; have := P.Lpos; omega⟩
    rw [Int.emod_emod,Int.emod_eq_of_lt ht.1 ht.2]
  change (finRem P.L P.Lpos (P.lastAt (((finRem P.C P.Cpos h).val):ℤ))).val=i.val.val
  rw [cast_finRem,hlast]
  simp [finRem,t]
  exact congrArg Fin.val (finRem_cast_fin P.L P.Lpos i.val)

theorem goodToHeight_rightInverse (h : Fin P.C.toNat) :
    P.goodToHeight (P.heightToGood h)=h := by
  let i := P.lastAt (h.val:ℤ)
  have hS : P.S i=h.val := P.lastAt_exact _
  have he : i%P.L=i+(-(i/P.L))*P.L := by
    have hh := Int.emod_add_mul_ediv i P.L
    rw [neg_mul,mul_comm (i/P.L) P.L]
    omega
  change finRem P.C P.Cpos (P.S ((finRem P.L P.Lpos i).val:ℤ))=h
  rw [cast_finRem,he,P.shift,hS]
  apply Fin.ext
  have hm : ((h.val:ℤ)+(-(i/P.L))*P.C)%P.C=(h.val:ℤ) := by
    rw [Int.add_emod,Int.mul_emod,Int.emod_self]
    simp only [mul_zero,Int.zero_emod,add_zero]
    rw [Int.emod_emod,Int.emod_eq_of_lt (Int.natCast_nonneg h.val) (by have := h.isLt; have := P.Cpos; omega)]
  simp [finRem]
  exact congrArg Fin.val (finRem_cast_fin P.C P.Cpos h)

def goodEquivHeight : P.GoodIndex ≃ Fin P.C.toNat where
  toFun := P.goodToHeight
  invFun := P.heightToGood
  left_inv := P.goodToHeight_leftInverse
  right_inv := P.goodToHeight_rightInverse

theorem good_rotation_card : Nat.card P.GoodIndex=P.C.toNat := by
  rw [Nat.card_congr P.goodEquivHeight,Nat.card_fin]

end RaneyPrefix

#print axioms RaneyPrefix.good_all_future
#print axioms RaneyPrefix.good_iff_last
#print axioms RaneyPrefix.goodEquivHeight
#print axioms RaneyPrefix.good_rotation_card
end PushyBethe
