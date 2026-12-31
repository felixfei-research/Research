import Mathlib.Tactic
import Mathlib.Data.Int.ConditionallyCompleteOrder

noncomputable section
open Set
namespace PushyBethe

structure RaneyPrefix where
  L : ℤ
  C : ℤ
  Lpos : 0<L
  Cpos : 0<C
  S : ℤ → ℤ
  period : ∀ i, S (i+L)=S i+C
  step : ∀ i, S (i+1)≤S i+1

namespace RaneyPrefix
variable (P : RaneyPrefix)

theorem shift (i q : ℤ) :
    P.S (i+q*P.L)=P.S i+q*P.C := by
  induction q using Int.induction_on with
  | zero => simp
  | succ q ih =>
    rw [show i+(q+1)*P.L=(i+q*P.L)+P.L by ring,P.period,ih]
    ring
  | pred q ih =>
    have he := P.period (i+(-(q:ℤ)-1)*P.L)
    rw [show i+(-(q:ℤ)-1)*P.L+P.L=i+(-(q:ℤ))*P.L by ring,ih] at he
    linarith

theorem step_nat (i : ℤ) (n : ℕ) :
    P.S (i+n)≤P.S i+n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,←add_assoc]
    linarith [P.step (i+n)]

theorem step_int {i j : ℤ} (h : i≤j) :
    P.S j≤P.S i+(j-i) := by
  have he : ((j-i).toNat:ℤ)=j-i := Int.toNat_of_nonneg (by omega)
  have hh := P.step_nat i (j-i).toNat
  rw [he] at hh
  rwa [show i+(j-i)=j by ring] at hh

theorem residue_bounds {r : ℤ} (hr : 0≤r ∧ r<P.L) :
    P.S 0+P.C-P.L ≤ P.S r ∧ P.S r≤P.S 0+P.L := by
  have h1 := P.step_int hr.1
  have h2 := P.step_int hr.2.le
  have h3 := P.period 0
  simp only [zero_add] at h3
  constructor <;> linarith

theorem div_decompose (i : ℤ) :
    P.S i = P.S (i%P.L)+(i/P.L)*P.C := by
  have h := P.shift (i%P.L) (i/P.L)
  rw [show i%P.L+i/P.L*P.L=i by simpa [mul_comm] using Int.emod_add_mul_ediv i P.L] at h
  exact h

theorem last_set_nonempty (h : ℤ) : {i | P.S i≤h}.Nonempty := by
  let q : ℤ := min (h-P.S 0) 0
  have hq : q≤0 := min_le_right _ _
  have hqh : q≤h-P.S 0 := min_le_left _ _
  have hc : 1≤P.C := by have := P.Cpos; omega
  have hmul : q*P.C≤q := by nlinarith only [mul_nonpos_of_nonpos_of_nonneg hq (show 0≤P.C-1 by omega)]
  refine ⟨q*P.L,?_⟩
  change P.S (q*P.L)≤h
  have hh := P.shift 0 q
  rw [zero_add] at hh
  omega

theorem last_set_bounded (h : ℤ) : BddAbove {i | P.S i≤h} := by
  let B : ℤ := max 0 (h-(P.S 0+P.C-P.L))
  have hB : 0≤B := le_max_left _ _
  refine ⟨(B+1)*P.L,?_⟩
  intro i hi
  change P.S i≤h at hi
  have hL := P.Lpos
  have hrem := Int.emod_nonneg i (ne_of_gt hL)
  have hrem' := Int.emod_lt_of_pos i hL
  have hb := (P.residue_bounds ⟨hrem,hrem'⟩).1
  have he := P.div_decompose i
  have hq : i/P.L≤B := by
    by_contra hn
    have hq0 : 0 ≤ i/P.L := by omega
    have hc : 0≤P.C-1 := by have := P.Cpos; omega
    have hmul : (i / P.L) ≤ (i / P.L) * P.C := by
      nlinarith only [mul_nonneg hq0 hc]
    have hB' : h-(P.S 0+P.C-P.L)≤B := le_max_right _ _
    omega
  have hqmul := mul_le_mul_of_nonneg_right hq hL.le
  have hdecomp := Int.emod_add_mul_ediv i P.L
  rw [mul_comm P.L (i/P.L)] at hdecomp
  nlinarith only [hqmul,hrem',hdecomp]

def lastAt (h : ℤ) : ℤ := sSup {i | P.S i≤h}

theorem lastAt_le_height (h : ℤ) : P.S (P.lastAt h)≤h :=
  Int.csSup_mem (P.last_set_nonempty h) (P.last_set_bounded h)

theorem lastAt_ge {h i : ℤ} (hi : P.S i≤h) : i≤P.lastAt h :=
  le_csSup (P.last_set_bounded h) hi

theorem lastAt_after {h i : ℤ} (hi : P.lastAt h < i) : h<P.S i := by
  by_contra hn
  have := P.lastAt_ge (le_of_not_gt hn)
  omega

theorem lastAt_exact (h : ℤ) : P.S (P.lastAt h)=h := by
  have h1 := P.lastAt_le_height h
  have h2 := P.lastAt_after (h:=h) (i:=P.lastAt h+1) (by omega)
  have h3 := P.step (P.lastAt h)
  omega

theorem lastAt_unique {h i : ℤ} (hi : P.S i=h)
    (ha : ∀ j, i<j → h<P.S j) : i=P.lastAt h := by
  have h1 := P.lastAt_ge hi.le
  by_contra hn
  have h2 := ha _ (lt_of_le_of_ne h1 hn)
  have h3 := P.lastAt_le_height h
  omega

theorem lastAt_period (h : ℤ) : P.lastAt (h+P.C)=P.lastAt h+P.L := by
  symm
  apply P.lastAt_unique
  · rw [P.period,P.lastAt_exact]
  · intro j hj
    have hh := P.lastAt_after (h:=h) (i:=j-P.L) (by omega : P.lastAt h<j-P.L)
    have he := P.period (j-P.L)
    rw [show j-P.L+P.L=j by ring] at he
    omega

theorem lastAt_shift (h q : ℤ) :
    P.lastAt (h+q*P.C)=P.lastAt h+q*P.L := by
  induction q using Int.induction_on with
  | zero => simp
  | succ q ih =>
    rw [show h+(q+1)*P.C=h+q*P.C+P.C by ring,P.lastAt_period,ih]
    ring
  | pred q ih =>
    have he := P.lastAt_period (h+(-(q:ℤ)-1)*P.C)
    rw [show h+(-(q:ℤ)-1)*P.C+P.C=h+(-(q:ℤ))*P.C by ring,ih] at he
    linarith

end RaneyPrefix

#print axioms RaneyPrefix.div_decompose
#print axioms RaneyPrefix.last_set_bounded
#print axioms RaneyPrefix.lastAt_exact
#print axioms RaneyPrefix.lastAt_shift
end PushyBethe
