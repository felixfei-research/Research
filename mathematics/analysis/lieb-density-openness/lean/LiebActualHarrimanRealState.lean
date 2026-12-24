import LiebActualHarrimanDeterminantDensity
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.BigOperators.Intervals

/-! The literal centered orbital determinant is real after the manuscript
phase factor i^{-N(N-1)/2}. Conjugation reverses the rows, and the sign
of that reversal is obtained from the exact inversion count. Equal
first coordinates force proportional columns; the determinant vanishes
on the chamber walls. The Sobolev trace and gluing are separate. -/
open Set Filter MeasureTheory Complex Equiv Equiv.Perm
open scoped Topology BigOperators ComplexConjugate
namespace LiebFiniteSpinSewing
noncomputable section

theorem actual_sign_eq_inversion_product {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    Equiv.Perm.sign σ=Equiv.Perm.signAux σ := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => simp
  | swap_mul σ i j hij ih =>
    rw [Equiv.Perm.sign_mul,Equiv.Perm.signAux_mul,Equiv.Perm.sign_swap hij,Equiv.Perm.signAux_swap hij,ih]

theorem actual_reversal_sign (N : ℕ) :
    Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin N))=(-1:ℤˣ)^(N*(N-1)/2) := by
  rw [actual_sign_eq_inversion_product]
  unfold Equiv.Perm.signAux
  have hcard : (Equiv.Perm.finPairsLT N).card=N*(N-1)/2 := by
    unfold Equiv.Perm.finPairsLT
    rw [Finset.card_sigma]
    simp_rw [Finset.card_attachFin,Finset.card_range]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ=>i),Finset.sum_range_id]
  have he : (∏ x ∈ Equiv.Perm.finPairsLT N,if (Fin.revPerm : Equiv.Perm (Fin N)) x.1≤Fin.revPerm x.2 then (-1:ℤˣ) else 1) =
      ∏ _x ∈ Equiv.Perm.finPairsLT N,(-1:ℤˣ) := by
    apply Finset.prod_congr rfl
    intro x hx
    rw [if_pos]
    exact (Fin.rev_le_rev.mpr (Equiv.Perm.mem_finPairsLT.mp hx).le)
  rw [he,Finset.prod_const,hcard]

theorem actual_harriman_conj_reverses_orbital
    {Y : Type*} (a : ℝ→ℝ) (m : ℝ) (n : ℕ)
    (f : ℝ×Y→ℝ) (k : Fin (n+1)) (x : ℝ×Y) :
    conj (harrimanOrbital a m (n+1) f k x)=harrimanOrbital a m (n+1) f k.rev x := by
  unfold harrimanOrbital harrimanPhase
  simp only [map_mul,Complex.conj_ofReal,←Complex.exp_conj,Complex.conj_I]
  have hk : ((k.rev:ℕ):ℝ)=n-((k:ℕ):ℝ) := by
    have hk' : (k.rev:ℕ)=n-(k:ℕ) := by
      simp [Fin.val_rev]
    rw [hk',Nat.cast_sub (Nat.le_of_lt_succ k.isLt)]
  rw [hk]
  congr 2
  push_cast
  ring

theorem actual_harriman_conj_raw_slater
    {Y : Type*} (a : ℝ→ℝ) (m : ℝ) (n : ℕ) (f : ℝ×Y→ℝ)
    (X : Fin (n+1)→ℝ×Y) :
    conj (rawSlater (harrimanOrbital a m (n+1) f) X)=
      (-1:ℂ)^((n+1)*n/2)*rawSlater (harrimanOrbital a m (n+1) f) X := by
  let A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
    Matrix.of (fun k j=>harrimanOrbital a m (n+1) f k (X j))
  have hmap : (starRingEnd ℂ).mapMatrix A=A.submatrix (Fin.revPerm : Equiv.Perm (Fin (n+1))) id := by
    ext k j
    exact actual_harriman_conj_reverses_orbital a m n f k (X j)
  change (starRingEnd ℂ) A.det=(-1:ℂ)^((n+1)*n/2)*A.det
  rw [RingHom.map_det,hmap,Matrix.det_permute,actual_reversal_sign]
  simp [Nat.add_sub_cancel]

theorem actual_harriman_phase_real
    {Y : Type*} (a : ℝ→ℝ) (m : ℝ) (n : ℕ) (f : ℝ×Y→ℝ)
    (X : Fin (n+1)→ℝ×Y) :
    (normalizedHarrimanSlater a m n f X).im=0 := by
  let M : ℕ := (n+1)*n/2
  let c : ℝ := Real.sqrt (m/(((n+1 : ℕ):ℝ)*((n+1).factorial:ℝ)))
  let D := rawSlater (harrimanOrbital a m (n+1) f) X
  have hh : conj (Complex.I^(-(M:ℤ)))=(-1:ℂ)^M*Complex.I^(-(M:ℤ)) := by
    simp only [zpow_neg,zpow_natCast,map_inv₀,map_pow,Complex.conj_I]
    rw [show -Complex.I=(-1:ℂ)*Complex.I by ring,mul_pow,mul_inv_rev]
    simp only [←inv_pow,inv_neg_one]
    ring
  have hD : conj D=(-1:ℂ)^M*D := actual_harriman_conj_raw_slater a m n f X
  apply Complex.conj_eq_iff_im.mp
  change conj ((c:ℂ)*Complex.I^(-(M:ℤ))*D)=_
  rw [map_mul,map_mul,Complex.conj_ofReal,hh,hD]
  have hSign : ((-1:ℂ)^M)*((-1:ℂ)^M)=1 := by rw [←mul_pow]; norm_num
  change (c:ℂ)*((-1:ℂ)^M*Complex.I^(-(M:ℤ)))*((-1:ℂ)^M*D)=
      (c:ℂ)*Complex.I^(-(M:ℤ))*D
  calc
    _ = ((-1:ℂ)^M)*((-1:ℂ)^M)*((c:ℂ)*Complex.I^(-(M:ℤ))*D) := by ring
    _ = _ := by rw [hSign,one_mul]

theorem actual_harriman_raw_slater_wall_vanishes
    {Y : Type*} (a : ℝ→ℝ) (m : ℝ) (n : ℕ) (f : ℝ×Y→ℝ)
    (X : Fin (n+1)→ℝ×Y) (i j : Fin (n+1)) (hij : i≠j) (hX : (X i).1=(X j).1) :
    rawSlater (harrimanOrbital a m (n+1) f) X=0 := by
  let v (k l : Fin (n+1)) := harrimanPhase a m ((k:ℕ)-((n+1:ℕ)-1:ℝ)/2) (X l).1
  let A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ := Matrix.of v
  have hEq : (Matrix.of (fun k l=>harrimanOrbital a m (n+1) f k (X l)) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)=
      A*Matrix.diagonal (fun l=>((f (X l)/Real.sqrt m : ℝ):ℂ)) := by
    ext k l
    rw [Matrix.mul_diagonal]
    dsimp [A,v,Matrix.of_apply,harrimanOrbital]
    ring
  have hSame : ∀ k,A k i=A k j := by
    intro k
    dsimp [A,v]
    rw [hX]
  have hz : A.det=0 := Matrix.det_zero_of_column_eq hij hSame
  unfold rawSlater
  rw [hEq,Matrix.det_mul,hz,zero_mul]

#print axioms actual_sign_eq_inversion_product
#print axioms actual_reversal_sign
#print axioms actual_harriman_conj_reverses_orbital
#print axioms actual_harriman_conj_raw_slater
#print axioms actual_harriman_phase_real
#print axioms actual_harriman_raw_slater_wall_vanishes
end
end LiebFiniteSpinSewing
