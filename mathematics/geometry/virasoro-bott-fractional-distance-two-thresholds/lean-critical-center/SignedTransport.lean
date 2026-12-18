import CriticalFourier
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

open scoped ComplexConjugate
noncomputable section
namespace VirasoroCritical

theorem signed_split (R : ℤ × ℤ → ℝ) (hs : Summable R)
    (hpp : ∀ (k j : ℕ), R (k,j) = 0)
    (hnn : ∀ (k j : ℕ), R (-((k:ℤ)+1),-((j:ℤ)+1)) = 0) :
    (∑' p, R p) = (∑' p : ℕ × ℕ, R (p.1,-((p.2:ℤ)+1))) +
                   ∑' p : ℕ × ℕ, R (-((p.1:ℤ)+1),p.2) := by
  let pos : ℕ → ℤ := fun n => n
  let neg : ℕ → ℤ := fun n => -((n:ℤ)+1)
  have hip : Function.Injective pos := by intro a b he; dsimp [pos] at he; omega
  have hin : Function.Injective neg := by intro a b he; dsimp [neg] at he; omega
  let row := fun k : ℤ => ∑' j : ℤ, R (k,j)
  have hrow (k : ℤ) : row k = (∑' j, R (k,pos j)) + ∑' j, R (k,neg j) :=
    tsum_of_nat_of_neg_add_one ((hs.prod_factor k).comp_injective hip)
      ((hs.prod_factor k).comp_injective hin)
  have hpos (k : ℕ) : row (pos k) = ∑' j, R (pos k,neg j) := by
    rw [hrow]; simp [pos,hpp]
  have hneg (k : ℕ) : row (neg k) = ∑' j, R (neg k,pos j) := by
    rw [hrow]; simp only [neg,hnn,tsum_zero,add_zero]
  calc
    _ = ∑' k, row k := hs.tsum_prod
    _ = (∑' k, row (pos k)) + ∑' k, row (neg k) :=
      tsum_of_nat_of_neg_add_one (hs.prod.comp_injective hip) (hs.prod.comp_injective hin)
    _ = (∑' k, ∑' j, R (pos k,neg j)) + ∑' k, ∑' j, R (neg k,pos j) := by
      simp_rw [hpos,hneg]
    _ = _ := by
      have hp : Summable (fun p : ℕ × ℕ => R (pos p.1,neg p.2)) :=
        hs.comp_injective (show Function.Injective (fun p : ℕ × ℕ => (pos p.1,neg p.2)) from hip.prodMap hin)
      have hn : Summable (fun p : ℕ × ℕ => R (neg p.1,pos p.2)) :=
        hs.comp_injective (show Function.Injective (fun p : ℕ × ℕ => (neg p.1,pos p.2)) from hin.prodMap hip)
      rw [hp.tsum_prod,hn.tsum_prod]
#print axioms signed_split
end VirasoroCritical
end

noncomputable section
namespace VirasoroCritical
open scoped ComplexConjugate

def symRe (u b : ℤ → ℂ) (k l : ℤ) := (transportSymEntry u b k l).re

theorem symRe_same_sign (u b : ℤ → ℂ) (k l : ℤ)
    (h : (0 ≤ k ∧ 0 ≤ l) ∨ (k ≤ 0 ∧ l ≤ 0)) :
    symRe u b k l = 0 := by simp [symRe, transportSymEntry, same_sign_cancel k l h]

theorem symRe_pos_neg_bound (u b : ℤ → ℂ) (k j : ℕ) :
    |symRe u b (k:ℤ) (-(j:ℤ))| ≤
      (Real.sqrt ((k:ℝ)*j)*‖u (↑(k+j))‖) *
      ((Real.sqrt (k:ℝ)*‖b k‖) * (Real.sqrt (j:ℝ)*‖b (-(j:ℤ))‖)) := by
  unfold symRe
  refine (Complex.abs_re_le_norm _).trans ?_
  unfold transportSymEntry
  rw [opposite_sign_coeff]
  have harg : ((k:ℤ) - -↑j) = ↑(k+j) := by omega
  rw [harg]
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_conj]
  have habs : |(-2:ℝ)*k*j/2| = (k:ℝ)*j := by
    rw [show (-2:ℝ)*k*j/2 = -((k:ℝ)*j) by ring, abs_neg, abs_of_nonneg (by positivity)]
  rw [habs, Real.sqrt_mul (by positivity : 0 ≤ (k:ℝ))]
  have hk : Real.sqrt (k:ℝ)*Real.sqrt (k:ℝ) = k := Real.mul_self_sqrt (by positivity)
  have hj : Real.sqrt (j:ℝ)*Real.sqrt (j:ℝ) = j := Real.mul_self_sqrt (by positivity)
  apply le_of_eq
  calc
    _ = (Real.sqrt (k:ℝ)*Real.sqrt (k:ℝ))*(Real.sqrt (j:ℝ)*Real.sqrt (j:ℝ)) *
           ‖b k‖ * ‖u (↑(k+j))‖ * ‖b (-(j:ℤ))‖ := by rw [hk,hj]
    _ = _ := by ring

theorem transport_real_signed_quadrants (u b : ℤ → ℂ)
    (h : Summable fun p : ℤ×ℤ => (transportSymEntry u b p.1 p.2).re) :
    (∑' p : ℤ×ℤ, symRe u b p.1 p.2) =
      (∑' p : ℕ×ℕ, symRe u b p.1 (-((p.2:ℤ)+1))) +
      ∑' p : ℕ×ℕ, symRe u b (-((p.1:ℤ)+1)) p.2 := by
  apply signed_split _ h
  · intro k j
    exact symRe_same_sign _ _ _ _ (.inl (by omega))
  · intro k j
    exact symRe_same_sign _ _ _ _ (.inr (by omega))
#print axioms transport_real_signed_quadrants
#print axioms symRe_pos_neg_bound
end VirasoroCritical
end

noncomputable section
namespace VirasoroCritical

theorem symRe_swap (u b : ℤ → ℂ) (hr : ∀ n, u (-n) = conj (u n)) (k l : ℤ) :
    symRe u b k l = symRe u b l k := by
  have h1 := entry_symmetry u b hr k l
  have h2 := entry_symmetry u b hr l k
  unfold symRe
  linarith only [h1,h2]

set_option maxHeartbeats 1000000 in
theorem full_signed_critical_commutator (u b : ℤ → ℂ)
    (hr : ∀ n, u (-n) = conj (u n))
    (hs : Summable fun p : ℤ×ℤ => symRe u b p.1 p.2)
    (hu : Summable fun n : ℤ => |(n:ℝ)|^3*‖u n‖^2)
    (hb : Summable fun n : ℤ => |(n:ℝ)| *‖b n‖^2) :
    |∑' p : ℤ×ℤ, symRe u b p.1 p.2| ≤
      Real.sqrt (∑' n : ℤ, |(n:ℝ)|^3*‖u n‖^2) *
       (∑' n : ℤ, |(n:ℝ)| *‖b n‖^2) := by
  let j : ℕ → ℤ := fun n => n
  have hj : Function.Injective j := by intro x y hh; dsimp [j] at hh; omega
  have hjn : Function.Injective (fun n => -j n) := neg_injective.comp hj
  let x := fun n : ℕ => Real.sqrt (n:ℝ)*‖b (j n)‖
  let y := fun n : ℕ => Real.sqrt (n:ℝ)*‖b (-(j n))‖
  let c := fun n : ℕ => ‖u (j n)‖
  have hxp (n : ℕ) : x n ^ 2 = (n:ℝ)*‖b (j n)‖^2 := by
    dsimp [x]; rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hyp (n : ℕ) : y n ^ 2 = (n:ℝ)*‖b (-(j n))‖^2 := by
    dsimp [y]; rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hbaseU : Summable fun n : ℕ => (n:ℝ)^3 * (c n)^2 := by
    simpa [c,j,Function.comp_def,Nat.abs_cast] using hu.comp_injective hj
  have hbaseX : Summable fun n => x n ^ 2 := by
    simp_rw [hxp]
    simpa [j,Function.comp_def,Nat.abs_cast] using hb.comp_injective hj
  have hbaseY : Summable fun n => y n ^ 2 := by
    simp_rw [hyp]
    simpa [j,Function.comp_def,Nat.abs_cast] using hb.comp_injective hjn
  let q := fun p : ℕ×ℕ => (Real.sqrt ((p.1:ℝ)*p.2)*c (p.1+p.2))*(x p.1*y p.2)
  let C := Real.sqrt (∑' n : ℕ, (n:ℝ)^3*(c n)^2)
  let X := ∑' n, x n ^ 2
  let Y := ∑' n, y n ^ 2
  obtain ⟨hq,hqL⟩ := infinite_quadrant_bound c x y (fun _ => norm_nonneg _)
    (fun _ => by dsimp [x]; positivity) (fun _ => by dsimp [y]; positivity) hbaseU hbaseX hbaseY
  let e : ℕ×ℕ → ℕ×ℕ := fun p => (p.1,p.2+1)
  let z : ℕ×ℕ → ℤ×ℤ := fun p => (j p.1,-(j p.2+1))
  have he : Function.Injective e := by
    intro p r h; exact Prod.ext (by have H := congrArg Prod.fst h; exact H) (by have := congrArg Prod.snd h; dsimp [e] at this; omega)
  have hz : Function.Injective z := by
    intro p r h
    exact Prod.ext (hj (congrArg Prod.fst h)) (hj (by have := congrArg Prod.snd h; dsimp [z] at this; omega))
  let Q := fun p : ℕ×ℕ => symRe u b (z p).1 (z p).2
  have hQ : Summable Q := hs.comp_injective hz
  have hQs : |∑' p, Q p| ≤ C * Real.sqrt (X*Y) := by
    have hn : |∑' p, Q p| ≤ ∑' p, |Q p| := by
      simpa only [Real.norm_eq_abs] using
        (norm_tsum_le_tsum_norm (f := Q) (by simpa only [Real.norm_eq_abs] using hQ.abs))
    refine hn.trans ((Summable.tsum_le_tsum_of_inj e he (fun p _ => ?_) (fun p => ?_) hQ.abs hq).trans hqL)
    · dsimp [q,c,x,y]; positivity
    · simpa [Q,z,e,q,c,x,y,j, Nat.cast_add] using symRe_pos_neg_bound u b p.1 (p.2+1)
  have htw : (∑' p : ℤ×ℤ, symRe u b p.1 p.2) = 2*(∑' p, Q p) := by
    rw [transport_real_signed_quadrants u b hs]
    have H : (∑' p : ℕ×ℕ, symRe u b (-((p.1:ℤ)+1)) p.2) = ∑' p, Q p := by
      rw [← (Equiv.prodComm ℕ ℕ).tsum_eq (fun p => symRe u b (-((p.1:ℤ)+1)) p.2)]
      apply tsum_congr
      intro p
      exact symRe_swap u b hr _ _
    rw [H]
    change (∑' p, Q p) + (∑' p, Q p) = _
    ring
  have hCN : C ≤ Real.sqrt (∑' n : ℤ, |(n:ℝ)|^3*‖u n‖^2) := by
    apply Real.sqrt_le_sqrt
    refine Summable.tsum_le_tsum_of_inj j hj (fun _ _ => by positivity) (fun n => ?_) hbaseU hu
    simp [c,j,Nat.abs_cast]
  have hXY : X+Y = ∑' n : ℤ, |(n:ℝ)| *‖b n‖^2 := by
    let a := fun n : ℤ => |(n:ℝ)| *‖b n‖^2
    have hja : Summable (fun n : ℕ => a (j n)) := hb.comp_injective hj
    have hjna : Summable (fun n : ℕ => a (-j n)) := hb.comp_injective hjn
    have heq := hja.tsum_of_nat_of_neg hjna
    change _ = ∑' n : ℤ, a n
    rw [heq]
    simp only [a,j,Int.cast_neg,Int.cast_natCast,abs_neg,Nat.abs_cast,Int.cast_zero,abs_zero,zero_mul,sub_zero]
    simp_rw [X,Y,hxp,hyp,j]
  have hX : 0 ≤ X := tsum_nonneg fun _ => sq_nonneg _
  have hY : 0 ≤ Y := tsum_nonneg fun _ => sq_nonneg _
  have hgm : 2 * Real.sqrt (X*Y) ≤ X+Y := by
    rw [Real.sqrt_mul hX]
    nlinarith [sq_nonneg (Real.sqrt X-Real.sqrt Y), Real.sq_sqrt hX, Real.sq_sqrt hY]
  rw [htw,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  calc
    _ ≤ 2*(C * Real.sqrt (X*Y)) := mul_le_mul_of_nonneg_left hQs (by norm_num)
    _ = C*(2*Real.sqrt (X*Y)) := by ring
    _ ≤ C*(X+Y) := mul_le_mul_of_nonneg_left hgm (Real.sqrt_nonneg _)
    _ ≤ _ := hXY ▸ mul_le_mul_of_nonneg_right hCN (add_nonneg hX hY)
#print axioms full_signed_critical_commutator
end VirasoroCritical
end
