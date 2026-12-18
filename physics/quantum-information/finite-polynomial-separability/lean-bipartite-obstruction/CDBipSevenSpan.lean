import CDBipFoldingMatrix
import CDBipActualCross
import Mathlib.LinearAlgebra.Vandermonde

open Complex
open scoped BigOperators
noncomputable section
namespace CDBipartite

def five (i : Fin 5) : ℝ×ℝ×ℝ := Seven ⟨i.val,by have hi := i.isLt; omega⟩

theorem five_omega (i : Fin 5) : five i∈omega := by
  fin_cases i <;> norm_num [five,Seven,omega,SphereQuartic]

theorem five_z_bound (i : Fin 5) : |(five i).2.2| ≤ 1 := by
  fin_cases i <;> norm_num [five,Seven]

theorem five_inj : Function.Injective five := by
  intro i j h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg (fun p : ℝ×ℝ×ℝ=>p.2.1) h
  have h₃ := congrArg (fun p : ℝ×ℝ×ℝ=>p.2.2) h
  fin_cases i <;> fin_cases j
  all_goals first | rfl | (exfalso; norm_num [five,Seven] at *)

theorem rad_gt_one : 1<rad := by nlinarith [rad_sq,rad_pos]

theorem spinA_pos_corner (z : ℝ) (hz : |z|≤1) : 0<Real.sqrt (blochA z) := by
  apply Real.sqrt_pos.mpr
  unfold blochA
  have H : -rad<z := by have Hz := (abs_le.mp hz).1; linarith [rad_gt_one]
  have H' : (-1:ℝ)<z/rad := by
    apply (lt_div_iff₀ rad_pos).mpr
    linarith
  linarith

theorem spinA_ne_zero_corner (z : ℝ) (hz : |z|≤1) : spinA z≠0 := by
  unfold spinA
  exact_mod_cast (spinA_pos_corner z hz).ne'

def ratio (p : ℝ×ℝ×ℝ) : ℂ := spinB p.1 p.2.1 p.2.2 / spinA p.2.2

theorem ratio_explicit (x y z : ℝ) (h : SphereQuartic x y z) (hz : |z|≤1) :
    ratio (x,y,z) = ((x:ℂ)+(y:ℂ)*I)/((rad+z:ℝ):ℂ) := by
  have ha := spinA_ne_zero_corner z hz
  have hr : (rad:ℂ)≠0 := by exact_mod_cast rad_pos.ne'
  have hz' : ((rad+z:ℝ):ℂ)≠0 := by
    have : 0<rad+z := by linarith [(abs_le.mp hz).1,rad_gt_one]
    exact_mod_cast this.ne'
  have hA : spinA z^2 = (blochA z:ℂ) := by
    unfold spinA
    exact_mod_cast (Real.sq_sqrt (bloch_diag_nonneg x y z h).1)
  have hAnz : blochA z≠0 := (Real.sqrt_pos.mp (spinA_pos_corner z hz)).ne'
  change spinB x y z / spinA z=_
  rw [spinB,if_neg hAnz,div_div,←pow_two,hA]
  unfold blochC blochA
  push_cast
  field_simp

theorem ratio_spinor_inj {p q : ℝ×ℝ×ℝ} (hp : p∈omega) (hq : q∈omega)
    (hpz : |p.2.2|≤1) (hqz : |q.2.2|≤1) (he : ratio p=ratio q) : p=q := by
  have hu := spinA_ne_zero_corner _ hpz
  have hv := spinA_ne_zero_corner _ hqz
  let r := ratio p
  have hP : spinB p.1 p.2.1 p.2.2=r*spinA p.2.2 := by
    dsimp [r,ratio]
    exact (div_mul_cancel₀ _ hu).symm
  have hQ : spinB q.1 q.2.1 q.2.2=r*spinA q.2.2 := by
    unfold r
    rw [he]
    exact (div_mul_cancel₀ _ hv).symm
  obtain ⟨hAp,hBp,hCp⟩ := bloch_spinor p.1 p.2.1 p.2.2 hp
  obtain ⟨hAq,hBq,hCq⟩ := bloch_spinor q.1 q.2.1 q.2.2 hq
  rw [hP,map_mul,hAp] at hBp
  rw [hQ,map_mul,hAq] at hBq
  have hEQ : (1+normSq r)*blochA p.2.2 = (1+normSq r)*blochA q.2.2 := by
    rw [add_mul,add_mul,one_mul,one_mul,hBp,hBq,bloch_diag_add,bloch_diag_add]
  have hh : 0 < 1+normSq r := by linarith [normSq_nonneg r]
  have hEQ' := mul_left_cancel₀ hh.ne' hEQ
  have hz : p.2.2=q.2.2 := by
    unfold blochA at hEQ'
    field_simp [rad_pos.ne'] at hEQ'
    linarith
  have hS : spinB p.1 p.2.1 p.2.2=spinB q.1 q.2.1 q.2.2 := by rw [hP,hQ,hz]
  have hC : blochC p.1 p.2.1=blochC q.1 q.2.1 := by rw [←hCp,←hCq,hS,hz]
  have hre := congrArg Complex.re hC
  have him := congrArg Complex.im hC
  rw [(bloch_offdiag_parts ..).1,(bloch_offdiag_parts ..).1] at hre
  rw [(bloch_offdiag_parts ..).2,(bloch_offdiag_parts ..).2] at him
  field_simp [rad_pos.ne'] at hre him
  exact Prod.ext hre (Prod.ext him hz)

theorem five_ratio_inj : Function.Injective (fun i=>ratio (five i)) := by
  intro i j h
  apply five_inj
  exact ratio_spinor_inj (five_omega i) (five_omega j) (five_z_bound i) (five_z_bound j) h

/-- An actual five-point Vandermonde on the original support corners. -/
theorem five_spinor_fourth_independent (c : Fin 5→ℂ)
    (hc : ∀ i : Fin 5, ∑ k : Fin 5, c k *
      binomialPower (spinA (five i).2.2) (spinB (five i).1 (five i).2.1 (five i).2.2) k.val = 0) :
    c=0 := by
  have hf (i : Fin 5) (k : Fin 5) :
      binomialPower (spinA (five i).2.2) (spinB (five i).1 (five i).2.1 (five i).2.2) k.val =
       (spinA (five i).2.2)^4 * (ratio (five i))^k.val := by
    have hu := spinA_ne_zero_corner (five i).2.2 (five_z_bound i)
    dsimp [ratio,binomialPower]
    rw [div_pow]
    have hq : (spinA (five i).2.2)^4 =
        (spinA (five i).2.2)^(4-k.val)*(spinA (five i).2.2)^k.val := by
      rw [←pow_add,Nat.sub_add_cancel (by have := k.isLt; omega)]
    rw [hq]
    field_simp
  have hs (i : Fin 5) : ∑ k : Fin 5, (ratio (five i))^k.val * c k=0 := by
    have hi := hc i
    simp_rw [hf i] at hi
    have eq1 : (∑ k : Fin 5, c k * (spinA (five i).2.2^4 * ratio (five i)^k.val)) =
        (spinA (five i).2.2)^4 * (∑ k : Fin 5, ratio (five i)^k.val*c k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [eq1] at hi
    exact (mul_eq_zero.mp hi).resolve_left (pow_ne_zero _ (spinA_ne_zero_corner _ (five_z_bound i)))
  exact Matrix.eq_zero_of_mulVec_eq_zero (Matrix.det_vandermonde_ne_zero_iff.mpr five_ratio_inj)
    (funext hs)

#print axioms five_spinor_fourth_independent
end CDBipartite
