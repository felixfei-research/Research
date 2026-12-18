import MZContourTimeJetDraft
import Mathlib.Tactic.Module

open Set MeasureTheory
open scoped Topology BigOperators
namespace MZResidue.TimeJet
set_option maxHeartbeats 1200000

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

noncomputable def shiftCoefficients (b : ℝ) (T : Fin 3 → F) (k : ℕ) : Fin 3 → F :=
  match k with
  | 0 => T
  | k+1 =>
    let U := shiftCoefficients b T k
    ![(-(b:ℂ)) • U 0+U 1, (-(b:ℂ)) • U 1+U 2, (-(b:ℂ)) • U 2]

noncomputable def shiftJet (b : ℝ) (T : Fin 3 → F) (k : ℕ) (t : ℝ) : F :=
  smoothShiftTerms b (shiftCoefficients b T k) t

private theorem shift_terms_expanded (b : ℝ) (T : Fin 3 → F) (t : ℝ) :
    smoothShiftTerms b T t = Complex.exp (-(b:ℂ)*(t:ℂ)) •
      (T 0+(t:ℂ) • T 1+((t:ℂ)^2/2) • T 2) := by
  classical
  simp [smoothShiftTerms, Fin.sum_univ_three, Nat.factorial, smul_add, smul_smul] <;> try abel
  rw [mul_smul,show (t:ℂ) = algebraMap ℝ ℂ t by rfl,algebraMap_smul]

theorem shiftJet_derivative (b : ℝ) (T : Fin 3 → F) (k : ℕ) (t : ℝ) :
    HasDerivAt (shiftJet b T k) (shiftJet b T (k+1) t) t := by
  let U := shiftCoefficients b T k
  have hr : HasDerivAt (fun x : ℝ => (x:ℂ)) (1:ℂ) t := by
    simpa using ((hasDerivAt_id (t:ℂ)).comp_ofReal (z := t))
  have he := (((hasDerivAt_id (t:ℂ)).const_mul (-(b:ℂ))).cexp).comp_ofReal (z := t)
  have hp := ((hasDerivAt_const t (U 0)).add (hr.smul_const (U 1))).add
    (((hr.fun_pow 2).div_const 2).smul_const (U 2))
  have hd := he.fun_smul hp
  have hval : shiftJet b T (k+1) t =
      Complex.exp (-(b:ℂ)*(t:ℂ)) •
        ((0:F)+(1:ℂ) • U 1+((2:ℂ)*(t:ℂ)^(2-1)*1/2) • U 2) +
      (Complex.exp (-(b:ℂ)*(t:ℂ)) * (-(b:ℂ)*1)) •
        (U 0+(t:ℂ) • U 1+((t:ℂ)^2/2) • U 2) := by
    have h0 : shiftCoefficients b T (k+1) 0 = (-(b:ℂ)) • U 0+U 1 := rfl
    have h1 : shiftCoefficients b T (k+1) 1 = (-(b:ℂ)) • U 1+U 2 := rfl
    have h2 : shiftCoefficients b T (k+1) 2 = (-(b:ℂ)) • U 2 := rfl
    rw [shiftJet,shift_terms_expanded,h0,h1,h2]
    simp only [smul_add,smul_smul,one_smul,zero_add]
    module
  rw [hval]
  change HasDerivAt (fun w => shiftJet b T k w) _ t
  simpa only [shiftJet,shift_terms_expanded,U,Function.comp_def,Nat.cast_ofNat,id_eq,Pi.add_apply] using hd

theorem shiftJet_continuous (b : ℝ) (T : Fin 3 → F) (k : ℕ) :
    Continuous (shiftJet b T k) :=
  continuous_iff_continuousAt.mpr fun t => (shiftJet_derivative b T k t).continuousAt

private theorem normalized_poly_decay (d : ℝ) (hd : 0<d) (n : ℕ) (t : ℝ) (ht : 0≤t) :
    ‖(t:ℂ)^n / (n.factorial:ℂ)‖ ≤ d⁻¹^n * Real.exp (d*t) := by
  have h:= Real.pow_div_factorial_le_exp (d*t) (mul_nonneg hd.le ht) n
  have hn : (0:ℝ)<n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht,
    ←Complex.ofReal_natCast,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn]
  calc
    _ = d⁻¹^n * ((d*t)^n/(n.factorial:ℝ)) := by
      rw [mul_pow,←mul_div_assoc,←mul_assoc,←mul_pow,inv_mul_cancel₀ hd.ne',one_pow,one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

theorem shiftJet_weighted_bounded (a b : ℝ) (hab : 0<a+b) (T : Fin 3 → F) (k : ℕ) :
    BddAbove ((fun t => Real.exp (-a*t)*‖shiftJet b T k t‖) '' Ici 0) := by
  let U := shiftCoefficients b T k
  refine ⟨∑ j : Fin 3,(a+b)⁻¹^j.val * ‖U j‖,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  unfold shiftJet smoothShiftTerms
  calc
    _ ≤ Real.exp (-a*t) * ∑ j : Fin 3, ‖(Complex.exp (-(b:ℂ)*(t:ℂ)) *
          ((t:ℂ)^j.val/(j.val.factorial:ℂ))) • U j‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_nonneg _)
    _ = ∑ j : Fin 3, Real.exp (-a*t)*‖(Complex.exp (-(b:ℂ)*(t:ℂ)) *
          ((t:ℂ)^j.val/(j.val.factorial:ℂ))) • U j‖ := Finset.mul_sum ..
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      simp only [norm_smul,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.neg_re,
        Complex.ofReal_re,Complex.neg_im,Complex.ofReal_im,mul_zero,sub_zero]
      calc
        _ = (Real.exp (-(a+b)*t)*‖(t:ℂ)^j.val/(j.val.factorial:ℂ)‖)*‖U j‖ := by
          rw [show -(a+b)*t=(-a*t)+(-b*t) by ring,Real.exp_add]
          ring
        _ ≤ (Real.exp (-(a+b)*t)*((a+b)⁻¹^j.val*Real.exp ((a+b)*t)))*‖U j‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (normalized_poly_decay (a+b) hab j.val t ht) (Real.exp_nonneg _)) (norm_nonneg _)
        _ = _ := by
          rw [show Real.exp (-(a+b)*t)*((a+b)⁻¹^j.val*Real.exp ((a+b)*t)) =
              (a+b)⁻¹^j.val * (Real.exp (-(a+b)*t)*Real.exp ((a+b)*t)) by ring,
            ←Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero,mul_one]

noncomputable def shiftExactConstant (a b : ℝ) (T : Fin 3 → F) (k : ℕ) : ℝ :=
  sSup ((fun t => Real.exp (-a*t)*‖shiftJet b T k t‖) '' Ici 0)

theorem shiftJet_bound (a b : ℝ) (hab : 0<a+b) (T : Fin 3 → F) (k : ℕ)
    (t : ℝ) (ht : 0≤t) :
    ‖shiftJet b T k t‖ ≤ shiftExactConstant a b T k * Real.exp (a*t) := by
  have hh := le_csSup (shiftJet_weighted_bounded a b hab T k) (mem_image_of_mem _ ht)
  have hl := mul_le_mul_of_nonneg_right hh (Real.exp_nonneg (a*t))
  calc
    _ = (Real.exp (-a*t)*‖shiftJet b T k t‖)*Real.exp (a*t) := by
      rw [mul_comm (Real.exp (-a*t)), mul_assoc,←Real.exp_add,neg_mul,neg_add_cancel,
        Real.exp_zero,mul_one]
    _ ≤ _ := hl

end MZResidue.TimeJet
