import DoubleZeroCoefficients
import Mathlib.Tactic.IntervalCases

namespace ChenDokovic
open scoped BigOperators

/-- The paper's reduced coordinate space, as functions on the actual sphere. -/
def IsReduced (F : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ (C : Fin 8 → ℝ) (L M : Fin 7 → ℝ) (a b c : ℝ),
    ∀ x y z, x^2+y^2+z^2=3 →
      F x y z = cubicEval C x y z + q x*lowEval L x y z +
        q y*lowEval M x y z + a*(q x)^2+b*q x*q y+c*(q y)^2

theorem reduced_add {F G : ℝ → ℝ → ℝ → ℝ}
    (hF : IsReduced F) (hG : IsReduced G) :
    IsReduced (fun x y z => F x y z+G x y z) := by
  obtain ⟨C,L,M,a,b,c,h⟩ := hF
  obtain ⟨C',L',M',a',b',c',h'⟩ := hG
  refine ⟨C+C',L+L',M+M',a+a',b+b',c+c',?_⟩
  intro x y z hs
  dsimp only
  rw [h x y z hs,h' x y z hs]
  simp only [cubicEval,lowEval,multi8,multi7,Pi.add_apply]
  ring

theorem reduced_smul (r : ℝ) {F : ℝ → ℝ → ℝ → ℝ} (hF : IsReduced F) :
    IsReduced (fun x y z => r*F x y z) := by
  obtain ⟨C,L,M,a,b,c,h⟩ := hF
  refine ⟨r • C,r • L,r • M,r*a,r*b,r*c,?_⟩
  intro x y z hs
  dsimp only
  rw [h x y z hs]
  simp only [cubicEval,lowEval,multi8,multi7,Pi.smul_apply,smul_eq_mul]
  ring

theorem reduced_zero : IsReduced (fun _ _ _ => 0) := by
  refine ⟨0,0,0,0,0,0,?_⟩
  intro x y z _
  simp [cubicEval,lowEval,multi8,multi7]

theorem reduced_subtract_H {F : ℝ → ℝ → ℝ → ℝ} (hf : IsReduced F) (d : ℝ) :
    IsReduced (fun x y z => F x y z-d*H x y z) := by
  have hh : IsReduced H := by
    refine ⟨![2,2,2,2,2,2,2,2],![0,-1,0,1,-1,0,1],![0,0,-1,1,-1,1,0],0,0,0,?_⟩
    intro x y z hs
    simpa [cubicEval,lowEval] using H_reduced x y z hs
  simpa only [sub_eq_add_neg,neg_mul] using reduced_add hf (reduced_smul (-d) hh)

private theorem mon_000 : IsReduced (fun x y z => x^0*y^0*z^0) := by
  refine ⟨![1,0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],0,0,0,?_⟩
  intro x y z hs
  simp [cubicEval,lowEval,multi8,multi7,q]
  all_goals ring

private theorem mon_001 : IsReduced (fun x y z => x^0*y^0*z^1) := by
  refine ⟨![0,0,0,1,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],0,0,0,?_⟩
  intro x y z hs
  simp [cubicEval,lowEval,multi8,multi7,q]
  all_goals ring

private theorem mon_002 : IsReduced (fun x y z => x^0*y^0*z^2) := by
  refine ⟨![1,0,0,0,0,0,0,0],![-1,0,0,0,0,0,0],![-1,0,0,0,0,0,0],0,0,0,?_⟩
  intro x y z hs
  simp [cubicEval,lowEval,multi8,multi7,q]
  all_goals linear_combination (1)*hs

private theorem mon_003 : IsReduced (fun x y z => x^0*y^0*z^3) := by
  refine ⟨![0,0,0,1,0,0,0,0],![0,0,0,-1,0,0,0],![0,0,0,-1,0,0,0],0,0,0,?_⟩
  intro x y z hs
  simp [cubicEval,lowEval,multi8,multi7,q]
  all_goals linear_combination (z)*hs

private theorem mon_004 : IsReduced (fun x y z => x^0*y^0*z^4) := by
  refine ⟨![1,0,0,0,0,0,0,0],![-2,0,0,0,0,0,0],![-2,0,0,0,0,0,0],1,2,1,?_⟩
  intro x y z hs
  simp [cubicEval,lowEval,multi8,multi7,q]
  all_goals linear_combination (-x^2 - y^2 + z^2 + 3)*hs

private theorem mon_010 : IsReduced (fun x y z => x^0*y^1*z^0) := by
  refine ⟨![0,0,1,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],0,0,0,?_⟩
  intro x y z hs
  simp [cubicEval,lowEval,multi8,multi7,q]
  all_goals ring

private theorem mon_011 : IsReduced (fun x y z => x^0*y^1*z^1) := by
  refine ⟨![0,0,0,0,0,0,1,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],0,0,0,?_⟩
  intro x y z hs
  simp [cubicEval,lowEval,multi8,multi7,q]
  all_goals ring

private theorem mon_012 : IsReduced (fun x y z => x^0*y^1*z^2) := by
  refine ⟨![0,0,1,0,0,0,0,0],![0,0,-1,0,0,0,0],![0,0,-1,0,0,0,0],0,0,0,?_⟩
  intro x y z hs
  simp [cubicEval,lowEval,multi8,multi7,q]
  all_goals linear_combination (y)*hs

private theorem mon_013 : IsReduced (fun x y z => x^0*y^1*z^3) := by
  refine ⟨![0,0,0,0,0,0,1,0],![0,0,0,0,0,0,-1],![0,0,0,0,0,0,-1],0,0,0,?_⟩
  intro x y z hs
  simp [cubicEval,lowEval,multi8,multi7,q]
  all_goals linear_combination (y*z)*hs

private theorem mon_020 : IsReduced (fun x y z => x^0*y^2*z^0) := by
  refine ⟨![1,0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,0,0,0,0,0,0],0,0,0,?_⟩
  intro x y z hs
  simp [cubicEval,lowEval,multi8,multi7,q]
  all_goals ring

private theorem mon_021 : IsReduced (fun x y z => x^0*y^2*z^1) := by
  refine ⟨![0,0,0,1,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,1,0,0,0],0,0,0,?_⟩
  intro x y z hs
  simp [cubicEval,lowEval,multi8,multi7,q]
  all_goals ring

private theorem mon_022 : IsReduced (fun x y z => x^0*y^2*z^2) := by
  refine ⟨![1,0,0,0,0,0,0,0],![-1,0,0,0,0,0,0],![0,0,0,0,0,0,0],0,(-1),(-1),?_⟩
  intro x y z hs
  simp [cubicEval,lowEval,multi8,multi7,q]
  all_goals linear_combination (y^2)*hs

private theorem mon_030 : IsReduced (fun x y z => x^0*y^3*z^0) := by
  refine ⟨![0,0,1,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,1,0,0,0,0],0,0,0,?_⟩
  intro x y z hs
  simp [cubicEval,lowEval,multi8,multi7,q]
  all_goals ring

private theorem mon_031 : IsReduced (fun x y z => x^0*y^3*z^1) := by
  refine ⟨![0,0,0,0,0,0,1,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,1],0,0,0,?_⟩
  intro x y z hs
  simp [cubicEval,lowEval,multi8,multi7,q]
  all_goals ring

private theorem mon_040 : IsReduced (fun x y z => x^0*y^4*z^0) := by
  refine ⟨![1,0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![2,0,0,0,0,0,0],0,0,1,?_⟩
  intro x y z hs
  simp [cubicEval,lowEval,multi8,multi7,q]
  all_goals ring

private theorem mon_100 : IsReduced (fun x y z => x^1*y^0*z^0) := by
  refine ⟨![0,1,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],0,0,0,?_⟩
  intro x y z hs
  simp [cubicEval,lowEval,multi8,multi7,q]
  all_goals ring

private theorem mon_101 : IsReduced (fun x y z => x^1*y^0*z^1) := by
  refine ⟨![0,0,0,0,0,1,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],0,0,0,?_⟩
  intro x y z hs
  simp [cubicEval,lowEval,multi8,multi7,q]
  all_goals ring

private theorem mon_102 : IsReduced (fun x y z => x^1*y^0*z^2) := by
  refine ⟨![0,1,0,0,0,0,0,0],![0,-1,0,0,0,0,0],![0,-1,0,0,0,0,0],0,0,0,?_⟩
  intro x y z hs
  simp [cubicEval,lowEval,multi8,multi7,q]
  all_goals linear_combination (x)*hs

private theorem mon_103 : IsReduced (fun x y z => x^1*y^0*z^3) := by
  refine ⟨![0,0,0,0,0,1,0,0],![0,0,0,0,0,-1,0],![0,0,0,0,0,-1,0],0,0,0,?_⟩
  intro x y z hs
  simp [cubicEval,lowEval,multi8,multi7,q]
  all_goals linear_combination (x*z)*hs

private theorem mon_110 : IsReduced (fun x y z => x^1*y^1*z^0) := by
  refine ⟨![0,0,0,0,1,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],0,0,0,?_⟩
  intro x y z hs
  simp [cubicEval,lowEval,multi8,multi7,q]
  all_goals ring

private theorem mon_111 : IsReduced (fun x y z => x^1*y^1*z^1) := by
  refine ⟨![0,0,0,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],0,0,0,?_⟩
  intro x y z hs
  simp [cubicEval,lowEval,multi8,multi7,q]
  all_goals ring

private theorem mon_112 : IsReduced (fun x y z => x^1*y^1*z^2) := by
  refine ⟨![0,0,0,0,1,0,0,0],![0,0,0,0,-1,0,0],![0,0,0,0,-1,0,0],0,0,0,?_⟩
  intro x y z hs
  simp [cubicEval,lowEval,multi8,multi7,q]
  all_goals linear_combination (x*y)*hs

private theorem mon_120 : IsReduced (fun x y z => x^1*y^2*z^0) := by
  refine ⟨![0,1,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,1,0,0,0,0,0],0,0,0,?_⟩
  intro x y z hs
  simp [cubicEval,lowEval,multi8,multi7,q]
  all_goals ring

private theorem mon_121 : IsReduced (fun x y z => x^1*y^2*z^1) := by
  refine ⟨![0,0,0,0,0,1,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,1,0],0,0,0,?_⟩
  intro x y z hs
  simp [cubicEval,lowEval,multi8,multi7,q]
  all_goals ring

private theorem mon_130 : IsReduced (fun x y z => x^1*y^3*z^0) := by
  refine ⟨![0,0,0,0,1,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,1,0,0],0,0,0,?_⟩
  intro x y z hs
  simp [cubicEval,lowEval,multi8,multi7,q]
  all_goals ring

private theorem mon_200 : IsReduced (fun x y z => x^2*y^0*z^0) := by
  refine ⟨![1,0,0,0,0,0,0,0],![1,0,0,0,0,0,0],![0,0,0,0,0,0,0],0,0,0,?_⟩
  intro x y z hs
  simp [cubicEval,lowEval,multi8,multi7,q]
  all_goals ring

private theorem mon_201 : IsReduced (fun x y z => x^2*y^0*z^1) := by
  refine ⟨![0,0,0,1,0,0,0,0],![0,0,0,1,0,0,0],![0,0,0,0,0,0,0],0,0,0,?_⟩
  intro x y z hs
  simp [cubicEval,lowEval,multi8,multi7,q]
  all_goals ring

private theorem mon_202 : IsReduced (fun x y z => x^2*y^0*z^2) := by
  refine ⟨![1,0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![-1,0,0,0,0,0,0],(-1),(-1),0,?_⟩
  intro x y z hs
  simp [cubicEval,lowEval,multi8,multi7,q]
  all_goals linear_combination (x^2)*hs

private theorem mon_210 : IsReduced (fun x y z => x^2*y^1*z^0) := by
  refine ⟨![0,0,1,0,0,0,0,0],![0,0,1,0,0,0,0],![0,0,0,0,0,0,0],0,0,0,?_⟩
  intro x y z hs
  simp [cubicEval,lowEval,multi8,multi7,q]
  all_goals ring

private theorem mon_211 : IsReduced (fun x y z => x^2*y^1*z^1) := by
  refine ⟨![0,0,0,0,0,0,1,0],![0,0,0,0,0,0,1],![0,0,0,0,0,0,0],0,0,0,?_⟩
  intro x y z hs
  simp [cubicEval,lowEval,multi8,multi7,q]
  all_goals ring

private theorem mon_220 : IsReduced (fun x y z => x^2*y^2*z^0) := by
  refine ⟨![1,0,0,0,0,0,0,0],![1,0,0,0,0,0,0],![1,0,0,0,0,0,0],0,1,0,?_⟩
  intro x y z hs
  simp [cubicEval,lowEval,multi8,multi7,q]
  all_goals ring

private theorem mon_300 : IsReduced (fun x y z => x^3*y^0*z^0) := by
  refine ⟨![0,1,0,0,0,0,0,0],![0,1,0,0,0,0,0],![0,0,0,0,0,0,0],0,0,0,?_⟩
  intro x y z hs
  simp [cubicEval,lowEval,multi8,multi7,q]
  all_goals ring

private theorem mon_301 : IsReduced (fun x y z => x^3*y^0*z^1) := by
  refine ⟨![0,0,0,0,0,1,0,0],![0,0,0,0,0,1,0],![0,0,0,0,0,0,0],0,0,0,?_⟩
  intro x y z hs
  simp [cubicEval,lowEval,multi8,multi7,q]
  all_goals ring

private theorem mon_310 : IsReduced (fun x y z => x^3*y^1*z^0) := by
  refine ⟨![0,0,0,0,1,0,0,0],![0,0,0,0,1,0,0],![0,0,0,0,0,0,0],0,0,0,?_⟩
  intro x y z hs
  simp [cubicEval,lowEval,multi8,multi7,q]
  all_goals ring

private theorem mon_400 : IsReduced (fun x y z => x^4*y^0*z^0) := by
  refine ⟨![1,0,0,0,0,0,0,0],![2,0,0,0,0,0,0],![0,0,0,0,0,0,0],1,0,0,?_⟩
  intro x y z hs
  simp [cubicEval,lowEval,multi8,multi7,q]
  all_goals ring

theorem reduced_monomial (i j k : ℕ) (h : i+j+k ≤ 4) :
    IsReduced (fun x y z => x^i*y^j*z^k) := by
  have hi : i ≤ 4 := by omega
  have hj : j ≤ 4 := by omega
  have hk : k ≤ 4 := by omega
  interval_cases i <;> interval_cases j <;> interval_cases k <;> try omega
  all_goals first | exact mon_000 | exact mon_001 | exact mon_002 | exact mon_003 | exact mon_004 | exact mon_010 | exact mon_011 | exact mon_012 | exact mon_013 | exact mon_020 | exact mon_021 | exact mon_022 | exact mon_030 | exact mon_031 | exact mon_040 | exact mon_100 | exact mon_101 | exact mon_102 | exact mon_103 | exact mon_110 | exact mon_111 | exact mon_112 | exact mon_120 | exact mon_121 | exact mon_130 | exact mon_200 | exact mon_201 | exact mon_202 | exact mon_210 | exact mon_211 | exact mon_220 | exact mon_300 | exact mon_301 | exact mon_310 | exact mon_400


/-- Any finite real coefficient sum of monomials of total degree ≤4. -/
theorem reduced_arbitrary_quartic {ι : Type*} (support : Finset ι)
    (a : ι → ℝ) (i j k : ι → ℕ)
    (h : ∀ l ∈ support, i l+j l+k l ≤ 4) :
    IsReduced (fun x y z => ∑ l ∈ support, a l*(x^(i l)*y^(j l)*z^(k l))) := by
  classical
  induction support using Finset.induction_on with
  | empty =>
    simpa using reduced_zero
  | @insert e s he ih =>
    have hr := reduced_monomial (i e) (j e) (k e) (h e (Finset.mem_insert_self e s))
    have hs := ih (fun l hl => h l (Finset.mem_insert_of_mem hl))
    simpa only [Finset.sum_insert he] using reduced_add (reduced_smul (a e) hr) hs

#print axioms reduced_arbitrary_quartic
#print axioms reduced_subtract_H
end ChenDokovic

