import NashGaugeFields
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal Topology BigOperators
noncomputable section
namespace NishimoriCoexistence
open NishimoriOrder

section GibbsExpectation
variable {ι : Type*} [Fintype ι] [Nonempty ι]

def probGibbsMean (a f : ι→ℝ) : ℝ :=
  (∑ s, Real.exp (a s)*f s)/(∑ s, Real.exp (a s))

lemma probGibbsMean_abs {a f : ι→ℝ} {C : ℝ} (h : ∀ s, |f s| ≤ C) :
    |probGibbsMean a f| ≤ C := by
  have hP : 0 < ∑ s, Real.exp (a s) := Finset.sum_pos (fun s _=>Real.exp_pos _) Finset.univ_nonempty
  unfold probGibbsMean
  rw [abs_div,abs_of_pos hP,div_le_iff₀ hP]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  rw [mul_comm C,Finset.sum_mul]
  exact Finset.sum_le_sum fun s _=>by
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (h s) (Real.exp_pos _).le

lemma probGibbsMean_path_derivative (a v f : ι→ℝ) (t : ℝ) :
    HasDerivAt (fun t=>probGibbsMean (fun s=>a s+t*v s) f)
      (probGibbsMean (fun s=>a s+t*v s) (fun s=>f s*v s) -
        probGibbsMean (fun s=>a s+t*v s) f * probGibbsMean (fun s=>a s+t*v s) v) t := by
  let w (t : ℝ) (s : ι) := Real.exp (a s+t*v s)
  have D (s : ι) : HasDerivAt (fun t=>w t s) (w t s*v s) t := by
    have H : HasDerivAt (fun t=>a s+t*v s) (v s) t := by
      simpa using ((hasDerivAt_id t).mul_const (v s)).const_add (a s)
    exact H.exp
  have P : 0 < ∑ s,w t s := Finset.sum_pos (fun s _=>Real.exp_pos _) Finset.univ_nonempty
  have dN : HasDerivAt (fun t=>∑ s,w t s*f s) (∑ s,(w t s*v s)*f s) t := by
    convert HasDerivAt.sum (u:=(Finset.univ : Finset ι)) (fun s _=>(D s).mul_const (f s)) using 1
    ext x; simp [Finset.sum_apply]
  have dD : HasDerivAt (fun t=>∑ s,w t s) (∑ s,w t s*v s) t := by
    convert HasDerivAt.sum (u:=(Finset.univ : Finset ι)) (fun s _=>D s) using 1
    ext x; simp [Finset.sum_apply]
  convert dN.div dD P.ne' using 1
  unfold probGibbsMean
  have E : (∑ s,Real.exp (a s+t*v s)*(f s*v s)) = ∑ s,w t s*v s*f s := by
    apply Finset.sum_congr rfl; intro s _; unfold w; ring
  rw [E]
  change (∑ s,w t s*v s*f s)/(∑ s,w t s) -
      ((∑ s,w t s*f s)/(∑ s,w t s))*((∑ s,w t s*v s)/(∑ s,w t s)) = _
  field_simp [P.ne']

lemma probGibbsMean_path_bound (a v f : ι→ℝ) {C A : ℝ}
    (hC : 0≤C) (hA : 0≤A) (hf : ∀ s, |f s|≤C) (hv : ∀ s, |v s|≤A) :
    |probGibbsMean (a+v) f - probGibbsMean a f| ≤ 2*C*A := by
  let F t := probGibbsMean (fun s=>a s+t*v s) f
  let D t := probGibbsMean (fun s=>a s+t*v s) (fun s=>f s*v s) -
        probGibbsMean (fun s=>a s+t*v s) f * probGibbsMean (fun s=>a s+t*v s) v
  have E (t : ℝ) : HasDerivAt F (D t) t := probGibbsMean_path_derivative a v f t
  have H (t : ℝ) : ‖D t‖ ≤ 2*C*A := by
    let b s := a s+t*v s
    have U : |probGibbsMean b (fun s=>f s*v s)| ≤ C*A :=
      probGibbsMean_abs (fun s=>by rw [abs_mul]; exact mul_le_mul (hf s) (hv s) (abs_nonneg _) hC)
    have V := probGibbsMean_abs (a:=b) hf
    have W := probGibbsMean_abs (a:=b) hv
    have B : |probGibbsMean b f * probGibbsMean b v| ≤ C*A := by
      rw [abs_mul]
      exact mul_le_mul V W (abs_nonneg _) hC
    rw [Real.norm_eq_abs]
    change |probGibbsMean b (fun s=>f s*v s)-probGibbsMean b f*probGibbsMean b v| ≤ _
    exact (abs_sub _ _).trans (by linarith)
  have J := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (E t).hasDerivWithinAt) (fun t _=>H t)
  simpa [F,Real.norm_eq_abs,Pi.add_apply] using J
end GibbsExpectation

def blockExpectation {V : Type*} [DecidableEq V] {A : Finset V} (β : ℝ) (inside : Spin A→ℝ)
    (field : A→ℝ) (f : Spin A→ℝ) : ℝ :=
  probGibbsMean (fun s=>β*(inside s+∑ i : A, sign (s i)*field i)) f

theorem actual_finite_field_lipschitz {V : Type*} [DecidableEq V] {A : Finset V} {β C : ℝ} (hβ : 0≤β) (hC : 0≤C)
    (inside : Spin A→ℝ) (f : Spin A→ℝ) (hf : ∀ s, |f s| ≤ C) (u v : A→ℝ) :
    |blockExpectation β inside u f - blockExpectation β inside v f| ≤
      2*β*C*(∑ i : A, |u i-v i|) := by
  let a (s : Spin A) := β*(inside s+∑ i : A,sign (s i)*v i)
  let d (s : Spin A) := β*(∑ i : A,sign (s i)*(u i-v i))
  let D := β*(∑ i : A,|u i-v i|)
  have hD : 0≤D := by dsimp [D]; positivity
  have hd (s : Spin A) : |d s|≤D := by
    unfold d D
    rw [abs_mul,abs_of_nonneg hβ]
    gcongr
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    simp only [abs_mul,sign_abs,one_mul,le_rfl]
  have E : a+d = fun s=>β*(inside s+∑ i : A, sign (s i)*u i) := by
    funext s
    unfold a d
    simp only [Pi.add_apply,mul_sub,Finset.sum_sub_distrib]
    ring
  have H := probGibbsMean_path_bound a d f hC hD hf hd
  rw [E] at H
  change _ ≤ 2*C*(β*(∑ i : A,|u i-v i|)) at H
  convert H using 1 <;> ring

#print axioms actual_finite_field_lipschitz
end NishimoriCoexistence
