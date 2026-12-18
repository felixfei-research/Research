import BoseDuhamel
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open scoped BigOperators Matrix Matrix.Norms.Operator
open Set MeasureTheory intervalIntegral NormedSpace
noncomputable section
namespace BoseTransfer
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Mat (ι : Type*) := Matrix ι ι ℝ

def EntryNonneg (A : Mat ι) := ∀ i j, 0 ≤ A i j
def EntryLE (A B : Mat ι) := ∀ i j, A i j ≤ B i j

def entryCLM (i j : ι) : Mat ι →L[ℝ] ℝ :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap

theorem mul_entry_nonneg {A B : Mat ι} (hA : EntryNonneg A) (hB : EntryNonneg B) :
    EntryNonneg (A*B) := by
  intro i j
  exact Finset.sum_nonneg (fun k _ => mul_nonneg (hA i k) (hB k j))

theorem pow_entry_nonneg {A : Mat ι} (hA : EntryNonneg A) (n : ℕ) :
    EntryNonneg (A^n) := by
  induction n with
  | zero => intro i j; simp [Matrix.one_apply]; split <;> positivity
  | succ n ih => rw [pow_succ]; exact mul_entry_nonneg ih hA

theorem exp_entry_nonneg {A : Mat ι} (hA : EntryNonneg A) :
    EntryNonneg (exp ℝ A) := by
  intro i j
  change 0 ≤ entryCLM i j (exp ℝ A)
  rw [congrFun (exp_eq_tsum (𝕂:=ℝ) (𝔸:=Mat ι)) A,
    (entryCLM i j).map_tsum (expSeries_summable' (𝕂:=ℝ) A)]
  apply tsum_nonneg
  intro n
  change 0 ≤ ((n.factorial : ℝ)⁻¹) * (A^n) i j
  exact mul_nonneg (by positivity) (pow_entry_nonneg hA n i j)

theorem exp_metzler_nonneg {A : Mat ι} (hA : ∀ i j, i ≠ j → 0 ≤ A i j) (t : ℝ) (ht : 0 ≤ t) :
    EntryNonneg (matExp A t) := by
  let c : ℝ := ∑ i, |A i i|
  have hc (i : ι) : |A i i| ≤ c :=
    Finset.single_le_sum (f := fun j => |A j j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have hM : EntryNonneg (A+c • (1 : Mat ι)) := by
    intro i j
    by_cases h : i=j
    · subst j
      simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
      linarith [hc i, neg_abs_le (A i i)]
    · simpa [Matrix.one_apply_ne h] using hA i j h
  have hMt : EntryNonneg (t • (A+c • (1 : Mat ι))) :=
    fun i j => mul_nonneg ht (hM i j)
  have he := exp_entry_nonneg hMt
  have eq : t • (A+c • (1 : Mat ι)) = t • A+(t*c) • (1 : Mat ι) := by rw [smul_add,smul_smul]
  have hCo : Commute (t • A) ((t*c) • (1 : Mat ι)) := by
    change (t • A) * ((t*c) • (1 : Mat ι)) = ((t*c) • (1 : Mat ι)) * (t • A)
    rw [mul_smul_comm,mul_one,smul_mul_assoc,one_mul,smul_smul]
  rw [eq,exp_add_of_commute hCo] at he
  have hE : exp ℝ ((t*c) • (1 : Mat ι)) = Real.exp (t*c) • (1 : Mat ι) := by
    rw [← Algebra.algebraMap_eq_smul_one,← map_exp ℝ (algebraMap ℝ (Mat ι)) (continuous_algebraMap _ _)]
    rw [Algebra.algebraMap_eq_smul_one,← Real.exp_eq_exp_ℝ]
  rw [hE,mul_smul_comm,mul_one] at he
  intro i j
  change 0 ≤ (exp ℝ (t • A)) i j
  have h := he i j
  change 0 ≤ Real.exp (t*c)*(exp ℝ (t • A)) i j at h
  exact nonneg_of_mul_nonneg_right h (Real.exp_pos _)

theorem mat_integral_entry (f : ℝ → Mat ι) {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (i j : ι) :
    (∫ t in a..b,f t) i j = ∫ t in a..b, (f t) i j :=
  (entryCLM i j).intervalIntegral_comp_comm hf |>.symm

def duhamel_iter_partial (A B : Mat ι) (n : ℕ) (T : ℝ) : Mat ι :=
  match n with
  | 0 => matExp A T
  | n+1 => matExp A T + ∫ t in 0..T, matExp A (T-t)*B*duhamel_iter_partial A B n t


theorem duhamel_partial_cont (A B : Mat ι) (n : ℕ) :
    Continuous (duhamel_iter_partial A B n) := by
  induction n with
  | zero => exact matExp_continuous A
  | succ n ih =>
    have hc : Continuous (Function.uncurry (fun T t : ℝ => matExp A (T-t)*B*
        duhamel_iter_partial A B n t)) := by
      exact (((matExp_continuous A).comp (continuous_fst.sub continuous_snd)).mul continuous_const).mul
        (ih.comp continuous_snd)
    exact (matExp_continuous A).add
      (continuous_parametric_intervalIntegral_of_continuous (μ:=volume) hc continuous_id)

theorem matrix_integral_mono {f g : ℝ → Mat ι} {T : ℝ} (hT : 0 ≤ T)
    (hf : Continuous f) (hg : Continuous g) (h : ∀ t ∈ Icc 0 T, EntryLE (f t) (g t)) :
    EntryLE (∫ t in 0..T, f t) (∫ t in 0..T, g t) := by
  intro i j
  rw [mat_integral_entry f (hf.intervalIntegrable _ _),mat_integral_entry g (hg.intervalIntegrable _ _)]
  exact intervalIntegral.integral_mono_on hT
    (((entryCLM i j).continuous.comp hf).intervalIntegrable _ _)
    (((entryCLM i j).continuous.comp hg).intervalIntegrable _ _)
    (fun t ht => h t ht i j)

theorem matrix_mul_entry_mono {A X Y : Mat ι} (hA : EntryNonneg A) (hXY : EntryLE X Y) :
    EntryLE (A*X) (A*Y) := by
  intro i j
  exact Finset.sum_le_sum (fun l _ => mul_le_mul_of_nonneg_left (hXY l j) (hA i l))

theorem duhamel_partial_le_exp (A B : Mat ι) (hA : ∀ i j,i≠j → 0≤A i j)
    (hB : EntryNonneg B) (n : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    EntryLE (duhamel_iter_partial A B n T) (matExp (A+B) T) := by
  have hAB : ∀ i j,i≠j → 0≤(A+B) i j := fun i j hij => add_nonneg (hA i j hij) (hB i j)
  induction n generalizing T with
  | zero =>
    rw [duhamel_iter_partial,matExp_duhamel A B]
    intro i j
    rw [Matrix.add_apply]
    apply le_add_of_nonneg_right
    let f (t : ℝ) := matExp A (T-t)*B*matExp (A+B) t
    have hfc : Continuous f := (((matExp_continuous A).comp (continuous_const.sub continuous_id)).mul
      continuous_const).mul (matExp_continuous (A+B))
    rw [mat_integral_entry f (hfc.intervalIntegrable _ _)]
    exact intervalIntegral.integral_nonneg hT (fun t ht =>
      mul_entry_nonneg (mul_entry_nonneg (exp_metzler_nonneg hA _ (sub_nonneg.mpr ht.2)) hB)
        (exp_metzler_nonneg hAB _ ht.1) i j)
  | succ n ih =>
    rw [duhamel_iter_partial,matExp_duhamel A B]
    have h := matrix_integral_mono hT
      ((((matExp_continuous A).comp (continuous_const.sub continuous_id)).mul continuous_const).mul
        (duhamel_partial_cont A B n))
      ((((matExp_continuous A).comp (continuous_const.sub continuous_id)).mul continuous_const).mul
        (matExp_continuous (A+B)))
      (fun t h => matrix_mul_entry_mono
        (mul_entry_nonneg (exp_metzler_nonneg hA _ (sub_nonneg.mpr h.2)) hB) (ih t h.1))
    intro i j
    simp only [Matrix.add_apply]
    exact add_le_add_left (h i j) _

end BoseTransfer
