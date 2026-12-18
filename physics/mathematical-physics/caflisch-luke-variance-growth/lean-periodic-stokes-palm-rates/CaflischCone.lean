import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic
open Finset
open scoped BigOperators
namespace CaflischStokes

noncomputable def sqNorm {d : ℕ} (k : Fin d → ℤ) : ℝ := ∑ i, (k i : ℝ)^2
noncomputable def length {d : ℕ} (k : Fin d → ℤ) : ℝ := Real.sqrt (sqNorm k)
noncomputable def align {d : ℕ} (e : Fin d → ℝ) (k : Fin d → ℤ) : ℝ := ∑ i, (k i : ℝ)*e i

theorem square_coordinate_le_fourth {e : Fin 4 → ℝ} (he : ∑ i, (e i)^2 = 1) :
    ∃ j, |e j| ≤ 1/2 := by
  by_contra! h
  have hA : ∀ i, (1/4:ℝ) < (e i)^2 := by
    intro i
    have h₁ := h i
    have h₂ : 0 ≤ |e i| := abs_nonneg _
    nlinarith [sq_abs (e i)]
  have hs := sum_lt_sum_of_nonempty (s := (univ : Finset (Fin 4))) univ_nonempty
    (fun i _ => hA i)
  norm_num [he] at hs

theorem square_coordinate_le_half {e : Fin 3 → ℝ} (he : ∑ i, (e i)^2 = 1) :
    ∃ j, |e j| ≤ 3/4 := by
  by_contra! h
  have hA : ∀ i, (9/16:ℝ) < (e i)^2 := by
    intro i
    have h₁ := h i
    have h₂ : 0 ≤ |e i| := abs_nonneg _
    nlinarith [sq_abs (e i)]
  have hs := sum_lt_sum_of_nonempty (s := (univ : Finset (Fin 3))) univ_nonempty
    (fun i _ => hA i)
  norm_num [he] at hs

def axis (d : ℕ) (j : Fin d) (i : Fin d) : ℤ := if i=j then 1 else 0

theorem one_conic_axis {e : Fin 3 → ℝ} (he : ∑ i, (e i)^2 = 1) :
    ∃ k : Fin 3 → ℤ, length k = 1 ∧ |align e k| ≤ (3/4)*length k := by
  obtain ⟨j,hj⟩ := square_coordinate_le_half he
  refine ⟨axis 3 j, ?_, ?_⟩
  · simp [length,sqNorm,axis,apply_ite]
  · simpa [align, length, sqNorm,axis,apply_ite] using hj

def coneCube (j : Fin 4) (N : ℕ) (a : Fin 4 → Fin N) (i : Fin 4) : ℤ :=
  (if i=j then 32*(N:ℤ) else 0) + (a i : ℕ)

theorem cone_cube_embed (j : Fin 4) (N : ℕ) :
    Function.Injective (coneCube j N) := by
  intro a b h
  funext i
  apply Fin.ext
  have hh := congrFun h i
  unfold coneCube at hh
  omega

theorem four_dimensional_cone_cube {e : Fin 4 → ℝ} (he : ∑ i, (e i)^2 = 1)
    {j : Fin 4} (hj : |e j| ≤ 1/2) (N : ℕ) (a : Fin 4 → Fin N) :
    (32:ℝ)*N ≤ length (coneCube j N a) ∧ length (coneCube j N a) ≤ 36*N ∧
      |align e (coneCube j N a)| ≤ (3/4)*length (coneCube j N a) := by
  let k := coneCube j N a
  have hN : 0 ≤ (N:ℝ) := by positivity
  have hr (i : Fin 4) : (k i : ℝ) = (if i=j then 32*(N:ℝ) else 0) + (a i : ℕ) := by
    simp [k,coneCube, Int.cast_ite]
  have ha (i : Fin 4) : ((a i : ℕ):ℝ) ≤ N := by exact_mod_cast (a i).isLt.le
  have hkn (i : Fin 4) : 0 ≤ (k i : ℝ) := by
    rw [hr]; split <;> positivity
  have hk : (32:ℝ)*N ≤ (k j : ℝ) := by
    rw [hr,if_pos rfl]
    have : 0 ≤ ((a j : ℕ):ℝ) := by positivity
    linarith
  have hlower : (32:ℝ)*N ≤ length k := by
    have hsum : (k j : ℝ)^2 ≤ sqNorm k := by
      unfold sqNorm
      exact single_le_sum (f := fun i => (k i : ℝ)^2) (fun i _ => sq_nonneg _) (mem_univ j)
    exact hk.trans (Real.le_sqrt_of_sq_le hsum)
  have hsum : ∑ i, (k i : ℝ) ≤ 36*N := by
    simp_rw [hr]
    rw [sum_add_distrib, sum_ite_eq']
    have h := sum_le_sum (s := univ) (fun i _ => ha i)
    norm_num at h ⊢
    linarith
  have hsq : sqNorm k ≤ (∑ i, (k i : ℝ))^2 := by
    apply sum_sq_le_sq_sum_of_nonneg
    exact fun i _ => hkn i
  have hlen : length k ≤ 36*N :=
    (Real.sqrt_le_iff.mpr ⟨by positivity, hsq.trans (by
      have h := sum_nonneg (s := univ) (fun i _ => hkn i)
      nlinarith [mul_nonneg (sub_nonneg.mpr hsum) (show 0 ≤ 36*(N:ℝ)+(∑ i, (k i : ℝ)) by positivity)] )⟩)
  have he1 (i : Fin 4) : |e i| ≤ 1 := by
    have h := single_le_sum (s := univ) (f := fun i => (e i)^2) (fun l _ => sq_nonneg _) (mem_univ i)
    rw [he] at h
    nlinarith [sq_abs (e i), abs_nonneg (e i)]
  have heq : align e k = 32*N*e j + ∑ i, ((a i : ℕ):ℝ)*e i := by
    unfold align
    simp_rw [hr, add_mul, ite_mul, zero_mul]
    rw [sum_add_distrib, sum_ite_eq']
    simp
  have hab : |align e k| ≤ 20*N := by
    rw [heq]
    have h₁ : |32*(N:ℝ)*e j| ≤ 16*N := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 32*(N:ℝ))]
      nlinarith [mul_le_mul_of_nonneg_left hj hN]
    have h₂ : |∑ i, ((a i : ℕ):ℝ)*e i| ≤ 4*N := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ i : Fin 4, (N:ℝ) := by
          apply sum_le_sum
          intro i _
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((a i : ℕ):ℝ))]
          exact (mul_le_mul_of_nonneg_left (he1 i) (by positivity)).trans (by simpa using ha i)
        _ = _ := by norm_num
    exact (abs_add_le _ _).trans (by linarith)
  exact ⟨hlower, hlen, hab.trans (by linarith)⟩
end CaflischStokes
