import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

namespace RKUniform
open scoped BigOperators InnerProductSpace Matrix
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {I : Type*} [Fintype I] [DecidableEq I]

def m {I : Type*} (a : I → I → ℝ) (b : I → ℝ) (i j : I) : ℝ :=
  b i * a i j + b j * a j i - b i * b j

theorem energy {I : Type*} [Fintype I] (a : I → I → ℝ) (b : I → ℝ) (u : E) (h : ℝ) (k : I → E) :
    ‖u + h • ∑ i, b i • k i‖^2 - ‖u‖^2 =
      2*h*(∑ i, b i * ⟪u + h • ∑ j, a i j • k j, k i⟫_ℝ) -
      h^2*(∑ i, ∑ j, m a b i j * ⟪k i,k j⟫_ℝ) := by
  classical
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    inner_smul_right, inner_sum, ← real_inner_self_eq_norm_sq (∑ i, b i • k i)]
  simp only [inner_smul_right, inner_add_left, real_inner_smul_left, sum_inner,
    m, sub_mul, add_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  have hs : (∑ i, ∑ j, b i * a i j * ⟪k i,k j⟫_ℝ) =
      ∑ i, ∑ j, b j * a j i * ⟪k i,k j⟫_ℝ := by
    rw [Finset.sum_comm]
    congr 1
    funext i
    congr 1
    funext j
    rw [real_inner_comm]
  have hsum : (∑ i, b i * ⟪k i, ∑ j, b j • k j⟫_ℝ) =
      ∑ i, ∑ j, b i * b j * ⟪k i,k j⟫_ℝ := by
    simp_rw [inner_sum, inner_smul_right, Finset.mul_sum, mul_assoc]
  have hstage : (∑ i, b i * (⟪u,k i⟫_ℝ + h * ∑ j, a i j * ⟪k j,k i⟫_ℝ)) =
      (∑ i, b i * ⟪u,k i⟫_ℝ) + h * ∑ i, ∑ j, b i * a i j * ⟪k i,k j⟫_ℝ := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [real_inner_comm (k j)]
    ring
  rw [hsum, hstage, ← hs]
  ring


def pairing (S : Matrix I I ℝ) (k : I → E) : ℝ :=
  ∑ i, ∑ j, S i j * ⟪k i,k j⟫_ℝ

theorem outer_pairing (d : I → ℝ) (k : I → E) :
    pairing (fun i j => d i * d j) k = ‖∑ i, d i • k i‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, pairing, mul_assoc]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_comm (k i) (k j)]

theorem psd_pairing (S : Matrix I I ℝ) (hS : S.PosSemidef) (k : I → E) :
    0 ≤ pairing S k := by
  let U : Matrix I I ℝ := hS.isHermitian.eigenvectorUnitary
  let e := hS.isHermitian.eigenvalues
  have hentry (i j : I) : S i j = ∑ l, e l * (U i l * U j l) := by
    nth_rw 1 [hS.isHermitian.spectral_theorem]
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.star_apply, star_trivial,
      Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, U, e]
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hs : pairing S k = ∑ l, e l * pairing (fun i j => U i l * U j l) k := by
    unfold pairing
    simp_rw [hentry, Finset.sum_mul]
    calc
      _ = ∑ i, ∑ l, ∑ j, e l * (U i l * U j l) * ⟪k i,k j⟫_ℝ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
      _ = _ := by
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum, mul_assoc]
  rw [hs]
  apply Finset.sum_nonneg
  intro l _
  rw [outer_pairing]
  exact mul_nonneg (hS.eigenvalues_nonneg l) (sq_nonneg _)

variable {n : ℕ}

structure Tableau (n : ℕ) where
  a : Fin n → Fin n → ℝ
  b : Fin n → ℝ
  c : Fin n → ℝ
  explicit : ∀ i j, i.val ≤ j.val → a i j = 0

def stage (A : Tableau n) (t h : ℝ) (u : E) (f : ℝ → E → E) (i : Fin n) : E :=
  u + h • ∑ j : Fin n, if _hj : j.val < i.val then
    A.a i j • f (t + A.c j * h) (stage A t h u f j) else 0
termination_by i.val

def slope (A : Tableau n) (t h : ℝ) (u : E) (f : ℝ → E → E) (i : Fin n) : E :=
  f (t+A.c i*h) (stage A t h u f i)

def step (A : Tableau n) (t h : ℝ) (u : E) (f : ℝ → E → E) : E :=
  u + h • ∑ i, A.b i • slope A t h u f i

theorem stage_full (A : Tableau n) (t h : ℝ) (u : E) (f : ℝ → E → E) (i : Fin n) :
    stage A t h u f i = u + h • ∑ j, A.a i j • slope A t h u f j := by
  conv_lhs => rw [stage]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  split_ifs with hj
  · rfl
  · rw [A.explicit i j (Nat.le_of_not_gt hj), zero_smul]

def Edges (A : Tableau n) := {e : Fin n × Fin n // e.1 < e.2 ∧ A.c e.1 = A.c e.2}

noncomputable instance (A : Tableau n) : Fintype (Edges A) := by
  classical
  unfold Edges
  infer_instance

def rowDiff (A : Tableau n) (e : Edges A) (i : Fin n) : ℝ :=
  A.a e.val.1 i - A.a e.val.2 i

def basisDiff (A : Tableau n) (e : Edges A) (i : Fin n) : ℝ :=
  (if i = e.val.1 then 1 else 0) - (if i = e.val.2 then 1 else 0)

def q (A : Tableau n) (ρ : ℝ) (e : Edges A) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ρ^2 * (rowDiff A e i * rowDiff A e j) - basisDiff A e i * basisDiff A e j

def certificate (A : Tableau n) (ρ : ℝ) (γ : Edges A → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => m A.a A.b i j - ∑ e, γ e * q A ρ e i j

theorem q_pairing (A : Tableau n) (ρ : ℝ) (e : Edges A) (k : Fin n → E) :
    pairing (q A ρ e) k = ρ^2 * ‖∑ i, rowDiff A e i • k i‖^2 -
      ‖k e.val.1 - k e.val.2‖^2 := by
  have hD : (∑ i, basisDiff A e i • k i) = k e.val.1 - k e.val.2 := by
    simp [basisDiff, sub_smul, Finset.sum_sub_distrib, ite_smul]
  rw [← hD, ← outer_pairing, ← outer_pairing]
  simp [q, pairing, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]

theorem certificate_pairing (A : Tableau n) (ρ : ℝ) (γ : Edges A → ℝ) (k : Fin n → E) :
    pairing (fun i j => m A.a A.b i j) k = pairing (certificate A ρ γ) k +
      ∑ e, γ e * pairing (q A ρ e) k := by
  unfold pairing certificate
  simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  have hh : (∑ i, ∑ j, ∑ e, γ e * (q A ρ e i j * ⟪k i,k j⟫_ℝ)) =
      ∑ e, ∑ i, ∑ j, γ e * (q A ρ e i j * ⟪k i,k j⟫_ℝ) := by
    calc
      _ = ∑ i, ∑ e, ∑ j, γ e * (q A ρ e i j * ⟪k i,k j⟫_ℝ) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
      _ = _ := Finset.sum_comm
  rw [hh]
  ring

theorem q_true_stage_nonneg (A : Tableau n) (ρ t h L : ℝ) (u : E) (f : ℝ → E → E)
    (hh : 0 ≤ h) (hL : 0 ≤ L) (hcfl : h*L ≤ ρ)
    (hlip : ∀ t x y, ‖f t x - f t y‖ ≤ L * ‖x-y‖) (e : Edges A) :
    0 ≤ pairing (q A ρ e) (slope A t h u f) := by
  let k := slope A t h u f
  let Z := ∑ j, rowDiff A e j • k j
  have hstate : stage A t h u f e.val.1 - stage A t h u f e.val.2 = h • Z := by
    rw [stage_full, stage_full, add_sub_add_left_eq_sub, ← smul_sub]
    simp [Z, k, rowDiff, sub_smul, Finset.sum_sub_distrib]
  have hK : ‖k e.val.1 - k e.val.2‖ ≤ L * (h * ‖Z‖) := by
    have ht : A.c e.val.1 = A.c e.val.2 := e.property.2
    have hbound := hlip (t+A.c e.val.2*h) (stage A t h u f e.val.1) (stage A t h u f e.val.2)
    rw [hstate, norm_smul, Real.norm_eq_abs, abs_of_nonneg hh] at hbound
    simpa only [k,slope,ht] using hbound
  have hB : ‖k e.val.1 - k e.val.2‖ ≤ ρ*‖Z‖ := by
    calc
      _ ≤ L*(h*‖Z‖) := hK
      _ = (h*L)*‖Z‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcfl (norm_nonneg _)
  have hm := pow_le_pow_left₀ (norm_nonneg _) hB 2
  rw [q_pairing]
  change 0 ≤ ρ^2 * ‖Z‖^2 - ‖k e.val.1-k e.val.2‖^2
  rw [mul_pow] at hm
  exact sub_nonneg.mpr hm

theorem sufficient (A : Tableau n) (ρ t h L : ℝ) (u : E) (f : ℝ → E → E)
    (hρ : 0 < ρ) (hh : 0 ≤ h) (hL : 0 ≤ L) (hcfl : h*L ≤ ρ)
    (hb : ∀ i, 0 ≤ A.b i)
    (hdiss : ∀ t x, ⟪x,f t x⟫_ℝ ≤ 0)
    (hlip : ∀ t x y, ‖f t x - f t y‖ ≤ L * ‖x-y‖)
    (γ : Edges A → ℝ) (hγ : ∀ e, 0 ≤ γ e)
    (hcert : (certificate A ρ γ).PosSemidef) :
    ‖step A t h u f‖ ≤ ‖u‖ := by
  let k := slope A t h u f
  have hgram : 0 ≤ pairing (fun i j => m A.a A.b i j) k := by
    rw [certificate_pairing A ρ γ]
    exact add_nonneg (psd_pairing _ hcert k)
      (Finset.sum_nonneg fun e _ => mul_nonneg (hγ e)
        (q_true_stage_nonneg A ρ t h L u f hh hL hcfl hlip e))
  have hd : (∑ i, A.b i * ⟪u + h • ∑ j, A.a i j • k j,k i⟫_ℝ) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    rw [← stage_full]
    exact mul_nonpos_of_nonneg_of_nonpos (hb i) (hdiss _ _)
  have he := energy A.a A.b u h k
  change ‖step A t h u f‖^2 - ‖u‖^2 = _ - h^2 * pairing (fun i j => m A.a A.b i j) k at he
  have hm := mul_nonneg (sq_nonneg h) hgram
  have hp := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*h by positivity) hd
  nlinarith [norm_nonneg u, norm_nonneg (step A t h u f)]

#print axioms sufficient

end
end RKUniform
