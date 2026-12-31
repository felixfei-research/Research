import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Order.Zorn
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Topology.Sequences
import Mathlib.Topology.Order.Bornology
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace RKClockHistory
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
end RKClockHistory


open scoped InnerProductSpace BigOperators
open Finset
namespace RKClockHistoryExt

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem centered_variance (w : I → ℝ) (v : I → E)
    (hw : (∑ i,w i) = 1) (hv : (∑ i,w i • v i) = 0) :
    (∑ i,w i * ‖v i‖^2) = (∑ i,∑ j,w i * w j * ‖v i-v j‖^2)/2 := by
  have h₁ i : (∑ j,w i * w j * ‖v i‖^2) = w i * ‖v i‖^2 := by
    calc
      _ = (w i * ‖v i‖^2) * ∑ j,w j := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      _ = _ := by simp [hw]
  have h₂ j : (∑ i,w i * w j * ‖v j‖^2) = w j * ‖v j‖^2 := by
    calc
      _ = (w j * ‖v j‖^2) * ∑ i,w i := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      _ = _ := by simp [hw]
  have h₀ i : (∑ j,w i * w j * (2*⟪v i,v j⟫_ℝ)) = 0 := by
    calc
      _ = (2*w i) * ⟪v i, ∑ j,w j • v j⟫_ℝ := by
        rw [inner_sum,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [real_inner_smul_right]
        ring
      _ = _ := by simp [hv]
  simp_rw [norm_sub_sq_real]
  simp only [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  have he : (∑ i,∑ j,w i * w j * ‖v j‖^2) = ∑ i,w i * ‖v i‖^2 := by rw [Finset.sum_comm]; simp_rw [h₂]
  rw [he]
  simp_rw [h₁,h₀]
  simp

theorem centered_sum (w : I → ℝ) (v : I → E) (hw : (∑ i,w i)=1) :
    (∑ i, w i • (v i - ∑ j,w j • v j)) = 0 := by
  simp_rw [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hw,one_smul,sub_self]

theorem variance_decomp (w : I → ℝ) (v : I → E) (x : E) (hw : (∑ i,w i)=1) :
    (∑ i,w i * ‖v i - x‖^2) =
      (∑ i,∑ j,w i*w j*‖v i-v j‖^2)/2 + ‖(∑ j,w j • v j) - x‖^2 := by
  let z := ∑ j,w j • v j
  have h := centered_variance w (fun i => v i-z) hw (centered_sum w v hw)
  simp_rw [sub_sub_sub_cancel_right] at h
  have hin i : ⟪v i-z,z-x⟫_ℝ = ⟪v i-x,z-x⟫_ℝ - ⟪z-x,z-x⟫_ℝ := by
    rw [← inner_sub_left,sub_sub_sub_cancel_right]
  calc
    _ = (∑ i,w i * ‖v i-z‖^2) + ‖z-x‖^2 := by
      have hh (i : I) : ‖v i-x‖^2 = ‖v i-z‖^2+2*⟪v i-z,z-x⟫_ℝ + ‖z-x‖^2 := by
        rw [← norm_add_sq_real,sub_add_sub_cancel]
      simp_rw [hh,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hw,one_mul]
      have hzero : (∑ i,w i * (2*⟪v i-z,z-x⟫_ℝ)) = 0 := by
        rw [show (∑ i,w i * (2*⟪v i-z,z-x⟫_ℝ)) = 2 * ⟪∑ i,w i • (v i-z),z-x⟫_ℝ by
          rw [sum_inner,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [real_inner_smul_left]
          ring]
        simp [z,centered_sum w v hw]
      rw [hzero]; ring
    _ = _ := by rw [h]

open Set Filter Metric
open scoped Topology

theorem exists_barycentric_minimax [Nonempty I]
    (v : I → E) (r : I → ℝ) :
    ∃ z : E, ∃ t : ℝ, z ∈ convexHull ℝ {p | ∃ i, ‖z-v i‖^2-r i = t ∧ v i=p} ∧
      ∀ i, ‖z-v i‖^2-r i ≤ t := by
  classical
  let q (i : I) (z : E) : ℝ := ‖z-v i‖^2-r i
  let F (z : E) := univ.sup' univ_nonempty (fun i => q i z)
  let K := convexHull ℝ (Set.range v)
  have hc (i : I) : Continuous (q i) := by dsimp [q]; fun_prop
  have hF : Continuous F :=
    Continuous.finset_sup'_apply univ_nonempty (fun i _ => hc i)
  have hK : IsCompact K := (Set.finite_range v).isCompact_convexHull
  obtain ⟨z,hz,hmin⟩ := hK.exists_isMinOn ((Set.range_nonempty _).mono (subset_convexHull ℝ _)) hF.continuousOn
  have hle (i : I) : q i z ≤ F z := Finset.le_sup' (f := fun i => q i z) (Finset.mem_univ i)
  let A : Set E := {p | ∃ i, q i z = F z ∧ v i=p}
  let H := convexHull ℝ A
  refine ⟨z,F z,?_,hle⟩
  change z ∈ H
  by_contra hn
  have ha : A.Nonempty := by
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' (univ_nonempty : (univ : Finset I).Nonempty) (fun i => q i z)
    exact ⟨v i,i,hi.symm,rfl⟩
  have han : A ⊆ Set.range v := by rintro _ ⟨i,_,rfl⟩; exact Set.mem_range_self _
  have hH : IsCompact H := ((Set.finite_range v).subset han).isCompact_convexHull
  have hHK : H ⊆ K := convexHull_mono han
  obtain ⟨p,hp,hproj⟩ := exists_norm_eq_iInf_of_complete_convex
    (ha.mono (subset_convexHull ℝ A)) hH.isComplete (convex_convexHull ℝ A) z
  have hpineq := (norm_eq_iInf_iff_real_inner_le_zero (convex_convexHull ℝ A) hp).mp hproj
  have hneq : z-p ≠ 0 := sub_ne_zero.mpr (fun h => hn (h.symm ▸ hp))
  let move (s : ℝ) := z + s • (p-z)
  have hcont : Continuous move := by dsimp [move]; fun_prop
  have heach (i : I) : ∀ᶠ s in nhdsWithin (0:ℝ) (Ioi 0), q i (move s) < F z := by
    by_cases hi : q i z = F z
    · have hmem : v i ∈ H := subset_convexHull ℝ A ⟨i,hi,rfl⟩
      have hb := hpineq (v i) hmem
      have hzq : ⟪z-v i,p-z⟫_ℝ ≤ -‖p-z‖^2 := by
        have hswap : ⟪z-v i,p-z⟫_ℝ =
            -‖p-z‖^2+⟪z-p,v i-p⟫_ℝ := by
          rw [show z-v i = (z-p)-(v i-p) by abel,
            show p-z = -(z-p) by abel, inner_neg_right,inner_sub_left,
            real_inner_self_eq_norm_sq, real_inner_comm (v i-p) (z-p),norm_neg]
          ring
        linarith
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with s hs hsl
      have hs0 : (0:ℝ) < s := hs
      have hs1 : s < (1:ℝ) := hsl
      have hnorm : ‖p-z‖^2 > 0 := sq_pos_of_ne_zero (ne_of_gt (norm_pos_iff.mpr (sub_ne_zero.mpr (sub_ne_zero.mp hneq).symm)))
      have hcal : q i (move s) = q i z + 2*s*⟪z-v i,p-z⟫_ℝ + s^2 * ‖p-z‖^2 := by
        dsimp [q,move]
        rw [show z+s • (p-z)-v i = (z-v i)+s • (p-z) by abel,
          norm_add_sq_real,real_inner_smul_right, norm_smul, mul_pow,Real.norm_eq_abs,sq_abs]
        ring
      rw [hcal,hi]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (le_of_lt hs0) (sub_nonpos.mpr hzq),
        mul_pos hs0 (mul_pos (by linarith : 0 < 2-s) hnorm)]
    · have hi' : q i (move 0) < F z := by
        simpa [move] using lt_of_le_of_ne (hle i) hi
      exact mem_nhdsWithin_of_mem_nhds ((hc i).comp hcont |>.continuousAt.preimage_mem_nhds (Iio_mem_nhds hi'))
  have all : ∀ᶠ s in nhdsWithin (0:ℝ) (Ioi 0), ∀ i, q i (move s) < F z :=
    Filter.eventually_all.mpr heach
  have pack : ∀ᶠ s in nhdsWithin (0:ℝ) (Set.Ioi 0), s ∈ Set.Ioi 0 ∧ s ∈ Set.Iio 1 ∧
      ∀ i, q i (move s) < F z := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num)),all] with s hs hl h
    exact ⟨hs,hl,h⟩
  obtain ⟨s,hs,hslt,hall⟩ := pack.exists
  have hs0 : (0:ℝ) < s := hs
  have hs1 : s < (1:ℝ) := hslt
  have hmK : move s ∈ K := by
    have hconv := (convex_convexHull ℝ (Set.range v)) hz (hHK hp)
      (by linarith : 0 ≤ 1-s) (le_of_lt hs0) (by ring : 1-s+s=1)
    convert hconv using 1
    dsimp [move]
    module
  obtain ⟨i,_,he⟩ := Finset.exists_mem_eq_sup' (univ_nonempty : (univ : Finset I).Nonempty) (fun i => q i (move s))
  exact (not_lt_of_ge (hmin hmK)) (he.trans_lt (hall i))


theorem finite_one_point_extension
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (u : I → V) (v : I → E) (x : V) (L : ℝ) (hL : 0 ≤ L)
    (hlip : ∀ i j, ‖v i-v j‖ ≤ L*‖u i-u j‖) :
    ∃ y : E, ∀ i, ‖y-v i‖ ≤ L*‖x-u i‖ := by
  classical
  cases isEmpty_or_nonempty I with
  | inl hi => exact ⟨0,fun i => isEmptyElim i⟩
  | inr hi =>
    obtain ⟨z,t,hz,hle⟩ := exists_barycentric_minimax v (fun i => L^2*‖u i-x‖^2)
    rw [mem_convexHull_iff_exists_fintype] at hz
    obtain ⟨κ,hκ,w,p,hn,hw,hps,hwp⟩ := hz
    letI := hκ
    choose j hj hp using hps
    have he : (∑ i,w i * (‖p i-z‖^2 - L^2 * ‖u (j i)-x‖^2)) = t := by
      have hterm (i : κ) : ‖p i-z‖^2-L^2*‖u (j i)-x‖^2 = t := by
        rw [← hp i,norm_sub_rev]
        exact hj i
      simp_rw [hterm]
      rw [← Finset.sum_mul,hw,one_mul]
    have hvar := variance_decomp w p z hw
    rw [hwp,sub_self,norm_zero] at hvar
    norm_num at hvar
    have hvarx := variance_decomp w (u ∘ j) x hw
    have hpair : (∑ i, ∑ l, w i*w l*‖p i-p l‖^2) ≤
        L^2 * (∑ i,∑ l,w i*w l*‖u (j i)-u (j l)‖^2) := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro l _
      have hh : ‖p i-p l‖^2 ≤ L^2*‖u (j i)-u (j l)‖^2 := by
        rw [← hp i,← hp l,← mul_pow]
        gcongr
        exact hlip (j i) (j l)
      calc
        _ ≤ (w i*w l)*(L^2*‖u (j i)-u (j l)‖^2) :=
          mul_le_mul_of_nonneg_left hh (mul_nonneg (hn i) (hn l))
        _ = _ := by ring
    have htn : t ≤ 0 := by
      simp only [mul_sub,Finset.sum_sub_distrib,Function.comp_apply] at he hvarx
      have heq : (∑ i,w i*(L^2*‖u (j i)-x‖^2)) =
          L^2*(∑ i,w i*‖u (j i)-x‖^2) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [heq,hvar,hvarx] at he
      nlinarith [mul_nonneg (sq_nonneg L) (sq_nonneg ‖(∑ j_1,w j_1 • u (j j_1))-x‖)]
    refine ⟨z,fun i => ?_⟩
    have hsq := (hle i).trans htn
    rw [norm_sub_rev x]
    rw [← mul_pow] at hsq
    nlinarith [norm_nonneg (z-v i), mul_nonneg hL (norm_nonneg (u i-x))]

section Global
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [ProperSpace E]

def ContractiveGraph (G : Set (V × E)) (L : ℝ) : Prop :=
  ∀ p ∈ G, ∀ q ∈ G, ‖p.2-q.2‖ ≤ L * ‖p.1-q.1‖

theorem graph_one_point (G : Set (V × E)) (L : ℝ) (hL : 0 ≤ L)
    (hG : ContractiveGraph G L) (x : V) :
    ∃ y : E, ∀ p ∈ G, ‖y-p.2‖ ≤ L*‖x-p.1‖ := by
  classical
  by_cases hne : G.Nonempty
  · obtain ⟨p₀,h₀⟩ := hne
    let B (s : Finset G) : Set E :=
      closedBall p₀.2 (L * ‖x-p₀.1‖) ∩ ⋂ p : {p // p ∈ s},
        closedBall p.val.val.2 (L * ‖x-p.val.val.1‖)
    have bd : Directed (· ⊇ ·) B := by
      intro s t
      refine ⟨s∪t, ?_, ?_⟩ <;> intro y hy <;> refine ⟨hy.1, mem_iInter.mpr (fun p => ?_)⟩
      · exact (mem_iInter.mp hy.2) ⟨p.val,Finset.mem_union_left _ p.property⟩
      · exact (mem_iInter.mp hy.2) ⟨p.val,Finset.mem_union_right _ p.property⟩
    have bcl (s : Finset G) : IsClosed (B s) := isClosed_closedBall.inter (isClosed_iInter (fun _ => isClosed_closedBall))
    have bc (s : Finset G) : IsCompact (B s) :=
      (isCompact_closedBall _ _).inter_right (isClosed_iInter (fun _ => isClosed_closedBall))
    have bn (s : Finset G) : (B s).Nonempty := by
      let q : Option {p : G // p ∈ s} → V × E := fun o => o.elim p₀ (fun p => p.val.val)
      have hq (i : Option {p : G // p ∈ s}) : q i ∈ G := by
        cases i with | none => exact h₀ | some p => exact p.val.property
      obtain ⟨y,hy⟩ := finite_one_point_extension (fun i => (q i).1) (fun i => (q i).2)
        x L hL (fun i j => hG _ (hq i) _ (hq j))
      refine ⟨y, ?_, ?_⟩
      · simpa [Metric.mem_closedBall,dist_eq_norm,q] using hy none
      · apply mem_iInter.mpr
        intro p
        simpa [Metric.mem_closedBall,dist_eq_norm,q] using hy (some p)
    obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed B bd bn bc bcl
    refine ⟨y,fun p hp => ?_⟩
    have h := ((mem_iInter.mp hy) ({⟨p,hp⟩} : Finset G)).2
    have hh := mem_iInter.mp h ⟨⟨p,hp⟩,Finset.mem_singleton_self _⟩
    simpa [Metric.mem_closedBall,dist_eq_norm] using hh
  · exact ⟨0,fun p hp => False.elim (hne ⟨p,hp⟩)⟩

theorem kirszbraun_on_hilbert_proper (s : Set V) (f : V → E) (L : NNReal)
    (hf : LipschitzOnWith L f s) :
    ∃ g : V → E, LipschitzWith L g ∧ Set.EqOn g f s := by
  classical
  let A := { p : V × E | p.1 ∈ s ∧ f p.1 = p.2 }
  let P := { G : Set (V × E) | A ⊆ G ∧ ContractiveGraph G L }
  have hA : A ∈ P := by
    refine ⟨Set.Subset.rfl,?_⟩
    intro p hp q hq
    rw [← hp.2,← hq.2,← dist_eq_norm,← dist_eq_norm]
    exact hf.dist_le_mul p.1 hp.1 q.1 hq.1
  have hub : ∀ c ⊆ P, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ P, ∀ g ∈ c, g ⊆ ub := by
    intro c hc hchain hcn
    refine ⟨⋃₀ c, ⟨?_,?_⟩, fun _ h => Set.subset_sUnion_of_mem h⟩
    · obtain ⟨g,hg⟩ := hcn
      exact (hc hg).1.trans (Set.subset_sUnion_of_mem hg)
    · intro p hp q hq
      obtain ⟨G,hG,hp⟩ := Set.mem_sUnion.mp hp
      obtain ⟨H,hH,hq⟩ := Set.mem_sUnion.mp hq
      rcases hchain.total hG hH with h | h
      · exact (hc hH).2 p (h hp) q hq
      · exact (hc hG).2 p hp q (h hq)

  obtain ⟨G,hAG,hmax⟩ := zorn_subset_nonempty P hub A hA
  have hG := hmax.prop.2
  have hall (x : V) : ∃ y : E, (x,y) ∈ G := by
    obtain ⟨y,hy⟩ := graph_one_point G L (show 0 ≤ (L:ℝ) from L.2) hG x
    have hins : insert (x,y) G ∈ P := by
      refine ⟨fun p hp => Or.inr (hAG hp),?_⟩
      intro p hp q hq
      rcases hp with rfl | hp <;> rcases hq with rfl | hq
      · simp
      · exact hy q hq
      · simpa [norm_sub_rev p.2 y,norm_sub_rev p.1 x] using hy p hp
      · exact hG p hp q hq
    have hback := hmax.le_of_ge hins (Set.subset_insert _ _)
    exact ⟨y, hback (Set.mem_insert _ _)⟩
  choose g hg using hall
  refine ⟨g,LipschitzWith.of_dist_le_mul (fun p q => ?_),fun p hp => ?_⟩
  · simpa only [dist_eq_norm] using hG (p,g p) (hg p) (q,g q) (hg q)
  · have hp' : (p,f p) ∈ G := hAG ⟨hp,rfl⟩
    have hh := hG (p,g p) (hg p) (p,f p) hp'
    change ‖g p - f p‖ ≤ (L:ℝ) * ‖p-p‖ at hh
    simp only [sub_self,norm_zero,mul_zero] at hh
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))


end Global
#print axioms kirszbraun_on_hilbert_proper
#print axioms variance_decomp
#print axioms exists_barycentric_minimax
#print axioms finite_one_point_extension
end RKClockHistoryExt
open scoped Convolution ContDiff NNReal
open MeasureTheory ContinuousLinearMap Metric Filter
namespace RKClockHistoryExt
variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem smooth_lipschitz_approx (μ : Measure V) [μ.IsAddHaarMeasure] (f : V → E) (L : ℝ≥0) (hf : LipschitzWith L f)
    (ε : ℝ) (hε : 0 < ε) (B : ℝ) (hB : ∀ x, ‖f x‖ ≤ B) :
    ∃ g : V → E, ContDiff ℝ ∞ g ∧ LipschitzWith L g ∧
      (∀ x, dist (g x) (f x) ≤ (L:ℝ)*ε) ∧ (∀ x, ‖g x‖ ≤ B) := by
  let φ : ContDiffBump (0 : V) := ⟨ε/2,ε,half_pos hε,half_lt_self hε⟩
  let g : V → E := φ.normed μ ⋆[lsmul ℝ ℝ, μ] f
  have hcont := hf.continuous
  have hloc : LocallyIntegrable f μ := hcont.locallyIntegrable
  have hcs : ContDiff ℝ ∞ (φ.normed μ) := φ.contDiff_normed
  have hi (x : V) : Integrable (fun t => φ.normed μ t • f (x-t)) μ :=
    (hcs.continuous.smul (hcont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      φ.hasCompactSupport_normed.smul_right
  have hg (x : V) : g x = ∫ t, φ.normed μ t • f (x-t) ∂μ := rfl
  refine ⟨g,φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hloc,?_ ,?_, ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,hg,hg,← integral_sub (hi x) (hi y)]
    calc
      _ ≤ ∫ t, φ.normed μ t * ((L:ℝ)*dist x y) ∂μ := by
        apply norm_integral_le_of_norm_le (φ.integrable_normed.mul_const _)
        apply Eventually.of_forall
        intro t
        rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (φ.nonneg_normed t)]
        apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed t)
        rw [← dist_eq_norm,← dist_sub_right x y t]
        exact hf.dist_le_mul _ _
      _ = _ := by rw [integral_mul_const,φ.integral_normed,one_mul]
  · intro x
    apply φ.dist_normed_convolution_le hcont.aestronglyMeasurable
    intro y hy
    exact (hf.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (le_of_lt hy) L.2)
  · intro x
    rw [hg]
    calc
      _ ≤ ∫ t, φ.normed μ t * B ∂μ := by
        apply norm_integral_le_of_norm_le (φ.integrable_normed.mul_const _)
        apply Eventually.of_forall
        intro t
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (φ.nonneg_normed t)]
        exact mul_le_mul_of_nonneg_left (hB _) (φ.nonneg_normed t)
      _ = _ := by rw [integral_mul_const,φ.integral_normed,one_mul]
#print axioms smooth_lipschitz_approx
end RKClockHistoryExt
open scoped InnerProductSpace NNReal
open Set Metric
namespace RKClockHistoryExt
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

theorem exists_bounded_nonexpansive_retraction (R : ℝ) (hR : 0 ≤ R) :
    ∃ p : E → E, LipschitzWith 1 p ∧ (∀ x, ‖p x‖ ≤ R) ∧
      ∀ x : E, ‖x‖ ≤ R → p x = x := by
  let K : Set E := closedBall 0 R
  have hK : Convex ℝ K := convex_closedBall _ _
  have hKn : K.Nonempty := ⟨0, mem_closedBall_self hR⟩
  have hKc : IsComplete K := (isCompact_closedBall _ _).isComplete
  have H (x : E) : ∃ y ∈ K, ‖x-y‖ = ⨅ w : K, ‖x-(w:E)‖ :=
    exists_norm_eq_iInf_of_complete_convex hKn hKc hK x
  choose p hp hpi using H
  have hf (x : E) := (norm_eq_iInf_iff_real_inner_le_zero hK (hp x)).mp (hpi x)
  refine ⟨p, ?_, fun x => ?_, fun x hx => ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [NNReal.coe_one,one_mul,dist_eq_norm]
    let d := p x-p y
    have hx := hf x (p y) (hp y)
    have hy := hf y (p x) (hp x)
    have h₁ : 0 ≤ ⟪x-p x,d⟫_ℝ := by
      rw [show p y-p x = -d by dsimp [d]; abel,inner_neg_right] at hx
      linarith
    have h₂ : ⟪y-p y,d⟫_ℝ ≤ 0 := hy
    have hsum : ⟪x-y,d⟫_ℝ = ⟪x-p x,d⟫_ℝ - ⟪y-p y,d⟫_ℝ+‖d‖^2 := by
      rw [show x-y = (x-p x)-(y-p y)+d by dsimp [d]; abel,inner_add_left, inner_sub_left,
        real_inner_self_eq_norm_sq]
    have hc : ⟪x-y,d⟫_ℝ ≤ ‖x-y‖*‖d‖ := real_inner_le_norm _ _
    change ‖d‖ ≤ ‖x-y‖
    by_cases hz : d=0
    · simp [hz]
    · have hn : 0 < ‖d‖ := norm_pos_iff.mpr hz
      have hs : ‖d‖*‖d‖ ≤ ‖x-y‖*‖d‖ := by nlinarith
      exact le_of_mul_le_mul_right hs hn
  · simpa [K,mem_closedBall,dist_eq_norm] using hp x
  · have hh : x ∈ K := by simpa [K,mem_closedBall,dist_eq_norm] using hx
    have hz := hf x x hh
    rw [real_inner_self_eq_norm_sq] at hz
    have : ‖x-p x‖ = 0 := by nlinarith [norm_nonneg (x-p x)]
    exact (sub_eq_zero.mp (norm_eq_zero.mp this)).symm
#print axioms exists_bounded_nonexpansive_retraction
end RKClockHistoryExt
open scoped InnerProductSpace ContDiff NNReal Topology
open Set Metric ContinuousLinearMap
namespace RKClockHistoryExt
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem compact_contDiff_lipschitz (f : E → F) (hf : ContDiff ℝ ∞ f)
    (hk : HasCompactSupport f) : ∃ K : ℝ≥0, LipschitzWith K f := by
  have hd : Continuous (fun x => ‖fderiv ℝ f x‖₊) :=
    (hf.continuous_fderiv (by simp)).nnnorm
  obtain ⟨K,hK⟩ := ((show IsCompact (tsupport f) from hk).image hd).bddAbove
  refine ⟨K,lipschitzWith_of_nnnorm_fderiv_le (hf.differentiable (by simp)) (fun x => ?_)⟩
  by_cases hx : x ∈ tsupport f
  · exact hK ⟨x,hx,rfl⟩
  · rw [fderiv_of_notMem_tsupport ℝ hx,nnnorm_zero]
    exact zero_le _

section Radial
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
noncomputable section

def sampleProjection (u : H) (x : H) : H →L[ℝ] H :=
  let φ : ContDiffBump u := ⟨1/4,1/2,by norm_num,by norm_num⟩
  let ψ : ContDiffBump (0:H) := ⟨1/8,1/4,by norm_num,by norm_num⟩
  φ x • (ContinuousLinearMap.id ℝ H -
    (‖x‖^2 + ψ x)⁻¹ • ((innerSL ℝ x).smulRight x))

theorem sampleProjection_structure (u : H) (hu : ‖u‖ = 1) :
    ContDiff ℝ ∞ (sampleProjection u) ∧ HasCompactSupport (sampleProjection u) ∧
      (∀ x, ‖sampleProjection u x‖ ≤ 1) ∧
      (∀ x q, ⟪x,sampleProjection u x q⟫_ℝ = 0) ∧
      (∀ x, dist x u ≤ 1/4 → ∀ q,
        sampleProjection u x q = q-(⟪x,q⟫_ℝ/‖x‖^2) • x) := by
  let φ : ContDiffBump u := ⟨1/4,1/2,by norm_num,by norm_num⟩
  let ψ : ContDiffBump (0:H) := ⟨1/8,1/4,by norm_num,by norm_num⟩
  let d (x : H) := ‖x‖^2 + ψ x
  have hd (x : H) : 0 < d x := by
    by_cases hx : x = 0
    · subst x
      have he := ψ.one_of_mem_closedBall (mem_closedBall_self (le_of_lt ψ.rIn_pos))
      simp [d,he]
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (ne_of_gt (norm_pos_iff.mpr hx))) ψ.nonneg
  have hf (x : H) : sampleProjection u x = φ x • (ContinuousLinearMap.id ℝ H -
      (d x)⁻¹ • ((innerSL ℝ x).smulRight x)) := rfl
  have hψ (x : H) (hh : dist x u < 1/2) : ψ x = 0 := by
    apply ψ.zero_of_le_dist
    have hc := dist_triangle u x (0:H)
    rw [dist_zero_right,hu,dist_comm u x] at hc
    change (1:ℝ)/4 ≤ dist x 0
    linarith
  have hφ (x : H) (hh : ¬dist x u < 1/2) : φ x = 0 :=
    φ.zero_of_le_dist (le_of_not_gt hh)
  have ha (x : H) (hh : dist x u < 1/2) (q : H) :
      sampleProjection u x q = φ x • (q-(⟪x,q⟫_ℝ/‖x‖^2) • x) := by
    rw [hf]
    simp [d,hψ x hh,div_eq_inv_mul,smul_smul]
  have horth (x q : H) (hx : x≠0) :
      ⟪x,q - (⟪x,q⟫_ℝ/‖x‖^2) • x⟫_ℝ = 0 := by
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp [ne_of_gt (norm_pos_iff.mpr hx)]
    ring
  have hxnonzero (x : H) (hh : dist x u < 1/2) : x≠0 := by
    rintro rfl
    norm_num [dist_comm (0:H) u,hu] at hh
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hdC : ContDiff ℝ ∞ d := (contDiff_norm_sq ℝ).add ψ.contDiff
    have hm : ContDiff ℝ ∞ (fun x : H => (innerSL ℝ x).smulRight x) := by
      change ContDiff ℝ ∞ (fun x : H => smulRightL ℝ H H (innerSL ℝ x) x)
      exact (smulRightL ℝ H H).isBoundedBilinearMap.contDiff.comp
        (((innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).contDiff).prodMk contDiff_id)
    have he : sampleProjection u = (fun x => φ x • (ContinuousLinearMap.id ℝ H -
      (d x)⁻¹ • ((innerSL ℝ x).smulRight x))) := funext hf
    rw [he]
    exact φ.contDiff.smul (contDiff_const.sub ((hdC.inv (fun x => ne_of_gt (hd x))).smul hm))
  · have he : sampleProjection u = (fun x => φ x • (ContinuousLinearMap.id ℝ H -
      (d x)⁻¹ • ((innerSL ℝ x).smulRight x))) := funext hf
    rw [he]
    exact φ.hasCompactSupport.smul_right
  · intro x
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro q
    by_cases hh : dist x u < 1/2
    · rw [ha x hh q,norm_smul, Real.norm_eq_abs, abs_of_nonneg φ.nonneg,one_mul]
      have hde := horth x q (hxnonzero x hh)
      let w := q-(⟪x,q⟫_ℝ/‖x‖^2) • x
      have hdec : q = w + (⟪x,q⟫_ℝ/‖x‖^2) • x := by simp [w]
      have ho : ⟪w,(⟪x,q⟫_ℝ/‖x‖^2) • x⟫_ℝ = 0 := by
        rw [real_inner_smul_right,real_inner_comm x w]
        exact mul_eq_zero.mpr (Or.inr hde)
      have hsq : ‖q‖^2 = ‖w‖^2 + ‖(⟪x,q⟫_ℝ/‖x‖^2) • x‖^2 := by
        conv_lhs => rw [hdec]
        rw [norm_add_sq_real,ho]; ring
      have hle : ‖w‖ ≤ ‖q‖ := by nlinarith [norm_nonneg w,norm_nonneg q]
      exact (mul_le_mul_of_nonneg_right φ.le_one (norm_nonneg w)).trans (by simpa using hle)
    · rw [hf,hφ x hh,zero_smul]; simp
  · intro x q
    by_cases hh : dist x u < 1/2
    · rw [ha x hh q,real_inner_smul_right,horth x q (hxnonzero x hh),mul_zero]
    · rw [hf,hφ x hh,zero_smul]; simp
  · intro x hx q
    rw [ha x (by linarith : dist x u < 1/2) q,
      φ.one_of_mem_closedBall hx,one_smul]

#print axioms compact_contDiff_lipschitz
#print axioms sampleProjection_structure
end
end Radial
end RKClockHistoryExt
open scoped BigOperators InnerProductSpace ContDiff NNReal Topology
open Set Metric
namespace RKClockHistoryExt
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
noncomputable section

theorem radial_bump_lipschitz (χ : H → ℝ) (C R : ℝ) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (h0 : ∀ x, 0 ≤ χ x) (h1 : ∀ x, χ x ≤ 1)
    (hs : ∀ x, χ x ≠ 0 → ‖x‖ ≤ R)
    (hlip : ∀ x y, |χ x-χ y| ≤ C*‖x-y‖) (x y : H) :
    ‖χ x • x-χ y • y‖ ≤ (1+R*C)*‖x-y‖ := by
  have help (a b : H) (ha : χ a ≠ 0) :
      ‖χ a • a-χ b • b‖ ≤ (1+R*C)*‖a-b‖ := by
    calc
      _ = ‖(χ a-χ b) • a + χ b • (a-b)‖ := by
        congr 1
        rw [sub_smul,smul_sub]
        abel
      _ ≤ ‖(χ a-χ b) • a‖ + ‖χ b • (a-b)‖ := norm_add_le _ _
      _ = |χ a-χ b| *‖a‖ + χ b * ‖a-b‖ := by
        rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (h0 b)]
      _ ≤ C*‖a-b‖*R + 1*‖a-b‖ := add_le_add
        (mul_le_mul (hlip a b) (hs a ha) (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)))
        (mul_le_mul_of_nonneg_right (h1 b) (norm_nonneg _))
      _ = _ := by ring
  by_cases hx : χ x = 0
  · by_cases hy : χ y = 0
    · simp [hx,hy]
      positivity
    · simpa only [norm_sub_rev (χ y • y) (χ x • x), norm_sub_rev y x] using help y x hy
  · exact help x y hx

def bumpAtScale (ψ : ContDiffBump (0 : H)) (r : ℝ) (p x : H) :=
  ψ (r⁻¹ • (x-p))

theorem scaled_radial_data
    {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → H) (a : I → ℝ) (ha : ∀ i, 0 ≤ a i)
    (ψ : ContDiffBump (0 : H)) (hOut : ψ.rOut = 1)
    (K : ℝ≥0) (hψ : LipschitzWith K ψ)
    (r R : ℝ) (hr : 0 < r) (hR : 0 ≤ R)
    (hball : ∀ i, ‖p i‖+r ≤ R)
    (hsep : ∀ i j, i ≠ j → r ≤ dist (p i) (p j)) :
    ∃ b : H → H, ContDiff ℝ ∞ b ∧ (∀ x, ⟪x,b x⟫_ℝ ≤ 0) ∧
      (∀ i, b (p i) = -(a i • p i)) ∧
      ∀ x y, ‖b x-b y‖ ≤ ((∑ i,a i)*(1+R*(K:ℝ)/r))*‖x-y‖ := by
  let χ (i : I) := bumpAtScale ψ r (p i)
  have h0 (i : I) (x : H) : 0 ≤ χ i x := ψ.nonneg
  have h1 (i : I) (x : H) : χ i x ≤ 1 := ψ.le_one
  have hC : 0 ≤ (K:ℝ)/r := div_nonneg K.2 (le_of_lt hr)
  have hb (i : I) (x : H) (hx : χ i x ≠ 0) : ‖x‖ ≤ R := by
    have he : ‖r⁻¹ • (x-p i)‖ < 1 := by
      have hsu : r⁻¹ • (x-p i) ∈ Function.support ψ := hx
      rwa [ψ.support_eq,hOut,mem_ball,dist_zero_right] at hsu
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)] at he
    have hn : ‖x-p i‖ < r := by
      rw [← div_eq_inv_mul,div_lt_iff₀ hr,one_mul] at he
      exact he
    have ht := norm_add_le (x-p i) (p i)
    rw [sub_add_cancel] at ht
    linarith [hball i]
  have hl (i : I) (x y : H) : |χ i x-χ i y| ≤ (K:ℝ)/r*‖x-y‖ := by
    have hh := hψ.dist_le_mul (r⁻¹ • (x-p i)) (r⁻¹ • (y-p i))
    change |χ i x-χ i y| ≤ _ 
    rw [Real.dist_eq,dist_eq_norm,← smul_sub,sub_sub_sub_cancel_right,norm_smul,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)] at hh
    calc
      _ ≤ (K:ℝ)*(r⁻¹*‖x-y‖) := hh
      _ = _ := by ring
  let b (x : H) := -(∑ i, (a i * χ i x) • x)
  refine ⟨b,?_, ?_, ?_, ?_⟩
  · have hs (i : I) : ContDiff ℝ ∞ (χ i) :=
      ψ.contDiff.comp (contDiff_const.smul (contDiff_id.sub contDiff_const))
    exact (ContDiff.sum (fun i (_ : i ∈ Finset.univ) =>
      (contDiff_const.mul (hs i)).smul contDiff_id)).neg
  · intro x
    dsimp [b]
    rw [inner_neg_right,inner_sum,neg_nonpos]
    apply Finset.sum_nonneg
    intro i _
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
    exact mul_nonneg (mul_nonneg (ha i) (h0 i x)) (sq_nonneg _)
  · intro i
    dsimp [b]
    congr 1
    rw [Finset.sum_eq_single i]
    · have hh : χ i (p i) = 1 := by
        dsimp [χ,bumpAtScale]
        rw [sub_self,smul_zero]
        exact ψ.one_of_mem_closedBall (mem_closedBall_self (le_of_lt ψ.rIn_pos))
      simp [hh]
    · intro j _ hji
      have hh : χ j (p i) = 0 := by
        apply ψ.zero_of_le_dist
        rw [hOut,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
          ← div_eq_inv_mul,le_div_iff₀ hr,one_mul,← dist_eq_norm]
        exact hsep i j hji.symm
      simp [hh]
    · simp
  · intro x y
    have he : b x-b y = -(∑ i, a i • (χ i x • x-χ i y • y)) := by
      dsimp [b]
      simp_rw [smul_sub,Finset.sum_sub_distrib,← mul_smul]
      abel
    rw [he,norm_neg]
    calc
      _ ≤ ∑ i, ‖a i • (χ i x • x - χ i y • y)‖ := norm_sum_le _ _
      _ ≤ ∑ i, a i*((1+R*((K:ℝ)/r))*‖x-y‖) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (ha i)]
        exact mul_le_mul_of_nonneg_left (radial_bump_lipschitz _ _ _ hC hR (h0 i) (h1 i) (hb i) (hl i) x y) (ha i)
      _ = _ := by rw [← Finset.sum_mul]; ring
#print axioms scaled_radial_data
end
end RKClockHistoryExt
open scoped BigOperators InnerProductSpace ContDiff NNReal
open Set Metric MeasureTheory
namespace RKClockHistoryExt
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]
noncomputable section

theorem smooth_semibounded_slice
    {I : Type*} [Fintype I] [DecidableEq I]
    (μ : Measure H) [μ.IsAddHaarMeasure]
    (u : H) (hu : ‖u‖=1) (C : ℝ≥0) (hC : LipschitzWith C (sampleProjection u))
    (p q : I → H) (L : ℝ≥0) (B r R ε : ℝ) (hB : 0 ≤ B)
    (hr : 0 < r) (hR : 0 ≤ R) (hε : 0 < ε)
    (hnear : ∀ i, dist (p i) u ≤ 1/4) (hball : ∀ i, ‖p i‖+r ≤ R)
    (hsep : ∀ i j, i ≠ j → r ≤ dist (p i) (p j))
    (hqnorm : ∀ i, ‖q i‖ ≤ B) (hsem : ∀ i, ⟪p i,q i⟫_ℝ ≤ 0)
    (hpair : ∀ i j, dist (q i) (q j) ≤ (L:ℝ)*dist (p i) (p j))
    (ψ : ContDiffBump (0:H)) (hOut : ψ.rOut=1) (K : ℝ≥0) (hψ : LipschitzWith K ψ) :
    ∃ g : H → H, ContDiff ℝ ∞ g ∧
      (∀ x, ⟪x,g x⟫_ℝ ≤ 0) ∧ (∀ i, ‖g (p i)-q i‖ ≤ (L:ℝ)*ε) ∧
      ∀ x y, ‖g x-g y‖ ≤
        ((L:ℝ)+(C:ℝ)*B + (∑ i, -⟪p i,q i⟫_ℝ/‖p i‖^2)*(1+R*(K:ℝ)/r))*‖x-y‖ := by
  classical
  let T := sampleProjection u
  obtain ⟨hTc,_,hTnorm,hTorth,hTsample⟩ := sampleProjection_structure u hu
  have hp : Function.Injective p := by
    intro i j hij
    by_contra hn
    have hh := hsep i j hn
    rw [hij, dist_self] at hh
    linarith
  let s := Set.range p
  let f (x : H) := if h : x ∈ s then q (Classical.choose h) else 0
  have hfi (i : I) : f (p i) = q i := by
    have hm : p i ∈ s := mem_range_self _
    change (if h : p i ∈ s then q (Classical.choose h) else 0) = q i
    rw [dif_pos hm]
    congr 1
    exact hp (Classical.choose_spec hm)
  have fL : LipschitzOnWith L f s :=
    LipschitzOnWith.of_dist_le_mul (fun x hx y hy => by
      obtain ⟨i,rfl⟩ := hx
      obtain ⟨j,rfl⟩ := hy
      simpa only [hfi] using hpair i j)
  obtain ⟨v,hv,hve⟩ := kirszbraun_on_hilbert_proper s f L fL
  obtain ⟨cl,hcl, hclnorm, hcle⟩ := exists_bounded_nonexpansive_retraction (E:=H) B hB
  let w := cl ∘ v
  have hw : LipschitzWith L w := by simpa [w,one_mul] using hcl.comp hv
  have hwi (i : I) : w (p i) = q i := by
    have hvi := hve (mem_range_self i)
    rw [hfi] at hvi
    simp [w,hvi,hcle _ (hqnorm i)]
  obtain ⟨a,has,hal,hae,han⟩ := smooth_lipschitz_approx μ w L hw ε hε B (fun x => hclnorm _)
  let d (i : I) := -⟪p i,q i⟫_ℝ/‖p i‖^2
  have hdn (i : I) : 0 ≤ d i := div_nonneg (neg_nonneg.mpr (hsem i)) (sq_nonneg _)
  obtain ⟨b,hbs,hbo,hbe,hbl⟩ :=
    scaled_radial_data p d hdn ψ hOut K hψ r R hr hR hball hsep
  let g (x : H) := T x (a x) + b x
  refine ⟨g,hTc.clm_apply has |>.add hbs,?_,?_,?_⟩
  · intro x
    simp only [g,inner_add_right,T,hTorth,zero_add]
    exact hbo x
  · intro i
    have heq : T (p i) (q i) + b (p i) = q i := by
      rw [hTsample _ (hnear i),hbe i]
      simp only [d,neg_div,neg_smul]
      abel
    have hde : g (p i)-q i = T (p i) (a (p i)-q i) := by
      rw [map_sub]
      calc
        _ = T (p i) (a (p i)) + b (p i) - (T (p i) (q i) + b (p i)) := by rw [heq]
        _ = _ := by abel
    have he := hae (p i)
    rw [hwi i,dist_eq_norm] at he
    rw [hde]
    exact ((T (p i)).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right (hTnorm _) (norm_nonneg _)).trans (by simpa using he))
  · intro x y
    have hh : g x-g y = T x (a x-a y) + (T x-T y) (a y) + (b x-b y) := by
      dsimp [g]
      simp only [map_sub,ContinuousLinearMap.sub_apply]
      abel
    have e₁ : ‖T x (a x-a y)‖ ≤ (L:ℝ)*‖x-y‖ := by
      refine ((T x).le_opNorm _).trans ((mul_le_mul_of_nonneg_right (hTnorm x) (norm_nonneg _)).trans ?_)
      simpa [dist_eq_norm] using hal.dist_le_mul x y
    have e₂ : ‖(T x-T y) (a y)‖ ≤ (C:ℝ)*B*‖x-y‖ := by
      have ht : ‖T x-T y‖ ≤ (C:ℝ)*‖x-y‖ := by simpa [T,dist_eq_norm] using hC.dist_le_mul x y
      exact ((T x-T y).le_opNorm _).trans
        ((mul_le_mul ht (han y) (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring)))
    rw [hh]
    calc
      _ ≤ ‖T x (a x-a y)‖ + ‖(T x-T y) (a y)‖ + ‖b x-b y‖ :=
        (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
      _ ≤ _ := by nlinarith [hbl x y]
#print axioms smooth_semibounded_slice
end
end RKClockHistoryExt
open scoped BigOperators InnerProductSpace ContDiff
open Set Metric
namespace RKClockHistoryExt
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem exists_separation_radius {I X : Type*} [Fintype I] [MetricSpace X]
    (p : I → X) (hp : Function.Injective p) :
    ∃ r : ℝ, 0 < r ∧ ∀ i j, i ≠ j → 2*r ≤ dist (p i) (p j) := by
  classical
  let S : Finset ℝ := ((Finset.univ : Finset (I×I)).filter (fun e => e.1≠e.2)).image
    (fun e => dist (p e.1) (p e.2))
  by_cases hs : S.Nonempty
  · let m := S.min' hs
    have hm : 0 < m := by
      have hn := S.min'_mem hs
      obtain ⟨e,he,heq⟩ := Finset.mem_image.mp hn
      change 0 < S.min' hs
      rw [← heq]
      exact dist_pos.mpr (hp.ne ((Finset.mem_filter.mp he).2))
    refine ⟨m/2,by positivity,fun i j hij => ?_⟩
    have hi : dist (p i) (p j) ∈ S :=
      Finset.mem_image.mpr ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩,rfl⟩
    linarith [S.min'_le _ hi]
  · refine ⟨1,zero_lt_one,fun i j hij => ?_⟩
    exact (hs ⟨dist (p i) (p j),
      Finset.mem_image.mpr ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩,rfl⟩⟩).elim

theorem smooth_time_gluing {I : Type*} [Fintype I] (τ : I → ℝ) (ht : Function.Injective τ)
    (v : I → H → H) (hv : ∀ i, ContDiff ℝ ∞ (v i))
    (L : ℝ) (hL : 0 ≤ L)
    (hlip : ∀ i x y, ‖v i x - v i y‖ ≤ L*‖x-y‖)
    (hsem : ∀ i x, ⟪x,v i x⟫_ℝ ≤ 0) :
    ∃ f : ℝ × H → H, ContDiff ℝ ∞ f ∧
      (∀ i x, f (τ i,x) = v i x) ∧
      (∀ t x, ⟪x,f (t,x)⟫_ℝ ≤ 0) ∧
      ∀ t x y, ‖f (t,x)-f (t,y)‖ ≤ L*‖x-y‖ := by
  classical
  obtain ⟨r,hr,hsep⟩ := exists_separation_radius τ ht
  let ψ (i : I) : ContDiffBump (τ i) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let f (z : ℝ × H) := ∑ i, ψ i z.1 • v i z.2
  have hh (s : ℝ) (i j : I) (hi : ψ i s ≠ 0) (hj : ψ j s ≠ 0) : i=j := by
    by_contra hn
    have h1 : dist s (τ i) < r := by
      have hh : s ∈ Function.support (ψ i) := hi
      rwa [(ψ i).support_eq,mem_ball] at hh
    have h2 : dist s (τ j) < r := by
      have hh : s ∈ Function.support (ψ j) := hj
      rwa [(ψ j).support_eq,mem_ball] at hh
    have htr := dist_triangle (τ i) s (τ j)
    rw [dist_comm (τ i) s] at htr
    linarith [hsep i j hn]
  refine ⟨f,ContDiff.sum (fun i (_ : i ∈ Finset.univ) =>
    ((ψ i).contDiff.comp contDiff_fst).smul ((hv i).comp contDiff_snd)),?_,?_,?_⟩
  · intro i x
    have hone : ψ i (τ i) = 1 :=
      (ψ i).one_of_mem_closedBall (mem_closedBall_self ((ψ i).rIn_pos.le))
    dsimp [f]
    rw [Finset.sum_eq_single i]
    · simp [hone]
    · intro j _ hji
      have hz : ψ j (τ i) = 0 := not_not.mp fun h =>
        hji (hh _ _ _ h (by rw [hone]; norm_num))
      simp [hz]
    · simp
  · intro t x
    dsimp [f]
    rw [inner_sum]
    apply Finset.sum_nonpos
    intro i _
    rw [real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (ψ i).nonneg (hsem i x)
  · intro t x y
    by_cases h : ∃ i, ψ i t ≠ 0
    · obtain ⟨i,hi⟩ := h
      have hv1 (z : H) : f (t,z) = ψ i t • v i z := by
        apply Finset.sum_eq_single i
        · intro j _ hji
          have hz : ψ j t = 0 := not_not.mp (fun h => hji (hh _ _ _ h hi))
          simp [hz]
        · simp
      rw [hv1 x,hv1 y,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (ψ i).nonneg]
      exact (mul_le_mul_of_nonneg_left (hlip i x y) (ψ i).nonneg).trans
        (by simpa using mul_le_mul_of_nonneg_right (ψ i).le_one (mul_nonneg hL (norm_nonneg _)))
    · have hz (i : I) : ψ i t = 0 := by by_contra hi; exact h ⟨i,hi⟩
      simp [f,hz]
      positivity
#print axioms smooth_time_gluing
end RKClockHistoryExt
open scoped BigOperators InnerProductSpace ContDiff NNReal
open Set Metric MeasureTheory
namespace RKClockHistoryExt
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]
noncomputable section

theorem smooth_semibounded_time_samples
    {I : Type*} [Fintype I] (μ : Measure H) [μ.IsAddHaarMeasure]
    (u : H) (hu : ‖u‖=1) (C : ℝ≥0) (hC : LipschitzWith C (sampleProjection u))
    (τ : I → ℝ) (p q : I → H) (L : ℝ≥0) (B r R ε Λ : ℝ) (hB : 0 ≤ B)
    (hr : 0 < r) (hR : 0 ≤ R) (hε : 0 < ε)
    (hnear : ∀ i, dist (p i) u ≤ 1/4) (hball : ∀ i, ‖p i‖+r ≤ R)
    (hsep : ∀ i j, τ i=τ j → i ≠ j → r ≤ dist (p i) (p j))
    (hqnorm : ∀ i, ‖q i‖ ≤ B) (hsem : ∀ i, ⟪p i,q i⟫_ℝ ≤ 0)
    (hpair : ∀ i j, τ i=τ j → dist (q i) (q j) ≤ (L:ℝ)*dist (p i) (p j))
    (ψ : ContDiffBump (0:H)) (hOut : ψ.rOut=1) (K : ℝ≥0) (hψ : LipschitzWith K ψ)
    (hΛ : (L:ℝ)+(C:ℝ)*B + (∑ i, -⟪p i,q i⟫_ℝ/‖p i‖^2)*(1+R*(K:ℝ)/r) ≤ Λ) :
    ∃ f : ℝ × H → H, ContDiff ℝ ∞ f ∧ (∀ t x, ⟪x,f (t,x)⟫_ℝ ≤ 0) ∧
      (∀ i, ‖f (τ i,p i)-q i‖ ≤ (L:ℝ)*ε) ∧
      ∀ t x y, ‖f (t,x)-f (t,y)‖ ≤ Λ*‖x-y‖ := by
  classical
  let T := Set.range τ
  letI : Fintype T := (Set.finite_range τ).fintype
  let cl (v : T) := {i : I // τ i=(v:ℝ)}
  let D (i : I) := -⟪p i,q i⟫_ℝ/‖p i‖^2
  have Dpos (i : I) : 0 ≤ D i := div_nonneg (neg_nonneg.mpr (hsem i)) (sq_nonneg _)
  have hfactor : 0 ≤ 1+R*(K:ℝ)/r := by positivity
  have hΛ0 : 0 ≤ Λ := (add_nonneg (add_nonneg L.2 (mul_nonneg C.2 hB))
    (mul_nonneg (Finset.sum_nonneg (fun i _ => Dpos i)) hfactor)).trans hΛ
  have each (v : T) : ∃ g : H → H, ContDiff ℝ ∞ g ∧
      (∀ x, ⟪x,g x⟫_ℝ ≤ 0) ∧ (∀ i : cl v, ‖g (p i)-q i‖ ≤ (L:ℝ)*ε) ∧
      ∀ x y, ‖g x-g y‖ ≤ Λ*‖x-y‖ := by
    obtain ⟨g,hgc,hgo,hga,hgl⟩ := smooth_semibounded_slice μ u hu C hC
      (fun i : cl v => p i) (fun i : cl v => q i) L B r R ε hB hr hR hε
      (fun i => hnear i) (fun i => hball i)
      (fun i j hij => hsep i j (i.property.trans j.property.symm) (fun he => hij (Subtype.ext he)))
      (fun i => hqnorm i) (fun i => hsem i)
      (fun i j => hpair i j (i.property.trans j.property.symm)) ψ hOut K hψ
    refine ⟨g,hgc,hgo,hga,fun x y => (hgl x y).trans ?_⟩
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine le_trans ?_ hΛ
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_right _ hfactor
    change (∑ i : {i : I // τ i=(v:ℝ)}, D i) ≤ ∑ i : I,D i
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => τ i=(v:ℝ)) D]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => Dpos i)
  choose v hv hlo hdata hvL using each
  obtain ⟨g,hg,hgmatch,hgo,hgl⟩ := smooth_time_gluing (fun t : T => t.val) Subtype.val_injective v hv Λ hΛ0 hvL hlo
  refine ⟨g,hg,hgo,fun i => ?_,hgl⟩
  let t : T := ⟨τ i,Set.mem_range_self i⟩
  rw [hgmatch t]
  exact hdata t ⟨i,rfl⟩
#print axioms smooth_semibounded_time_samples
end
end RKClockHistoryExt
namespace RKClockHistory
open scoped BigOperators InnerProductSpace
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable section

def sensitivity (A : Tableau n) (h L : ℝ) (i : Fin n) : ℝ :=
  1 + L * |h| * ∑ j : Fin n, if _hj : j.val < i.val then |A.a i j| * sensitivity A h L j else 0
termination_by i.val

theorem sensitivity_nonneg (A : Tableau n) (h L : ℝ) (hL : 0 ≤ L) (i : Fin n) :
    0 ≤ sensitivity A h L i := by
  rw [sensitivity]
  apply add_nonneg zero_le_one
  refine mul_nonneg (mul_nonneg hL (abs_nonneg _)) (Finset.sum_nonneg fun j _ => ?_)
  split_ifs with hj
  · exact mul_nonneg (abs_nonneg _) (sensitivity_nonneg A h L hL j)
  · exact le_rfl
termination_by i.val

theorem sensitivity_full (A : Tableau n) (h L : ℝ) (i : Fin n) :
    sensitivity A h L i = 1 + L * |h| * ∑ j, |A.a i j| * sensitivity A h L j := by
  conv_lhs => rw [sensitivity]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  split_ifs with hj
  · rfl
  · rw [A.explicit i j (Nat.le_of_not_gt hj),abs_zero,zero_mul]

theorem exact_stage_difference (A : Tableau n) (t h : ℝ) (u : E) (f g : ℝ → E → E) (i : Fin n) :
    stage A t h u g i-stage A t h u f i =
      h • ∑ j, A.a i j • (slope A t h u g j-slope A t h u f j) := by
  simp_rw [stage_full,smul_sub,Finset.sum_sub_distrib]
  rw [smul_sub]
  abel

theorem stage_response_norm (A : Tableau n) (t h : ℝ) (u : E) (f g : ℝ → E → E) (i : Fin n) :
    ‖stage A t h u g i-stage A t h u f i‖ ≤
      |h| * ∑ j, |A.a i j| * ‖slope A t h u g j-slope A t h u f j‖ := by
  rw [exact_stage_difference,norm_smul,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simpa only [norm_smul,Real.norm_eq_abs] using
    (norm_sum_le (Finset.univ : Finset (Fin n))
      (fun j => A.a i j • (slope A t h u g j-slope A t h u f j)))

theorem slope_perturbation (A : Tableau n) (t h L ε : ℝ) (u : E) (f g : ℝ → E → E)
    (hL : 0 ≤ L)
    (hlip : ∀ s (x y : E), ‖g s x-g s y‖ ≤ L*‖x-y‖)
    (hsample : ∀ i, ‖g (t+A.c i*h) (stage A t h u f i) - slope A t h u f i‖ ≤ ε)
    (i : Fin n) :
    ‖slope A t h u g i-slope A t h u f i‖ ≤ ε*sensitivity A h L i := by
  let s := t + A.c i*h
  let X := stage A t h u g i
  let Y := stage A t h u f i
  have hrestrict : ‖X-Y‖ ≤ |h| * (∑ j, |A.a i j| * (ε*sensitivity A h L j)) := by
    refine (stage_response_norm A t h u f g i).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j.val < i.val
    · exact mul_le_mul_of_nonneg_left (slope_perturbation A t h L ε u f g hL hlip hsample j) (abs_nonneg _)
    · rw [A.explicit i j (Nat.le_of_not_gt hj),abs_zero,zero_mul,zero_mul]
  calc
    _ = ‖g s X - g s Y + (g s Y - slope A t h u f i)‖ := by
      congr 1
      change g s X - slope A t h u f i = _
      abel
    _ ≤ ‖g s X - g s Y‖ + ‖g s Y - slope A t h u f i‖ := norm_add_le _ _
    _ ≤ L*‖X-Y‖ + ε := add_le_add (hlip s X Y) (hsample i)
    _ ≤ L*(|h| *(∑ j, |A.a i j| *(ε*sensitivity A h L j))) + ε :=
      add_le_add_right (mul_le_mul_of_nonneg_left hrestrict hL) _
    _ = _ := by
      rw [sensitivity_full]
      have he : (∑ j, |A.a i j| *(ε*sensitivity A h L j)) =
          ε * ∑ j, |A.a i j| *sensitivity A h L j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [he]
      ring
termination_by i.val

theorem step_perturbation (A : Tableau n) (t h L ε : ℝ) (u : E) (f g : ℝ → E → E)
    (hL : 0 ≤ L)
    (hlip : ∀ s (x y : E), ‖g s x-g s y‖ ≤ L*‖x-y‖)
    (hsample : ∀ i, ‖g (t+A.c i*h) (stage A t h u f i) - slope A t h u f i‖ ≤ ε) :
    ‖step A t h u g-step A t h u f‖ ≤ ε * (|h| * ∑ i, |A.b i| *sensitivity A h L i) := by
  have he : step A t h u g-step A t h u f =
      h • ∑ i, A.b i • (slope A t h u g i-slope A t h u f i) := by
    simp_rw [step,smul_sub,Finset.sum_sub_distrib]
    rw [smul_sub]
    abel
  rw [he,norm_smul,Real.norm_eq_abs]
  calc
    _ ≤ |h| * ∑ i,|A.b i| *‖slope A t h u g i-slope A t h u f i‖ := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      simpa only [norm_smul,Real.norm_eq_abs] using (norm_sum_le Finset.univ
        (fun i => A.b i • (slope A t h u g i-slope A t h u f i)))
    _ ≤ |h| * ∑ i, |A.b i| *(ε*sensitivity A h L i) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (slope_perturbation A t h L ε u f g hL hlip hsample i) (abs_nonneg _)
    _ = _ := by
      have he : (∑ i, |A.b i| *(ε*sensitivity A h L i)) =
          ε * ∑ i, |A.b i| *sensitivity A h L i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [he]
      ring

theorem strict_growth_robust (A : Tableau n) (t h L : ℝ) (u : E) (f : ℝ → E → E)
    (hL : 0 ≤ L) (hgrowth : ‖u‖ < ‖step A t h u f‖) :
    ∃ ε > 0, ∀ (g : ℝ → E → E),
      (∀ s (x y : E), ‖g s x-g s y‖ ≤ L*‖x-y‖) →
      (∀ i, ‖g (t+A.c i*h) (stage A t h u f i) - slope A t h u f i‖ ≤ ε) →
      ‖u‖ < ‖step A t h u g‖ := by
  let C : ℝ := |h| * ∑ i, |A.b i| *sensitivity A h L i
  have hC : 0 ≤ C :=
    mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (sensitivity_nonneg A h L hL i))
  let gap := ‖step A t h u f‖-‖u‖
  have hp : 0 < gap := sub_pos.mpr hgrowth
  let ε := gap/(2*(1+C))
  have he : 0 < ε := div_pos hp (by linarith)
  have her : ε*C < gap := by
    have hh : ε*(2*(1+C)) = gap := by dsimp [ε]; field_simp
    nlinarith
  refine ⟨ε,he,fun g hlip hsample => ?_⟩
  have hb : ‖step A t h u g-step A t h u f‖ ≤ ε*C :=
    step_perturbation A t h L ε u f g hL hlip hsample
  have hn := norm_sub_rev (step A t h u g) (step A t h u f)
  have ht := norm_add_le (step A t h u f-step A t h u g) (step A t h u g)
  rw [sub_add_cancel,← hn] at ht
  dsimp [gap] at her
  linarith
#print axioms slope_perturbation
#print axioms strict_growth_robust
end
end RKClockHistory
open scoped BigOperators InnerProductSpace ContDiff NNReal
open Set Metric MeasureTheory
namespace RKClockHistory
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]
noncomputable section

theorem slope_of_identified_samples
    (A : Tableau n) (t h : ℝ) (u : H) (p q : Fin n → H) (f : ℝ → H → H)
    (hstage : ∀ i, p i = u + h • ∑ j,A.a i j • q j)
    (hf : ∀ i, f (t+A.c i*h) (p i)=q i) (i : Fin n) :
    slope A t h u f i = q i := by
  unfold slope
  have hsi : stage A t h u f i = p i := by
    rw [stage_full,hstage i]
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j.val < i.val
    · rw [slope_of_identified_samples A t h u p q f hstage hf j]
    · rw [A.explicit i j (Nat.le_of_not_gt hj),zero_smul,zero_smul]
  rw [hsi,hf]
termination_by i.val

theorem actual_witness_from_samples
    (A : Tableau n) (t h : ℝ) (u : H) (p q : Fin n → H)
    (r : ℝ) (hr : 0 < r)
    (hstage : ∀ i, p i = u + h • ∑ j,A.a i j • q j)
    (hsep : ∀ i j, t+A.c i*h=t+A.c j*h → i≠j → r ≤ dist (p i) (p j)) :
    ∃ f : ℝ → H → H, (∀ i, slope A t h u f i = q i) ∧
      (∀ i, stage A t h u f i = p i) ∧ step A t h u f = u+h • ∑ j,A.b j • q j := by
  classical
  let τ (i : Fin n) := t+A.c i*h
  let f s x := if he : ∃ i, τ i=s ∧ p i=x then q (Classical.choose he) else 0
  have hf (i : Fin n) : f (τ i) (p i) = q i := by
    have he : ∃ j, τ j=τ i ∧ p j=p i := ⟨i,rfl,rfl⟩
    change (if he' : ∃ j, τ j=τ i ∧ p j=p i then q (Classical.choose he') else 0) = q i
    rw [dif_pos he]
    congr 1
    by_contra hn
    have h := hsep (Classical.choose he) i (Classical.choose_spec he).1 hn
    rw [(Classical.choose_spec he).2,dist_self] at h
    linarith
  have all := slope_of_identified_samples A t h u p q f hstage hf
  refine ⟨f,all,fun i => ?_,?_⟩
  · rw [stage_full,hstage i]
    simp_rw [all]
  · simp [step,all]

theorem smooth_fixed_step_growth_from_finite_samples
    (μ : Measure H) [μ.IsAddHaarMeasure]
    (A : Tableau n) (t h : ℝ) (u : H) (p q : Fin n → H) (hu : ‖u‖ = 1)
    (C : ℝ≥0) (hC : LipschitzWith C (RKClockHistoryExt.sampleProjection u))
    (L : ℝ≥0) (B r R Λ : ℝ) (hB : 0 ≤ B) (hr : 0 < r) (hR : 0 ≤ R)
    (hnear : ∀ i, dist (p i) u ≤ 1/4) (hball : ∀ i, ‖p i‖+r ≤ R)
    (hsep : ∀ i j, t+A.c i*h=t+A.c j*h → i≠j → r ≤ dist (p i) (p j))
    (hqnorm : ∀ i, ‖q i‖ ≤ B) (hsem : ∀ i, ⟪p i,q i⟫_ℝ ≤ 0)
    (hpair : ∀ i j, t+A.c i*h=t+A.c j*h → dist (q i) (q j) ≤ (L:ℝ)*dist (p i) (p j))
    (ψ : ContDiffBump (0:H)) (hOut : ψ.rOut=1) (K : ℝ≥0) (hψ : LipschitzWith K ψ)
    (hΛ : (L:ℝ)+(C:ℝ)*B + (∑ i, -⟪p i,q i⟫_ℝ/‖p i‖^2)*(1+R*(K:ℝ)/r) ≤ Λ)
    (hstage : ∀ i, p i = u + h • ∑ j,A.a i j • q j)
    (hgrowth : ‖u‖ < ‖u+h • ∑ j,A.b j • q j‖) :
    ∃ f : ℝ × H → H, ContDiff ℝ ∞ f ∧ (∀ s x, ⟪x,f (s,x)⟫_ℝ ≤ 0) ∧
       (∀ s x y, ‖f (s,x)-f (s,y)‖ ≤ Λ*‖x-y‖) ∧
       ‖u‖ < ‖step A t h u (fun s x => f (s,x))‖ := by
  obtain ⟨f,hf,hY,hstep⟩ := actual_witness_from_samples A t h u p q r hr hstage hsep
  have hΛ0 : 0 ≤ Λ := by
    refine le_trans ?_ hΛ
    apply add_nonneg (by positivity)
    apply mul_nonneg _ (by positivity)
    exact Finset.sum_nonneg (fun i _ => div_nonneg (neg_nonneg.mpr (hsem i)) (sq_nonneg _))
  have hgf : ‖u‖ < ‖step A t h u f‖ := hstep.symm ▸ hgrowth
  obtain ⟨ε₀,hε₀,hrobust⟩ := strict_growth_robust A t h Λ u f hΛ0 hgf
  let ε := ε₀/(1+(L:ℝ))
  have hε : 0 < ε := div_pos hε₀ (by positivity)
  have hεle : (L:ℝ)*ε ≤ ε₀ := by
    have he : ε * (1+(L:ℝ)) = ε₀ := by dsimp [ε]; field_simp
    nlinarith
  obtain ⟨g,hgs,hgo,hdata,hgl⟩ :=
    RKClockHistoryExt.smooth_semibounded_time_samples μ u hu C hC (fun i => t+A.c i*h)
      p q L B r R ε Λ hB hr hR hε hnear hball hsep hqnorm hsem hpair ψ hOut K hψ hΛ
  refine ⟨g,hgs,hgo,hgl,hrobust (fun s x => g (s,x)) hgl (fun i => ?_)⟩
  rw [hY i,hf i]
  exact (hdata i).trans hεle
#print axioms smooth_fixed_step_growth_from_finite_samples
end
end RKClockHistory

open Filter
namespace RKClockHistory
open scoped BigOperators InnerProductSpace Topology
noncomputable section
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def radialAmplitude (A : Tableau n) (h : ℝ) (d : Fin n → ℝ) (δ : ℝ) (i : Fin n) : ℝ :=
  d i / (1+h*δ^2*∑ j : Fin n, if _hj : j.val < i.val then A.a i j * radialAmplitude A h d δ j else 0)
termination_by i.val

theorem radialAmplitude_full (A : Tableau n) (h : ℝ) (d : Fin n → ℝ) (δ : ℝ) (i : Fin n) :
    radialAmplitude A h d δ i = d i/(1+h*δ^2*∑ j,A.a i j*radialAmplitude A h d δ j) := by
  conv_lhs => rw [radialAmplitude]
  congr 3
  apply Finset.sum_congr rfl
  intro j _
  split_ifs with hj
  · rfl
  · rw [A.explicit i j (Nat.le_of_not_gt hj),zero_mul]

theorem radialAmplitude_cont (A : Tableau n) (h : ℝ) (d : Fin n → ℝ) (i : Fin n) :
    ContinuousAt (fun δ => radialAmplitude A h d δ i) 0 := by
  have he : (fun δ => radialAmplitude A h d δ i) =
      fun δ => d i/(1+h*δ^2*∑ j : Fin n,
        if _hj : j.val < i.val then A.a i j*radialAmplitude A h d δ j else 0) := by
    funext δ
    rw [radialAmplitude]
  rw [he]
  apply continuousAt_const.div _ (by norm_num)
  apply continuousAt_const.add
  apply ContinuousAt.mul (by fun_prop)
  classical
  let f (j : Fin n) (δ : ℝ) :=
    if j.val < i.val then A.a i j*radialAmplitude A h d δ j else 0
  have hf (j : Fin n) : ContinuousAt (f j) 0 := by
    by_cases hj : j < i
    · have hlt : j.val < i.val := hj
      simpa [f,hj] using (continuousAt_const (x := (0:ℝ)) (y := A.a i j)).mul (radialAmplitude_cont A h d j)
    · simpa [f,hj] using (continuousAt_const (x := (0:ℝ)) (y := (0:ℝ)))
  have hsum (s : Finset (Fin n)) : ContinuousAt (fun δ => ∑ j ∈ s, f j δ) 0 := by
    induction s using Finset.induction_on with
    | empty => simpa using (continuousAt_const (x := (0:ℝ)) (y := (0:ℝ)))
    | @insert j s hj ih =>
      simpa only [Finset.sum_insert hj] using (hf j).add ih
  exact hsum Finset.univ
termination_by i.val

def rayStageVec (A : Tableau n) (p : Fin n → H) (i : Fin n) : H :=
  ∑ j, A.a i j • p j
def dissNumerator (A : Tableau n) (h : ℝ) (p : Fin n → H) (r : Fin n → ℝ) (i : Fin n) : ℝ :=
  r i - h * ⟪rayStageVec A p i,p i⟫_ℝ
def witnessSlope (A : Tableau n) (h : ℝ) (u : H) (p : Fin n → H) (r : Fin n → ℝ)
    (δ : ℝ) (i : Fin n) : H :=
  δ • p i + (δ^2*radialAmplitude A h (dissNumerator A h p r) δ i) • u
def witnessState (A : Tableau n) (h : ℝ) (u : H) (p : Fin n → H) (r : Fin n → ℝ)
    (δ : ℝ) (i : Fin n) : H :=
  u + h • ∑ j,A.a i j • witnessSlope A h u p r δ j

theorem witnessState_decompose (A : Tableau n) (h : ℝ) (u : H) (p : Fin n → H) (r : Fin n → ℝ)
    (δ : ℝ) (i : Fin n) :
    witnessState A h u p r δ i =
      (1+h*δ^2*∑ j,A.a i j*radialAmplitude A h (dissNumerator A h p r) δ j) • u
        + (h*δ) • rayStageVec A p i := by
  unfold witnessState witnessSlope rayStageVec
  simp_rw [smul_add,Finset.sum_add_distrib,smul_smul,add_smul,one_smul]
  have ha : (∑ j, (A.a i j * (δ^2*radialAmplitude A h (dissNumerator A h p r) δ j)) • u) =
      (δ^2 * (∑ j,A.a i j*radialAmplitude A h (dissNumerator A h p r) δ j)) • u := by
    rw [Finset.mul_sum,Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    ring
  have hb : (∑ j, (A.a i j * δ) • p j) = δ • ∑ j, A.a i j • p j := by
    rw [Finset.smul_sum]
    simp_rw [smul_smul,mul_comm δ]
  rw [ha,hb,smul_add,smul_smul,smul_smul]
  have hc : h*(δ^2 * (∑ j, A.a i j*radialAmplitude A h (dissNumerator A h p r) δ j)) =
      h*δ^2*(∑ j, A.a i j*radialAmplitude A h (dissNumerator A h p r) δ j) := by ring
  rw [hc]
  abel

theorem witnessDissipation_exact (A : Tableau n) (h : ℝ) (u : H) (p : Fin n → H) (r : Fin n → ℝ)
    (hu : ‖u‖ = 1) (hp : ∀ j, ⟪u,p j⟫_ℝ=0) (δ : ℝ) (i : Fin n)
    (hn : 1+h*δ^2*∑ j,A.a i j*radialAmplitude A h (dissNumerator A h p r) δ j ≠ 0) :
    ⟪witnessState A h u p r δ i,witnessSlope A h u p r δ i⟫_ℝ = δ^2 * r i := by
  have hup : ⟪rayStageVec A p i,u⟫_ℝ = 0 := by
    rw [real_inner_comm u _,rayStageVec,inner_sum]
    simp [real_inner_smul_right,hp]
  have huu : ⟪u,u⟫_ℝ = 1 := by simp [real_inner_self_eq_norm_sq,hu]
  rw [witnessState_decompose,witnessSlope]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    hp i,hup,huu,mul_zero,zero_add,add_zero,mul_one]
  rw [radialAmplitude_full A h (dissNumerator A h p r) δ i]
  -- Isolate the denominator; its repeated unexpanded occurrence is shared.
  set D : ℝ := 1+h*δ^2*∑ j,A.a i j*radialAmplitude A h (dissNumerator A h p r) δ j with hD
  unfold dissNumerator
  field_simp [hn] <;> ring


def normalizedSlope (A : Tableau n) (h : ℝ) (u : H) (p : Fin n → H) (r : Fin n → ℝ)
    (δ : ℝ) (i : Fin n) : H :=
  p i + (δ * radialAmplitude A h (dissNumerator A h p r) δ i) • u

theorem normalizedSlope_cont (A : Tableau n) (h : ℝ) (u : H) (p : Fin n → H) (r : Fin n → ℝ) (i : Fin n) :
    ContinuousAt (fun δ => normalizedSlope A h u p r δ i) 0 := by
  exact continuousAt_const.add ((continuousAt_id.mul (radialAmplitude_cont A h _ i)).smul continuousAt_const)

@[simp] theorem normalizedSlope_zero (A : Tableau n) (h : ℝ) (u : H) (p : Fin n → H)
    (r : Fin n → ℝ) (i : Fin n) : normalizedSlope A h u p r 0 i = p i := by
  simp [normalizedSlope]

theorem witnessSlope_normalize (A : Tableau n) (h : ℝ) (u : H) (p : Fin n → H)
    (r : Fin n → ℝ) (δ : ℝ) (i : Fin n) :
    witnessSlope A h u p r δ i = δ • normalizedSlope A h u p r δ i := by
  rw [witnessSlope,normalizedSlope,smul_add,smul_smul]
  congr 2
  ring

theorem witnessState_normalize_diff (A : Tableau n) (h : ℝ) (u : H) (p : Fin n → H)
    (r : Fin n → ℝ) (δ : ℝ) (i j : Fin n) :
    witnessState A h u p r δ i-witnessState A h u p r δ j =
      δ • (h • (rayStageVec A (normalizedSlope A h u p r δ) i -
        rayStageVec A (normalizedSlope A h u p r δ) j)) := by
  simp_rw [witnessState,witnessSlope_normalize,rayStageVec,Finset.smul_sum,smul_sub,smul_smul]
  have hc (a : ℝ) : h*(a*δ)=δ*(h*a) := by ring
  simp_rw [hc,Finset.smul_sum,smul_smul,mul_assoc]
  abel

theorem norm_growth_normalize (A : Tableau n) (h : ℝ) (u : H) (p : Fin n → H)
    (r : Fin n → ℝ) (hu : ‖u‖=1) (hp : ∀ i, ⟪u,p i⟫_ℝ=0) (δ : ℝ)
    (hn : ∀ i, 1+h*δ^2*∑ j,A.a i j*radialAmplitude A h (dissNumerator A h p r) δ j ≠ 0) :
    ‖u+h • ∑ i,A.b i • witnessSlope A h u p r δ i‖^2-‖u‖^2 =
      δ^2*(2*h*(∑ i,A.b i*r i) - h^2 * pairing (fun i j => m A.a A.b i j)
        (normalizedSlope A h u p r δ)) := by
  rw [energy]
  change 2*h*(∑ i,A.b i*⟪witnessState A h u p r δ i,witnessSlope A h u p r δ i⟫_ℝ) -
      h^2*(∑ i,∑ j,m A.a A.b i j*⟪witnessSlope A h u p r δ i,witnessSlope A h u p r δ j⟫_ℝ) = _
  simp_rw [witnessDissipation_exact A h u p r hu hp δ _ (hn _)]
  have hD (i : Fin n) : (∑ j,m A.a A.b i j*⟪witnessSlope A h u p r δ i,witnessSlope A h u p r δ j⟫_ℝ) =
      δ^2*∑ j,m A.a A.b i j*⟪normalizedSlope A h u p r δ i,normalizedSlope A h u p r δ j⟫_ℝ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [witnessSlope_normalize,witnessSlope_normalize,real_inner_smul_left,real_inner_smul_right]
    ring
  have hR : (∑ i,A.b i*(δ^2*r i)) = δ^2*∑ i,A.b i*r i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [hD,hR,← Finset.mul_sum]
  unfold pairing
  ring


theorem ca_finite_sum {X : Type*} [TopologicalSpace X] {Y : Type*} [AddCommMonoid Y]
    [TopologicalSpace Y] [ContinuousAdd Y] {J : Type*} [Fintype J] (f : J → X → Y)
    (x : X) (hf : ∀ j, ContinuousAt (f j) x) :
    ContinuousAt (fun y => ∑ j,f j y) x := by
  classical
  have hg (s : Finset J) : ContinuousAt (fun y => ∑ j ∈ s, f j y) x := by
    induction s using Finset.induction_on with
    | empty => simpa using (continuousAt_const (x:=x) (y:=(0:Y)))
    | @insert j s hj ih => simpa only [Finset.sum_insert hj] using (hf j).add ih
  exact hg Finset.univ

theorem normalizedGrowth_positive (A : Tableau n) (h : ℝ) (u : H)
    (p : Fin n → H) (r : Fin n → ℝ) (hu : ‖u‖=1) (hp : ∀ i, ⟪u,p i⟫_ℝ=0)
    (hG : 0 < 2*h*(∑ i,A.b i*r i)-h^2*pairing (fun i j => m A.a A.b i j) p) :
    ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ‖u‖ < ‖u+h • ∑ i,A.b i • witnessSlope A h u p r δ i‖ := by
  let D (δ : ℝ) (i : Fin n) := 1+h*δ^2*∑ j,A.a i j*radialAmplitude A h (dissNumerator A h p r) δ j
  have hcD (i : Fin n) : ContinuousAt (fun δ => D δ i) 0 := by
    apply continuousAt_const.add ((by fun_prop : ContinuousAt (fun δ : ℝ => h*δ^2) 0).mul _)
    apply ca_finite_sum
    intro j
    exact continuousAt_const.mul (radialAmplitude_cont A h _ j)
  have hDi (i : Fin n) : ∀ᶠ δ in nhds (0:ℝ), D δ i ≠ 0 :=
    (hcD i).eventually (isOpen_ne.mem_nhds (by simp [D] : D 0 i ≠ 0))
  have hDs : ∀ᶠ δ in nhds (0:ℝ), ∀ i, D δ i ≠ 0 := Filter.eventually_all.mpr hDi
  let v (δ : ℝ) (i : Fin n) := normalizedSlope A h u p r δ i
  let F δ := 2*h*(∑ i,A.b i*r i)-h^2*pairing (fun i j => m A.a A.b i j) (v δ)
  have hF : ContinuousAt F 0 := by
    apply continuousAt_const.sub (continuousAt_const.mul _)
    unfold pairing
    apply ca_finite_sum
    intro i
    apply ca_finite_sum
    intro j
    apply continuousAt_const.mul
    exact (normalizedSlope_cont A h u p r i).inner (normalizedSlope_cont A h u p r j)
  have hFp : ∀ᶠ δ in nhds (0:ℝ), 0 < F δ :=
    hF.eventually (Ioi_mem_nhds (by simpa [F,v] using hG))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hDs,mem_nhdsWithin_of_mem_nhds hFp] with δ hδ hn hpos
  have hd : 0 < δ := hδ
  have hh := norm_growth_normalize A h u p r hu hp δ hn
  change _ = δ^2*F δ at hh
  have hsq := mul_pos (sq_pos_of_pos hd) hpos
  nlinarith [norm_nonneg u,norm_nonneg (u+h • ∑ i,A.b i • witnessSlope A h u p r δ i)]
#print axioms normalizedGrowth_positive
#print axioms norm_growth_normalize
#print axioms radialAmplitude_cont
#print axioms witnessDissipation_exact
end
end RKClockHistory
open Filter Set Metric MeasureTheory
namespace RKClockHistory
open scoped BigOperators InnerProductSpace ContDiff NNReal Topology
noncomputable section
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]

theorem strict_gram_vectors_grow_actual_step
    (μ : Measure H) [μ.IsAddHaarMeasure]
    (A : Tableau n) (t h Λ : ℝ) (hh : 0 < h) (hΛ : 0 < Λ)
    (u : H) (p : Fin n → H) (r : Fin n → ℝ) (hu : ‖u‖=1)
    (horth : ∀ i, ⟪u,p i⟫_ℝ=0) (hr : ∀ i, r i≤0)
    (hstrict : ∀ i j, i≠j → A.c i=A.c j →
      ‖p i-p j‖ < Λ*‖h • (rayStageVec A p i-rayStageVec A p j)‖)
    (hbad : 0 < 2*h*(∑ i,A.b i*r i)-h^2*pairing (fun i j => m A.a A.b i j) p) :
    ∃ f : ℝ × H → H, ContDiff ℝ ∞ f ∧ (∀ s x, ⟪x,f (s,x)⟫_ℝ ≤ 0) ∧
       (∀ s x y, ‖f (s,x)-f (s,y)‖ ≤ Λ*‖x-y‖) ∧
       ‖u‖ < ‖step A t h u (fun s x => f (s,x))‖ := by
  classical
  let X (δ : ℝ) := witnessState A h u p r δ
  let K (δ : ℝ) := witnessSlope A h u p r δ
  let V (δ : ℝ) := normalizedSlope A h u p r δ
  let Z (δ : ℝ) (i j : Fin n) := h • (rayStageVec A (V δ) i-rayStageVec A (V δ) j)
  let D (δ : ℝ) (i : Fin n) := 1+h*δ^2*∑ j,A.a i j*radialAmplitude A h (dissNumerator A h p r) δ j
  let F := {e : Fin n × Fin n // e.1 ≠ e.2 ∧ A.c e.1 = A.c e.2}
  have hV (i) : ContinuousAt (fun δ => V δ i) 0 := normalizedSlope_cont A h u p r i
  have hK (i) : ContinuousAt (fun δ => K δ i) 0 := by
    simp_rw [K,witnessSlope_normalize]
    exact continuousAt_id.smul (hV i)
  have hX (i) : ContinuousAt (fun δ => X δ i) 0 := by
    unfold X witnessState
    exact continuousAt_const.add ((ca_finite_sum _ 0 (fun j =>
      continuousAt_const.smul (hK j))).const_smul h)
  have hX0 (i) : X 0 i=u := by simp [X,witnessState,witnessSlope]
  have hD (i) : ContinuousAt (fun δ => D δ i) 0 := by
    apply continuousAt_const.add ((by fun_prop : ContinuousAt (fun δ : ℝ => h*δ^2) 0).mul _)
    exact ca_finite_sum _ 0 (fun j => continuousAt_const.mul (radialAmplitude_cont A h _ j))
  have hZ (i j) : ContinuousAt (fun δ => Z δ i j) 0 := by
    unfold Z rayStageVec
    exact ((ca_finite_sum _ 0 (fun k => continuousAt_const.smul (hV k))).sub
      (ca_finite_sum _ 0 (fun k => continuousAt_const.smul (hV k)))).const_smul h
  have hv0 : V 0=p := funext (normalizedSlope_zero A h u p r)
  have hL_each (e : F) : ∀ᶠ L' : ℝ in nhdsWithin Λ (Set.Iio Λ),
      ‖p e.val.1-p e.val.2‖ < L' * ‖Z 0 e.val.1 e.val.2‖ := by
    have hc : Continuous (fun L' : ℝ => L' * ‖Z 0 e.val.1 e.val.2‖) := by fun_prop
    have hh' : ‖p e.val.1-p e.val.2‖ < Λ * ‖Z 0 e.val.1 e.val.2‖ := by
      simpa [Z,hv0] using hstrict e.val.1 e.val.2 e.property.1 e.property.2
    exact mem_nhdsWithin_of_mem_nhds (hc.continuousAt.eventually (Ioi_mem_nhds hh'))
  have hL_pack : ∀ᶠ L' : ℝ in nhdsWithin Λ (Set.Iio Λ),
      0 < L' ∧ L'<Λ ∧ ∀ e : F, ‖p e.val.1-p e.val.2‖ < L' * ‖Z 0 e.val.1 e.val.2‖ := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hΛ),self_mem_nhdsWithin,
      Filter.eventually_all.mpr hL_each] with L' h0 h1 hp
    exact ⟨h0,h1,hp⟩
  obtain ⟨L',hL0,hL1,hLt⟩ := hL_pack.exists
  let L : ℝ≥0 := ⟨L',le_of_lt hL0⟩
  have hZpos (e : F) : 0 < ‖Z 0 e.val.1 e.val.2‖ := by
    by_contra! hn
    exact (not_lt_of_ge (norm_nonneg _)) ((hLt e).trans_le (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hL0) hn))
  have hRe_each (e : F) : ∀ᶠ R' : ℝ in nhdsWithin 0 (Set.Ioi 0),
      R' < ‖Z 0 e.val.1 e.val.2‖ :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hZpos e))
  have hR_pack : ∀ᶠ R' : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0 < R' ∧ ∀ e : F, R' < ‖Z 0 e.val.1 e.val.2‖ := by
    filter_upwards [self_mem_nhdsWithin,Filter.eventually_all.mpr hRe_each] with R' hp h
    exact ⟨hp,h⟩
  obtain ⟨R',hR0,hRz⟩ := hR_pack.exists
  have hZev (e : F) : ∀ᶠ δ : ℝ in nhds 0,
      R' < ‖Z δ e.val.1 e.val.2‖ ∧
      ‖V δ e.val.1 - V δ e.val.2‖ < (L:ℝ)*‖Z δ e.val.1 e.val.2‖ := by
    have hz := (hZ e.val.1 e.val.2).norm
    have hl := ((hV e.val.1).sub (hV e.val.2)).norm
    exact (hz.eventually (Ioi_mem_nhds (hRz e))).and
      (hl.eventually_lt ((continuousAt_const (y := (L:ℝ))).mul hz) (by simpa [hv0,L] using hLt e))
  let B₀ := 1+∑ i, ‖p i‖
  have hB0 : 0 < B₀ := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun i _ => norm_nonneg _)
  have hVev (i : Fin n) : ∀ᶠ δ : ℝ in nhds 0, ‖V δ i‖ < B₀ := by
    have hh := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => norm_nonneg (p j)) (Finset.mem_univ i)
    have h0 : ‖V 0 i‖ < B₀ := by rw [hv0]; dsimp [B₀]; linarith
    exact (hV i).norm.eventually (Iio_mem_nhds h0)
  have hXev (i : Fin n) : ∀ᶠ δ : ℝ in nhds 0, dist (X δ i) u < 1/4 :=
    ((hX i).dist continuousAt_const).eventually (Iio_mem_nhds (by change dist (X 0 i) u < _; rw [hX0,dist_self]; norm_num))
  have hDev (i : Fin n) : ∀ᶠ δ : ℝ in nhds 0, D δ i ≠ 0 :=
    (hD i).eventually (isOpen_ne.mem_nhds (by simp [D] : D 0 i ≠ 0))
  let ψ : ContDiffBump (0:H) := ⟨1/2,1,by norm_num,by norm_num⟩
  obtain ⟨Kψ,hKψ⟩ := RKClockHistoryExt.compact_contDiff_lipschitz (ψ : H → ℝ) ψ.contDiff ψ.hasCompactSupport
  obtain ⟨C,hC⟩ := RKClockHistoryExt.compact_contDiff_lipschitz (RKClockHistoryExt.sampleProjection u)
    (RKClockHistoryExt.sampleProjection_structure u hu).1 (RKClockHistoryExt.sampleProjection_structure u hu).2.1
  let Q := ∑ i, -4*r i
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun i _ => by linarith [hr i]
  let budget (δ : ℝ) := (L:ℝ)+(C:ℝ)*(δ*B₀) + Q*(δ^2+δ*(2*(Kψ:ℝ)/R'))
  have hbudget : Continuous budget := by dsimp [budget]; fun_prop
  have hBev : ∀ᶠ δ : ℝ in nhds 0, budget δ < Λ :=
    hbudget.continuousAt.eventually (Iio_mem_nhds (by simpa [budget,L] using hL1))
  have hRev : ∀ᶠ δ : ℝ in nhds 0, δ*R' < 1/4 :=
    (show Continuous (fun δ : ℝ => δ*R') by fun_prop).continuousAt.eventually
      (Iio_mem_nhds (by norm_num))
  have hGev := normalizedGrowth_positive A h u p r hu horth hbad
  have hall : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < δ ∧
      (∀ e : F, R'<‖Z δ e.val.1 e.val.2‖ ∧
        ‖V δ e.val.1 - V δ e.val.2‖ < (L:ℝ)*‖Z δ e.val.1 e.val.2‖) ∧
      (∀ i, ‖V δ i‖<B₀) ∧ (∀ i, dist (X δ i) u < 1/4) ∧
      (∀ i, D δ i≠0) ∧ budget δ<Λ ∧ δ*R'<1/4 ∧
      ‖u‖ < ‖u+h • ∑ i,A.b i • K δ i‖ := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Filter.eventually_all.mpr hZev),
      mem_nhdsWithin_of_mem_nhds (Filter.eventually_all.mpr hVev),
      mem_nhdsWithin_of_mem_nhds (Filter.eventually_all.mpr hXev),
      mem_nhdsWithin_of_mem_nhds (Filter.eventually_all.mpr hDev),mem_nhdsWithin_of_mem_nhds hBev,
      mem_nhdsWithin_of_mem_nhds hRev,hGev] with δ hp hz hv hx hd hb hr hG
    exact ⟨hp,hz,hv,hx,hd,hb,hr,hG⟩
  obtain ⟨δ,hδ,hz,hv,hx,hd,hb,hrsmall,hG⟩ := hall.exists
  have hsNorm (i : Fin n) : ‖X δ i‖ ≤ 5/4 := by
    have hh' := norm_add_le (X δ i-u) u
    rw [sub_add_cancel,hu,← dist_eq_norm] at hh'
    linarith [hx i]
  have hsMin (i : Fin n) : (1:ℝ)/2 ≤ ‖X δ i‖^2 := by
    have hh' := norm_add_le (u-X δ i) (X δ i)
    rw [sub_add_cancel,hu,← dist_eq_norm,dist_comm u] at hh'
    have hh'' : (3:ℝ)/4 ≤ ‖X δ i‖ := by linarith [hx i]
    nlinarith
  have hre (i : Fin n) : ⟪X δ i,K δ i⟫_ℝ = δ^2*r i :=
    witnessDissipation_exact A h u p r hu horth δ i (hd i)
  have hsum : (∑ i, -⟪X δ i,K δ i⟫_ℝ/‖X δ i‖^2) ≤ δ^2*Q := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [hre,div_le_iff₀ (by linarith [hsMin i] : 0 < ‖X δ i‖^2)]
    have hq0 : 0 ≤ δ^2*(-r i) := mul_nonneg (sq_nonneg _) (by linarith [hr i])
    nlinarith [mul_nonneg hq0 (show 0 ≤ ‖X δ i‖^2-1/2 by linarith [hsMin i])]
  have hseptime (i j : Fin n) (he : t+A.c i*h=t+A.c j*h) : A.c i=A.c j :=
    mul_right_cancel₀ (ne_of_gt hh) (add_left_cancel he)
  have hsep (i j : Fin n) (he : t+A.c i*h=t+A.c j*h) (hne : i≠j) :
      δ*R' ≤ dist (X δ i) (X δ j) := by
    have hs := (hz ⟨(i,j),hne,hseptime i j he⟩).1
    rw [dist_eq_norm,witnessState_normalize_diff,norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
    exact mul_le_mul_of_nonneg_left (le_of_lt hs) (le_of_lt hδ)
  have hcmp (i j : Fin n) (he : t+A.c i*h=t+A.c j*h) :
      dist (K δ i) (K δ j) ≤ (L:ℝ)*dist (X δ i) (X δ j) := by
    by_cases hn : i=j
    · rw [hn,dist_self,dist_self,mul_zero]
    · have hs := (hz ⟨(i,j),hn,hseptime i j he⟩).2
      have hk (i : Fin n) : K δ i=δ • V δ i := witnessSlope_normalize A h u p r δ i
      have hXd : X δ i-X δ j=δ • Z δ i j := witnessState_normalize_diff A h u p r δ i j
      rw [dist_eq_norm,dist_eq_norm,hk i,hk j,← smul_sub,hXd,norm_smul,norm_smul,
        Real.norm_eq_abs,abs_of_pos hδ]
      calc
        _ ≤ δ*((L:ℝ)*‖Z δ i j‖) := mul_le_mul_of_nonneg_left hs.le hδ.le
        _ = _ := by ring
  have hqb (i : Fin n) : ‖K δ i‖ ≤ δ*B₀ := by
    change ‖witnessSlope A h u p r δ i‖ ≤ _
    rw [witnessSlope_normalize,norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
    exact mul_le_mul_of_nonneg_left (hv i).le hδ.le
  have hsem (i : Fin n) : ⟪X δ i,K δ i⟫_ℝ ≤ 0 := by
    rw [hre i]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hr i)
  apply smooth_fixed_step_growth_from_finite_samples μ A t h u (X δ) (K δ) hu C hC L (δ*B₀)
    (δ*R') 2 Λ (by positivity) (by positivity) (by norm_num)
    (fun i => (hx i).le) (fun i => by linarith [hsNorm i]) hsep hqb hsem
    hcmp ψ rfl Kψ hKψ _ (fun _ => rfl) hG
  have hu' : (∑ i, -⟪X δ i,K δ i⟫_ℝ/‖X δ i‖^2)*(1+2*(Kψ:ℝ)/(δ*R')) ≤
      (δ^2*Q)*(1+2*(Kψ:ℝ)/(δ*R')) := mul_le_mul_of_nonneg_right hsum (by positivity)
  have he : δ^2*Q*(1+2*(Kψ:ℝ)/(δ*R')) = Q*(δ^2+δ*(2*(Kψ:ℝ)/R')) := by
    field_simp [ne_of_gt hδ,ne_of_gt hR0] <;> ring
  rw [he] at hu'
  exact le_trans (add_le_add_left hu' _) hb.le
#print axioms strict_gram_vectors_grow_actual_step
end
end RKClockHistory
open scoped NNReal Topology
open Filter Set Metric
namespace RKClockHistoryExt
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H]

theorem finite_strict_margin {I : Type*} [Fintype I] (x y : I → H) (Λ : ℝ) (hΛ : 0 < Λ)
    (h : ∀ i j, i ≠ j → dist (y i) (y j) < Λ*dist (x i) (x j)) :
    ∃ L : ℝ≥0, (L:ℝ) < Λ ∧ ∀ i j, dist (y i) (y j) ≤ (L:ℝ)*dist (x i) (x j) := by
  classical
  have he (i j : I) : ∀ᶠ b : ℝ in nhdsWithin Λ (Set.Iio Λ),
      dist (y i) (y j) ≤ b*dist (x i) (x j) := by
    by_cases e : i=j
    · subst j
      exact Eventually.of_forall (fun b => by simp)
    · have hp : Continuous (fun b : ℝ => b*dist (x i) (x j)) := by fun_prop
      have hh : ∀ᶠ b : ℝ in nhds Λ, dist (y i) (y j) < b*dist (x i) (x j) :=
        hp.continuousAt.eventually (Ioi_mem_nhds (h i j e))
      exact mem_nhdsWithin_of_mem_nhds (hh.mono (fun b hb => le_of_lt hb))
  have hall : ∀ᶠ b : ℝ in nhdsWithin Λ (Set.Iio Λ), ∀ i j,
    dist (y i) (y j) ≤ b*dist (x i) (x j) :=
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (he i))
  have pack : ∀ᶠ b : ℝ in nhdsWithin Λ (Set.Iio Λ), 0 < b ∧ b < Λ ∧
    ∀ i j, dist (y i) (y j) ≤ b*dist (x i) (x j) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hΛ),self_mem_nhdsWithin,hall] with b hb hl hbc
    exact ⟨hb,hl,hbc⟩
  obtain ⟨b,hb,hbl,h⟩ := pack.exists
  exact ⟨⟨b,le_of_lt hb⟩,hbl,h⟩

theorem next_strict_sample_outside_span {I : Type*} [Fintype I]
    (x y : I → H) (z : H) (S : Submodule ℝ H) (hS : S ≠ ⊤)
    (Λ : ℝ) (hΛ : 0 < Λ)
    (hpair : ∀ i j, i ≠ j → dist (y i) (y j) < Λ*dist (x i) (x j))
    (hnew : ∀ i, z ≠ x i) :
    ∃ q : H, q∉S ∧ ∀ i, dist q (y i) < Λ*dist z (x i) := by
  classical
  have hx : Function.Injective x := by
    intro i j he
    by_contra hn
    have hh := hpair i j hn
    rw [he,dist_self,mul_zero] at hh
    exact (not_lt_of_ge dist_nonneg) hh
  obtain ⟨L,hL,hp⟩ := finite_strict_margin x y Λ hΛ hpair
  let K := Set.range x
  let f (t : H) := if h : t∈K then y (Classical.choose h) else 0
  have hf (i : I) : f (x i) = y i := by
    have hi : x i ∈ K := mem_range_self _
    change (if h : x i ∈ K then y (Classical.choose h) else 0) = y i
    rw [dif_pos hi]
    congr 1
    exact hx (Classical.choose_spec hi)
  have hl : LipschitzOnWith L f K := LipschitzOnWith.of_dist_le_mul (by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    simpa only [hf] using hp i j)
  obtain ⟨g,hg,hge⟩ := kirszbraun_on_hilbert_proper K f L hl
  have hgi (i : I) : g (x i) = y i := (hge (mem_range_self i)).trans (hf i)
  have hm (i : I) : dist (g z) (y i) < Λ*dist z (x i) := by
    rw [← hgi i]
    exact (hg.dist_le_mul _ _).trans_lt (mul_lt_mul_of_pos_right hL (dist_pos.mpr (hnew i)))
  by_cases hz : g z ∈ S
  · obtain ⟨w,hw⟩ : ∃ w : H, w∉S := by
      by_contra! hn
      exact hS (top_le_iff.mp (fun w _ => hn w))
    let a (d : ℝ) := g z+d • w
    have ha : Continuous a := by dsimp [a]; fun_prop
    have hip (i : I) : ∀ᶠ d : ℝ in nhdsWithin 0 (Set.Ioi 0),
        dist (a d) (y i) < Λ*dist z (x i) := by
      have hc : Continuous (fun d : ℝ => dist (a d) (y i)) := ha.dist continuous_const
      exact mem_nhdsWithin_of_mem_nhds (hc.continuousAt.eventually (Iio_mem_nhds (by simpa [a] using hm i)))
    have hia : ∀ᶠ d : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ i,
      dist (a d) (y i) < Λ*dist z (x i) := Filter.eventually_all.mpr hip
    have ha' : ∀ᶠ d : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < d ∧
      ∀ i, dist (a d) (y i) < Λ*dist z (x i) := by
      filter_upwards [self_mem_nhdsWithin,hia] with d hd h
      exact ⟨hd,h⟩
    obtain ⟨d,hd,hda⟩ := ha'.exists
    refine ⟨a d,fun H => hw ?_,hda⟩
    have hdiff := S.sub_mem H hz
    have he : d • w ∈ S := by simpa [a] using hdiff
    have he' := S.smul_mem d⁻¹ he
    simpa [smul_smul,inv_mul_cancel₀ (ne_of_gt hd)] using he'
  · exact ⟨g z,hz,hm⟩
#print axioms next_strict_sample_outside_span
end
end RKClockHistoryExt
open scoped BigOperators InnerProductSpace NNReal
open Set Metric
namespace RKClockHistory
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
 [FiniteDimensional ℝ H]
noncomputable section

def ReducedKeys (A : Tableau n) : Prop :=
  ∀ i j, i ≠ j → A.c i = A.c j → A.a i ≠ A.a j

theorem strict_stage_witness_existing
    (A : Tableau n) (hred : ReducedKeys A) (ρ : ℝ) (hρ : 0 < ρ)
    (hdim : n ≤ Module.finrank ℝ H) :
    ∃ p : Fin n → H, LinearIndependent ℝ p ∧
      ∀ i j, i ≠ j → A.c i=A.c j →
        dist (p i) (p j) <
          ρ*dist (∑ k,A.a i k • p k) (∑ k,A.a j k • p k) := by
  classical
  have aux (k : ℕ) (hk : k ≤ n) :
      ∃ p : Fin k → H, LinearIndependent ℝ p ∧
        ∀ i j, i≠j → A.c (Fin.castLE hk i)=A.c (Fin.castLE hk j) →
          dist (p i) (p j) <
            ρ*dist (∑ l, A.a (Fin.castLE hk i) (Fin.castLE hk l) • p l)
              (∑ l,A.a (Fin.castLE hk j) (Fin.castLE hk l) • p l) := by
    induction k with
    | zero => exact ⟨fun i => Fin.elim0 i, linearIndependent_empty_type,fun i => Fin.elim0 i⟩
    | succ k ih =>
      have hkn : k ≤ n := by omega
      obtain ⟨p,hp,hold⟩ := ih hkn
      let I (j : Fin k) := Fin.castLE hkn j
      let N := Fin.castLE hk (Fin.last k)
      let J := {j : Fin k // A.c (I j)=A.c N}
      let z (i : Fin n) := ∑ l,A.a i (I l) • p l
      have Hnew (j : J) : z N ≠ z (I j) := by
        intro he
        have hsum : (∑ l,A.a N (I l) • p l) = ∑ l,A.a (I j) (I l) • p l := he
        have heach := (Fintype.linearIndependent_iffₛ.mp hp) _ _ hsum
        have hne : N ≠ I j := by
          intro hh
          have hv := congrArg Fin.val hh
          change k = j.val.val at hv
          omega
        apply hred N (I j) hne j.property.symm
        funext l
        by_cases hl : l.val < k
        · exact heach ⟨l.val,hl⟩
        · have hk' : k ≤ l.val := by omega
          rw [A.explicit N l hk', A.explicit (I j) l (by change j.val.val ≤ l.val; omega)]
      let S := Submodule.span ℝ (Set.range p)
      have hS : S ≠ ⊤ := by
        intro h
        have hf : Module.finrank ℝ S = k := by
          simpa [S] using finrank_span_eq_card hp
        rw [h,finrank_top] at hf
        omega
      obtain ⟨q,hq,hnq⟩ := RKClockHistoryExt.next_strict_sample_outside_span
        (fun j : J => z (I j)) (fun j : J => p j) (z N) S hS ρ hρ
        (fun i j hij => hold i j (fun e => hij (Subtype.ext e)) (i.property.trans j.property.symm)) Hnew
      let p' : Fin (k+1) → H := Fin.snoc p q
      refine ⟨p',linearIndependent_fin_snoc.mpr ⟨hp,hq⟩,?_⟩
      have hstate (i : Fin (k+1)) :
          (∑ l, A.a (Fin.castLE hk i) (Fin.castLE hk l) • p' l) = z (Fin.castLE hk i) := by
        rw [Fin.sum_univ_castSucc]
        have hzero : A.a (Fin.castLE hk i) N = 0 :=
          A.explicit _ _ (by change i.val≤k; omega)
        simp [N] at hzero
        change (∑ l : Fin k, A.a (Fin.castLE hk i) (I l) • p' l.castSucc) +
          A.a (Fin.castLE hk i) N • p' (Fin.last k) = _
        rw [hzero,zero_smul,add_zero]
        simp [p',z]
      intro i j
      induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> intro hij ht
      · exact (hij rfl).elim
      · rename_i j
        rw [hstate,hstate]
        change A.c N=A.c (I j) at ht
        have h := hnq ⟨j,ht.symm⟩
        simpa [p',N,I] using h
      · rename_i i
        rw [hstate,hstate]
        change A.c (I i)=A.c N at ht
        have h := hnq ⟨i,ht⟩
        simpa [p',N,I,dist_comm] using h
      · rename_i i j
        rw [hstate,hstate]
        change A.c (I i)=A.c (I j) at ht
        have hh : i≠j := fun he' => hij (congrArg Fin.castSucc he')
        simpa [p',z,I] using hold i j hh ht
  obtain ⟨p,hp,hq⟩ := aux n (le_refl n)
  refine ⟨p,hp,?_⟩
  simpa using hq
#print axioms strict_stage_witness_existing
end
end RKClockHistory

open scoped BigOperators Topology
open Set Filter
namespace RKClockHistoryDual
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]

def sumCone (P : Set E) (Q : I → E) : Set E :=
  {a | ∃ p ∈ P, ∃ γ : I → ℝ, (∀ i, 0 ≤ γ i) ∧ a = p + ∑ i, γ i • Q i}

theorem sumCone_closed (P : Set E) (Q : I → E) (hP : IsClosed P)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ∀ p ∈ P, 0 ≤ ℓ p) (hQ : ∀ i, 0 < ℓ (Q i)) :
    IsClosed (sumCone P Q) := by
  classical
  rw [← closure_subset_iff_isClosed]
  intro x hx
  obtain ⟨a,ha,hat⟩ := mem_closure_iff_seq_limit.mp hx
  choose p hp γ hg hpg using ha
  have hT : Tendsto (fun n => ℓ (a n)) atTop (nhds (ℓ x)) :=
    ℓ.continuous.continuousAt.tendsto.comp hat
  obtain ⟨U,hU⟩ := (Metric.isBounded_range_of_tendsto _ hT).bddAbove
  have bound (n : ℕ) (i : I) : γ n i ≤ U/ℓ (Q i) := by
    have hlo (j : I) : 0 ≤ γ n j * ℓ (Q j) := mul_nonneg (hg n j) (le_of_lt (hQ j))
    have hh : γ n i * ℓ (Q i) ≤ ∑ j, γ n j*ℓ (Q j) :=
      Finset.single_le_sum (fun j _ => hlo j) (Finset.mem_univ i)
    have he : ℓ (a n) = ℓ (p n) + ∑ j,γ n j * ℓ (Q j) := by
      rw [hpg n,map_add,map_sum]
      simp
    have hu := hU (Set.mem_range_self n)
    rw [he] at hu
    exact (le_div_iff₀ (hQ i)).mpr (by linarith [hℓ (p n) (hp n)])
  let box : Set (I → ℝ) := Set.pi Set.univ (fun i => Set.Icc 0 (U/ℓ (Q i)))
  have hbox : IsCompact box := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hγ : ∀ n, γ n ∈ box := fun n i _ => ⟨hg n i,bound n i⟩
  obtain ⟨v,hv,φ,hφ,hvt⟩ := hbox.tendsto_subseq hγ
  have ha' := hat.comp hφ.tendsto_atTop
  have hlin : Continuous (fun v : I → ℝ => ∑ i,v i • Q i) := by fun_prop
  have hv' := hlin.continuousAt.tendsto.comp hvt
  have hp' : Tendsto (p ∘ φ) atTop (nhds (x-∑ i,v i • Q i)) := by
    convert ha'.sub hv' using 1
    funext n
    simp only [Function.comp_apply]
    rw [hpg (φ n),add_sub_cancel_right]
  have hlim := hP.mem_of_tendsto hp' (Eventually.of_forall (fun n => hp (φ n)))
  exact ⟨_,hlim,v,(fun i => (hv i (Set.mem_univ i)).1),(sub_add_cancel _ _).symm⟩

theorem sumCone_zero (P : Set E) (Q : I → E) (hp : 0 ∈ P) : 0 ∈ sumCone P Q :=
  ⟨0,hp,fun _ => 0,fun _ => le_rfl,by simp⟩

theorem sumCone_add (P : Set E) (Q : I → E)
    (hp : ∀ a ∈ P, ∀ b ∈ P, a+b∈P) {a b : E}
    (ha : a∈sumCone P Q) (hb : b∈sumCone P Q) : a+b∈sumCone P Q := by
  rcases ha with ⟨x,hx,u,hu,rfl⟩
  rcases hb with ⟨y,hy,v,hv,rfl⟩
  refine ⟨x+y,hp _ hx _ hy,fun i => u i+v i,fun i => add_nonneg (hu i) (hv i),?_⟩
  simp_rw [add_smul,Finset.sum_add_distrib]
  abel

theorem sumCone_smul (P : Set E) (Q : I → E)
    (hp : ∀ (t : ℝ), 0 ≤ t → ∀ a∈P, t • a∈P) {a : E}
    (ha : a∈sumCone P Q) (t : ℝ) (ht : 0 ≤ t) : t • a∈sumCone P Q := by
  rcases ha with ⟨x,hx,u,hu,rfl⟩
  refine ⟨t • x,hp t ht _ hx,fun i => t*u i,fun i => mul_nonneg ht (hu i),?_⟩
  simp_rw [smul_add,Finset.smul_sum,smul_smul]

theorem sumCone_dual_criterion (P : Set E) (Q : I → E) (hP : IsClosed P)
    (hzero : 0∈P) (hadd : ∀ a ∈ P, ∀ b ∈ P, a+b∈P)
    (hsmul : ∀ (t : ℝ), 0 ≤ t → ∀ a∈P, t • a∈P)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ∀ p∈P, 0 ≤ ℓ p) (hQ : ∀ i, 0 < ℓ (Q i))
    (x : E) :
    x∈sumCone P Q ↔ ∀ f : E →L[ℝ] ℝ, (∀ p∈P, 0 ≤ f p) →
      (∀ i, 0 ≤ f (Q i)) → 0 ≤ f x := by
  classical
  constructor
  · rintro ⟨p,hp,γ,hγ,rfl⟩ f hf hg
    rw [map_add,map_sum]
    apply add_nonneg (hf p hp)
    exact Finset.sum_nonneg fun i _ => by simpa using mul_nonneg (hγ i) (hg i)
  · intro h
    by_contra hn
    have hc : Convex ℝ (sumCone P Q) := by
      intro a ha b hb u v hu hv _
      exact sumCone_add P Q hadd (sumCone_smul P Q hsmul ha u hu) (sumCone_smul P Q hsmul hb v hv)
    obtain ⟨f,c,hfc,hcf⟩ := geometric_hahn_banach_point_closed hc
      (sumCone_closed P Q hP ℓ hℓ hQ) hn
    have hc0 : c < 0 := by simpa using hcf 0 (sumCone_zero P Q hzero)
    have hp (a) (ha : a∈sumCone P Q) : 0 ≤ f a := by
      by_contra! hneg
      let t := (c-1)/f a
      have ht : 0 ≤ t := by
        dsimp [t]
        rw [div_eq_mul_inv]
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (inv_nonpos.mpr (le_of_lt hneg))
      have hca := hcf (t • a) (sumCone_smul P Q hsmul ha t ht)
      rw [map_smul,smul_eq_mul] at hca
      have he : t*f a=c-1 := by dsimp [t]; exact div_mul_cancel₀ _ (ne_of_lt hneg)
      linarith
    have hP' (p : E) (hpi : p∈P) : 0 ≤ f p :=
      hp p ⟨p,hpi,fun _ => 0,fun _ => le_rfl,by simp⟩
    have hQi (i : I) : 0 ≤ f (Q i) := by
      refine hp _ ⟨0,hzero,fun j => if j=i then 1 else 0,fun j => by change 0 ≤ (if j=i then (1:ℝ) else 0); split_ifs <;> norm_num,?_⟩
      simp [ite_smul]
    linarith [h f hP' hQi]
#print axioms sumCone_dual_criterion
end RKClockHistoryDual
open scoped Matrix InnerProductSpace BigOperators Topology
open Set
namespace RKClockHistoryDual
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev Flat (I : Type*) := EuclideanSpace ℝ (I×I)

def flatten (M : Matrix I I ℝ) : Flat I := WithLp.toLp 2 (fun i => M i.1 i.2)
def unflatten (v : Flat I) : Matrix I I ℝ := fun i j => v (i,j)

theorem unflatten_flatten (M : Matrix I I ℝ) : unflatten (flatten M) = M := rfl
theorem flatten_unflatten (v : Flat I) : flatten (unflatten v) = v := by
  apply (EuclideanSpace.equiv (I×I) ℝ).injective
  funext i
  cases i
  rfl

def frobenius (M N : Matrix I I ℝ) : ℝ := ∑ i,∑ j,M i j*N i j

theorem frobenius_flat (M N : Matrix I I ℝ) : ⟪flatten M, flatten N⟫_ℝ = frobenius M N := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [flatten,frobenius,dotProduct,Fintype.sum_prod_type,mul_comm]

theorem frobenius_transpose_swap (M N : Matrix I I ℝ) :
    frobenius M Nᵀ = frobenius Mᵀ N := by
  unfold frobenius
  rw [Finset.sum_comm]
  rfl

def symmPart (M : Matrix I I ℝ) : Matrix I I ℝ := (1/2:ℝ) • (M+Mᵀ)

theorem frob_symmPart_right (M N : Matrix I I ℝ) (hM : Mᵀ=M) :
    frobenius M (symmPart N)=frobenius M N := by
  have h₁ : frobenius M Nᵀ = frobenius M N :=
    (frobenius_transpose_swap M N).trans (congrArg (fun U => frobenius U N) hM)
  unfold symmPart
  change (∑ i,∑ j,M i j * ((1/2) * (N i j + Nᵀ i j))) = _
  simp_rw [mul_add,Finset.sum_add_distrib]
  have hg (U : Matrix I I ℝ) :
      (∑ i,∑ j,M i j * ((1/2)*U i j)) = (1/2)*frobenius M U := by
    unfold frobenius
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  rw [hg,hg,h₁]
  ring

theorem symmPart_isSymm (M : Matrix I I ℝ) : (symmPart M)ᵀ = symmPart M := by
  ext i j
  change (1/2:ℝ)*(M j i+M i j)=(1/2)*(M i j+M j i)
  ring

def psdFlat : Set (Flat I) := {v | (unflatten v).PosSemidef}

theorem isClosed_psdFlat : IsClosed (psdFlat (I:=I)) := by
  let S : Set (Flat I) := ⋂ i : I, ⋂ j : I, {v | v (i,j)=v (j,i)}
  let T : Set (Flat I) := ⋂ a : I → ℝ, {v | 0 ≤ ∑ i,∑ j,a i * (v (i,j)*a j)}
  have hs : IsClosed S := isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_eq (EuclideanSpace.proj (i,j)).continuous (EuclideanSpace.proj (j,i)).continuous
  have ht : IsClosed T := isClosed_iInter fun a => by
    have hc (i j : I) : Continuous (fun v : Flat I => a i*(v (i,j)*a j)) :=
      continuous_const.mul ((EuclideanSpace.proj (i,j)).continuous.mul continuous_const)
    exact isClosed_le continuous_const (continuous_finset_sum _ fun i _ =>
      continuous_finset_sum _ fun j _ => hc i j)
  have he : psdFlat (I:=I) = S ∩ T := by
    ext v
    simp only [psdFlat,S,T,mem_setOf_eq,mem_inter_iff,mem_iInter,Matrix.PosSemidef,
      Matrix.IsHermitian,Matrix.ext_iff, Matrix.conjTranspose_apply,star_trivial,
      starRingEnd_apply,unflatten,Matrix.mulVec,dotProduct,Finset.mul_sum]
    constructor
    · rintro ⟨h,q⟩
      refine ⟨?_,q⟩
      funext i j
      have e := congrFun (congrFun h i) j
      simpa [unflatten] using e.symm
    · rintro ⟨h,q⟩
      refine ⟨?_,q⟩
      ext i j
      have e := congrFun (congrFun h i) j
      simpa [unflatten] using e.symm
  rw [he]
  exact hs.inter ht

theorem psd_dual_from_outer (M : Matrix I I ℝ) (hM : Mᵀ=M)
    (hp : ∀ S : Matrix I I ℝ, S.PosSemidef → 0 ≤ frobenius S M) :
    M.PosSemidef := by
  refine ⟨?_,fun v => ?_⟩
  · simpa [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using hM
  · let S := Matrix.vecMulVec v v
    have hS : S.PosSemidef := by
      let U : Matrix I Unit ℝ := fun i _ => v i
      have he : S=U*Uᴴ := by ext i j; simp [S,U,Matrix.mul_apply, Matrix.vecMulVec_apply]
      exact he ▸ Matrix.posSemidef_self_mul_conjTranspose U
    have hn := hp S hS
    unfold S frobenius at hn
    simp only [Matrix.vecMulVec_apply] at hn
    unfold Matrix.mulVec dotProduct
    simp_rw [star_trivial,Finset.mul_sum]
    convert hn using 1
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring

#print axioms isClosed_psdFlat
#print axioms psd_dual_from_outer
end
end RKClockHistoryDual
open scoped Matrix InnerProductSpace BigOperators
namespace RKClockHistoryDual
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def gram (p : I → H) : Matrix I I ℝ := fun i j => ⟪p i,p j⟫_ℝ

theorem gram_psd (p : I → H) : (gram p).PosSemidef := by
  refine ⟨?_,fun v => ?_⟩
  · ext i j
    simp [gram,real_inner_comm]
  · have hh := RKClockHistory.outer_pairing v p
    unfold RKClockHistory.pairing at hh
    have he : (star v ⬝ᵥ (gram p *ᵥ v)) =
        ∑ i,∑ j,v i * v j * ⟪p i,p j⟫_ℝ := by
      simp only [star_trivial,Matrix.mulVec,dotProduct,Finset.mul_sum,gram]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      ring
    rw [he,hh]
    positivity

theorem frobenius_gram_pairing (M : Matrix I I ℝ) (p : I → H) :
    frobenius M (gram p) = RKClockHistory.pairing M p := rfl

theorem gram_with_unit_of_psd (G : Matrix I I ℝ) (hG : G.PosSemidef) :
    ∃ (u : EuclideanSpace ℝ (Option I)) (p : I → EuclideanSpace ℝ (Option I)),
      ‖u‖=1 ∧ (∀ i, ⟪u,p i⟫_ℝ=0) ∧ gram p=G := by
  classical
  obtain ⟨B,rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hG
  let u : EuclideanSpace ℝ (Option I) := WithLp.toLp 2 (fun i => i.elim 1 (fun _ => 0))
  let p (j : I) : EuclideanSpace ℝ (Option I) := WithLp.toLp 2 (fun i => i.elim 0 (fun i => B i j))
  have huo : ⟪u,u⟫_ℝ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [u,dotProduct,Fintype.sum_option]
  refine ⟨u,p, ?_, ?_, ?_⟩
  · rw [real_inner_self_eq_norm_sq] at huo
    nlinarith [norm_nonneg u]
  · intro i
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [u,p,dotProduct,Fintype.sum_option]
  · ext i j
    have hh : gram p i j = ⟪p i,p j⟫_ℝ := rfl
    rw [hh,EuclideanSpace.inner_eq_star_dotProduct,Matrix.mul_apply]
    simp [p,dotProduct,Fintype.sum_option,mul_comm]

theorem frob_psd_nonneg (M G : Matrix I I ℝ) (hM : M.PosSemidef) (hG : G.PosSemidef) :
    0 ≤ frobenius M G := by
  obtain ⟨u,p,_,_,he⟩ := gram_with_unit_of_psd G hG
  rw [← he,frobenius_gram_pairing]
  exact RKClockHistory.psd_pairing M hM p

theorem frobenius_comm (M G : Matrix I I ℝ) : frobenius M G=frobenius G M := by
  simp [frobenius,mul_comm]
#print axioms gram_with_unit_of_psd
#print axioms frob_psd_nonneg
end
end RKClockHistoryDual
open scoped Matrix InnerProductSpace BigOperators
namespace RKClockHistory
open RKClockHistoryDual
noncomputable section
variable {n : ℕ}

def uniformM (A : Tableau n) : Matrix (Fin n) (Fin n) ℝ := fun i j => m A.a A.b i j

theorem uniformM_symm (A : Tableau n) : (uniformM A)ᵀ=uniformM A := by
  ext i j; simp [uniformM,m]; ring

theorem q_symm (A : Tableau n) (ρ : ℝ) (e : Edges A) : (q A ρ e)ᵀ=q A ρ e := by
  ext i j; simp [q]; ring

theorem certificate_from_nonnegative_gram
    (A : Tableau n) (ρ : ℝ) (G₀ : Matrix (Fin n) (Fin n) ℝ) (hp : G₀.PosSemidef)
    (hstrict : ∀ e, 0 < frobenius (q A ρ e) G₀)
    (h : ∀ G : Matrix (Fin n) (Fin n) ℝ, G.PosSemidef →
      (∀ e, 0 ≤ frobenius (q A ρ e) G) → 0 ≤ frobenius (uniformM A) G) :
    ∃ γ : Edges A → ℝ, (∀ e, 0 ≤ γ e) ∧ (certificate A ρ γ).PosSemidef := by
  classical
  let P : Set (Flat (Fin n)) := psdFlat
  let Q (e : Edges A) := flatten (q A ρ e)
  let ℓ : Flat (Fin n) →L[ℝ] ℝ := innerSL ℝ (flatten G₀)
  have hzero : 0 ∈ P := Matrix.PosSemidef.zero
  have hadd (a) (ha : a∈P) (b) (hb : b∈P) : a+b∈P := by
    exact Matrix.PosSemidef.add ha hb
  have hsmul (t : ℝ) (ht : 0 ≤ t) (a) (ha : a∈P) : t • a∈P := by
    exact Matrix.PosSemidef.smul ha ht
  have hℓ (a : Flat (Fin n)) (ha : a∈P) : 0 ≤ ℓ a := by
    change 0 ≤ ⟪flatten G₀,a⟫_ℝ
    rw [← flatten_unflatten a, frobenius_flat]
    exact frob_psd_nonneg G₀ (unflatten a) hp ha
  have hQ (e) : 0 < ℓ (Q e) := by
    change 0 < ⟪flatten G₀,flatten (q A ρ e)⟫_ℝ
    rw [frobenius_flat,frobenius_comm]
    exact hstrict e
  have hm : flatten (uniformM A)∈sumCone P Q := by
    apply (sumCone_dual_criterion P Q isClosed_psdFlat hzero hadd hsmul ℓ hℓ hQ _).mpr
    intro f hf hg
    let W := unflatten ((InnerProductSpace.toDual ℝ (Flat (Fin n))).symm f)
    let G := symmPart W
    have hEq (S : Matrix (Fin n) (Fin n) ℝ) (hs : Sᵀ=S) : f (flatten S) = frobenius S G := by
      have hu : ((InnerProductSpace.toDual ℝ (Flat (Fin n))).symm f) = flatten W :=
        (flatten_unflatten _).symm
      rw [← InnerProductSpace.toDual_symm_apply,hu,frobenius_flat,frobenius_comm W,
        ← frob_symmPart_right S W hs]
    have hP' (S : Matrix (Fin n) (Fin n) ℝ) (hs : S.PosSemidef) : 0 ≤ frobenius S G := by
      have ht : Sᵀ=S := by simpa [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using hs.isHermitian
      rw [← hEq _ ht]
      exact hf (flatten S) hs
    have hG : G.PosSemidef := psd_dual_from_outer G (symmPart_isSymm _) hP'
    have hq (e) : 0 ≤ frobenius (q A ρ e) G := by
      rw [← hEq _ (q_symm A ρ e)]
      exact hg e
    rw [hEq _ (uniformM_symm A)]
    exact h G hG hq
  obtain ⟨S,hS,γ,hγ,he⟩ := hm
  refine ⟨γ,hγ,?_⟩
  have hmat : certificate A ρ γ = unflatten S := by
    ext i j
    have hEq := congrArg (EuclideanSpace.proj (i,j)) he
    rw [map_add,map_sum] at hEq
    simp_rw [map_smul,smul_eq_mul] at hEq
    change uniformM A i j = S (i,j)+∑ e,γ e*q A ρ e i j at hEq
    change uniformM A i j-∑ e,γ e*q A ρ e i j=S (i,j)
    linarith
  rw [hmat]
  exact hS
#print axioms certificate_from_nonnegative_gram
end
end RKClockHistory

open Set Metric MeasureTheory Filter
namespace RKClockHistory
open RKClockHistoryDual
open scoped Matrix BigOperators InnerProductSpace ContDiff Topology
noncomputable section
variable {n : ℕ}

theorem q_on_actual_gram {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : Tableau n) (ρ : ℝ) (e : Edges A) (p : Fin n → H) :
    frobenius (q A ρ e) (gram p) =
      (ρ * ‖rayStageVec A p e.val.1-rayStageVec A p e.val.2‖)^2 -
        ‖p e.val.1-p e.val.2‖^2 := by
  rw [frobenius_gram_pairing,q_pairing,mul_pow]
  simp [rowDiff,rayStageVec,sub_smul,Finset.sum_sub_distrib]

theorem strict_gram_exists_for_reduced (A : Tableau n) (hred : ReducedKeys A) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ G : Matrix (Fin n) (Fin n) ℝ, G.PosSemidef ∧ ∀ e, 0 < frobenius (q A ρ e) G := by
  obtain ⟨p,hp,hstrict⟩ := strict_stage_witness_existing (H:=EuclideanSpace ℝ (Fin n)) A hred ρ hρ (by simp)
  refine ⟨gram p,gram_psd p,fun e => ?_⟩
  have hh := hstrict e.val.1 e.val.2 (ne_of_lt e.property.1) e.property.2
  simp only [dist_eq_norm] at hh
  rw [q_on_actual_gram]
  have h0 : 0 ≤ ‖p e.val.1-p e.val.2‖ := norm_nonneg _
  have h1 : 0 < ρ * ‖rayStageVec A p e.val.1-rayStageVec A p e.val.2‖ :=
    lt_of_le_of_lt h0 hh
  change ‖p e.val.1-p e.val.2‖ < ρ * ‖rayStageVec A p e.val.1-rayStageVec A p e.val.2‖ at hh
  nlinarith [mul_pos (sub_pos.mpr hh) (add_pos_of_pos_of_nonneg h1 h0)]

theorem fixed_step_counterexample_of_strict_gram
    (A : Tableau n) (ρ : ℝ) (hρ : 0<ρ) (t h : ℝ) (hh : 0<h)
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosSemidef)
    (hstrict : ∀ e, 0 < frobenius (q A ρ e) G) (r : Fin n → ℝ) (hr : ∀ i, r i≤0)
    (hbad : 0 < 2*h*(∑ i,A.b i*r i)-h^2*frobenius (uniformM A) G) :
    ∃ f : ℝ × EuclideanSpace ℝ (Option (Fin n)) → EuclideanSpace ℝ (Option (Fin n)),
      ∃ u : EuclideanSpace ℝ (Option (Fin n)), ‖u‖=1 ∧ ContDiff ℝ ∞ f ∧
      (∀ s x, ⟪x,f (s,x)⟫_ℝ ≤ 0) ∧
      (∀ s x y, ‖f (s,x)-f (s,y)‖ ≤ (ρ/h)*‖x-y‖) ∧
      ‖u‖ < ‖step A t h u (fun s x => f (s,x))‖ := by
  obtain ⟨u,p,hu,huo,he⟩ := gram_with_unit_of_psd G hG
  let H := EuclideanSpace ℝ (Option (Fin n))
  borelize H
  have hρh : 0<ρ/h := div_pos hρ hh
  have hstep (i j : Fin n) (hne : i≠j) (hc : A.c i=A.c j) :
      ‖p i-p j‖ < (ρ/h)*‖h • (rayStageVec A p i-rayStageVec A p j)‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hh,← mul_assoc,div_mul_cancel₀ _ (ne_of_gt hh)]
    have haux (e : Edges A) : ‖p e.val.1-p e.val.2‖ <
        ρ*‖rayStageVec A p e.val.1-rayStageVec A p e.val.2‖ := by
      have hh := hstrict e
      rw [← he,q_on_actual_gram] at hh
      nlinarith [norm_nonneg (p e.val.1-p e.val.2),mul_nonneg hρ.le
        (norm_nonneg (rayStageVec A p e.val.1-rayStageVec A p e.val.2))]
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact haux ⟨(i,j),hlt,hc⟩
    · simpa only [norm_sub_rev (p j) (p i),norm_sub_rev (rayStageVec A p j) (rayStageVec A p i)]
        using haux ⟨(j,i),hlt,hc.symm⟩
  have hbad' : 0 < 2*h*(∑ i,A.b i*r i)-h^2*pairing (uniformM A) p := by
    rw [← frobenius_gram_pairing,he]
    exact hbad
  obtain ⟨f,hfs,hF,hLip,hg⟩ := strict_gram_vectors_grow_actual_step
    (Measure.addHaar : Measure H) A t h (ρ/h) hh hρh u p r hu huo hr hstep hbad'
  exact ⟨f,u,hu,hfs,hF,hLip,hg⟩

def ActualUniform (A : Tableau n) (ρ : ℝ) : Prop :=
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (t h L : ℝ) (u : H) (f : ℝ → H → H),
    0 ≤ h → 0 ≤ L → h*L ≤ ρ →
    (∀ s x, ⟪x,f s x⟫_ℝ ≤ 0) →
    (∀ s x y, ‖f s x-f s y‖ ≤ L*‖x-y‖) →
    ‖step A t h u f‖ ≤ ‖u‖

theorem exact_uniform_criterion_for_reduced (A : Tableau n) (hred : ReducedKeys A)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ActualUniform A ρ ↔ (∀ i, 0 ≤ A.b i) ∧
      ∃ γ : Edges A → ℝ, (∀ e, 0 ≤ γ e) ∧ (certificate A ρ γ).PosSemidef := by
  classical
  constructor
  · intro hs
    obtain ⟨G₀,hG₀,hStrict⟩ := strict_gram_exists_for_reduced A hred ρ hρ
    have hNo (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosSemidef)
        (hStr : ∀ e, 0 < frobenius (q A ρ e) G) (r : Fin n → ℝ) (hr : ∀ i, r i≤0) :
        2*(∑ i,A.b i*r i) - frobenius (uniformM A) G ≤ 0 := by
      by_contra! hp
      obtain ⟨f,u,_,_,hSem,hL,hGrowth⟩ :=
        fixed_step_counterexample_of_strict_gram A ρ hρ 0 1 zero_lt_one G hG hStr r hr (by simpa using hp)
      exact (not_lt_of_ge (hs _ 0 1 ρ u (fun s x => f (s,x)) (by norm_num) hρ.le (by simp) hSem
        (fun s x y => by simpa using hL s x y))) hGrowth
    have hb (i : Fin n) : 0 ≤ A.b i := by
      by_contra! hbi
      let s : ℝ := (|frobenius (uniformM A) G₀|+1)/A.b i
      have hn : s ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by positivity) hbi.le
      let r (j : Fin n) := if j=i then s else 0
      have hr (j) : r j≤0 := by dsimp [r]; split_ifs <;> simp [hn]
      have he : (∑ j,A.b j*r j) = A.b i*s := by simp [r,mul_ite]
      have hmul : A.b i*s=|frobenius (uniformM A) G₀|+1 := by
        dsimp [s]; field_simp [ne_of_lt hbi]
      have hh := hNo G₀ hG₀ hStrict r hr
      rw [he,hmul] at hh
      linarith [le_abs_self (frobenius (uniformM A) G₀),abs_nonneg (frobenius (uniformM A) G₀)]
    refine ⟨hb,certificate_from_nonnegative_gram A ρ G₀ hG₀ hStrict ?_⟩
    intro G hG hq
    by_contra! hneg
    have hlin : Continuous (fun δ : ℝ => frobenius (uniformM A) G +
      δ*frobenius (uniformM A) G₀) := by fun_prop
    have h0 : frobenius (uniformM A) G + 0*frobenius (uniformM A) G₀ < 0 := by simpa
    have ht : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0),
      frobenius (uniformM A) G+δ*frobenius (uniformM A) G₀<0 :=
      mem_nhdsWithin_of_mem_nhds (hlin.continuousAt.eventually (Iio_mem_nhds h0))
    have hb' : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), 0<δ ∧
      frobenius (uniformM A) G+δ*frobenius (uniformM A) G₀<0 := by
      filter_upwards [self_mem_nhdsWithin,ht] with δ hd ht; exact ⟨hd,ht⟩
    obtain ⟨δ,hδ,hneg'⟩ := hb'.exists
    let G' := G + δ • G₀
    have hfrob (M : Matrix (Fin n) (Fin n) ℝ) :
        frobenius M G' = frobenius M G + δ*frobenius M G₀ := by
      unfold RKClockHistoryDual.frobenius G'
      simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib]
      congr 1
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      ring
    have hG' : G'.PosSemidef := hG.add (hG₀.smul hδ.le)
    have hStr (e) : 0 < frobenius (q A ρ e) G' := by
      rw [hfrob]
      exact add_pos_of_nonneg_of_pos (hq e) (mul_pos hδ (hStrict e))
    have hcontr := hNo G' hG' hStr (fun _ => 0) (fun _ => le_rfl)
    simp [hfrob] at hcontr
    linarith
  · rintro ⟨hb,γ,hγ,hS⟩ H _ _ _ t h L u f hh hL hcfl hSem hLip
    exact sufficient A ρ t h L u f hρ hh hL hcfl hb hSem hLip γ hγ hS
#print axioms exact_uniform_criterion_for_reduced
end
end RKClockHistory
#print axioms RKClockHistory.fixed_step_counterexample_of_strict_gram


open Filter
namespace RKClockHistory
open scoped BigOperators Matrix InnerProductSpace
abbrev Plane5 := EuclideanSpace ℝ (Fin 2)
def ac5 {n : ℕ} (A : Tableau n) (i : Fin n) : ℝ := ∑ j, A.a i j * A.c j
def triangular5 (g : ℝ → ℝ → ℝ) (t : ℝ) (u : Plane5) : Plane5 :=
  WithLp.toLp 2 ![t, g t (u 0)]
theorem stage_first_fifth {n : ℕ} (A : Tableau n) (g : ℝ → ℝ → ℝ) (h : ℝ) (i : Fin n) :
    stage A 0 h (0 : Plane5) (triangular5 g) i 0 = h^2 * ac5 A i := by
  change EuclideanSpace.proj 0 (stage A 0 h (0 : Plane5) (triangular5 g) i) = _
  rw [stage_full, map_add, map_zero, zero_add, map_smul, map_sum]
  simp [slope, triangular5, ac5, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem step_second_fifth {n : ℕ} (A : Tableau n) (g : ℝ → ℝ → ℝ) (h : ℝ) :
    step A 0 h (0 : Plane5) (triangular5 g) 1 =
      h * ∑ j, A.b j * g (A.c j * h) (h^2 * ac5 A j) := by
  change EuclideanSpace.proj 1 (step A 0 h (0 : Plane5) (triangular5 g)) = _
  rw [step, map_add, map_zero, zero_add, map_smul, map_sum]
  simp [slope, triangular5, stage_first_fifth]
#print axioms stage_first_fifth
#print axioms step_second_fifth

def orderFiveZeroStartPlane {n : ℕ} (A : Tableau n) : Prop :=
  ∀ (f : ℝ × Plane5 → Plane5) (u : ℝ → Plane5) (t : ℝ),
    ContDiff ℝ ⊤ f → f (t,u t) = 0 →
    (∀ᶠ s in nhds t, HasDerivAt u (f (s,u s)) s) →
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ h : ℝ, 0 < h → h < ε →
       ‖step A t h (u t) (fun s v => f (s,v)) - u (t+h)‖ ≤ C * h^6

theorem no_small_nonzero_monomial5 (d C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) (m : ℕ)
    (hm : m < 6) (hh : ∀ h : ℝ, 0 < h → h < ε → |d * h^m| ≤ C*h^6) : d = 0 := by
  by_contra hd
  have hp : 0 < |d| := abs_pos.mpr hd
  let h : ℝ := min (ε/2) (min 1 (|d|/(2*C)))
  have hpos : 0 < h := by dsimp [h]; positivity
  have hl : h < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have h₁ : h ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : h ≤ |d|/(2*C) := (min_le_right _ _).trans (min_le_right _ _)
  have hbound : h ^ (6-m) ≤ h := by
    conv_rhs => rw [← pow_one h]
    exact pow_le_pow_of_le_one (le_of_lt hpos) h₁ (by omega)
  have hw := hh h hpos hl
  rw [abs_mul, abs_of_pos (pow_pos hpos _), show (6:ℕ) = (6-m)+m by omega, pow_add, ← mul_assoc] at hw
  have hh' := le_of_mul_le_mul_right hw (pow_pos hpos _)
  have he : C * h ≤ |d| / 2 := by
    have eps := (le_div_iff₀ (by positivity : 0 < 2*C)).mp h₂
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hbound (le_of_lt hC)]

noncomputable def plane5Mk (x y : ℝ) : Plane5 :=
  x • (WithLp.toLp 2 ![1,0] : Plane5) + y • (WithLp.toLp 2 ![0,1] : Plane5)

@[simp] theorem plane5Mk_first (x y : ℝ) : plane5Mk x y 0 = x := by simp [plane5Mk]
@[simp] theorem plane5Mk_second (x y : ℝ) : plane5Mk x y 1 = y := by simp [plane5Mk]

theorem plane5Mk_eq (x y : ℝ) : plane5Mk x y = WithLp.toLp 2 ![x,y] := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  funext i; fin_cases i <;> simp

theorem hasDerivAt_plane5Mk {x y : ℝ → ℝ} {dx dy t : ℝ}
    (hx : HasDerivAt x dx t) (hy : HasDerivAt y dy t) :
    HasDerivAt (fun s => plane5Mk (x s) (y s)) (plane5Mk dx dy) t := by
  exact (hx.smul_const _).add (hy.smul_const _)

theorem plane_exact_tester5 (h : ℝ) : HasDerivAt (fun x : ℝ => x^2/2) h h := by
  convert ((hasDerivAt_id h).pow 2).div_const 2 using 1 <;> simp [id] <;> ring

theorem plane_order_tester5 {n : ℕ} (A : Tableau n) (horder : orderFiveZeroStartPlane A)
    (g : ℝ → ℝ → ℝ) (y : ℝ → ℝ) (m : ℕ) (hm : m < 6) (d : ℝ)
    (hfg : ContDiff ℝ ⊤ (fun (w : ℝ × Plane5) => plane5Mk w.1 (g w.1 (w.2 0))))
    (hg0 : g 0 0 = 0) (hy0 : y 0 = 0) (hy : ∀ t, HasDerivAt y (g t (t^2/2)) t)
    (hmodel : ∀ h, (h * ∑ j, A.b j * g (A.c j * h) (h^2 * ac5 A j)) - y h = d * h^m) :
    d = 0 := by
  let f : ℝ × Plane5 → Plane5 := fun w => plane5Mk w.1 (g w.1 (w.2 0))
  let u : ℝ → Plane5 := fun s => plane5Mk (s^2/2) (y s)
  have hdu s : HasDerivAt u (f (s,u s)) s := by
    simpa [u,f] using hasDerivAt_plane5Mk (plane_exact_tester5 s) (hy s)
  obtain ⟨C, ε, hC, hε, hB⟩ := horder f u 0 hfg (by simp [f,u,hg0,hy0,plane5Mk]) (Filter.Eventually.of_forall hdu)
  have hu : u 0 = 0 := by simp [u,hy0,plane5Mk]
  have hf : (fun s v => f (s,v)) = triangular5 g := by
    funext s v; simp [f,triangular5,plane5Mk_eq]
  apply no_small_nonzero_monomial5 d C ε hC hε m hm
  intro h hp hl
  specialize hB h hp hl
  rw [hu,hf,zero_add] at hB
  have hb := PiLp.norm_apply_le (step A 0 h (0 : Plane5) (triangular5 g) - u h) (1 : Fin 2)
  change ‖step A 0 h (0 : Plane5) (triangular5 g) 1 - u h 1‖ ≤ _ at hb
  rw [step_second_fifth] at hb
  simpa only [u,plane5Mk_second,hmodel,Real.norm_eq_abs] using hb.trans hB

theorem actual_order_five_conditions {n : ℕ} (A : Tableau n)
    (ho : orderFiveZeroStartPlane A) :
    (∑ i, A.b i * A.c i) = 1/2 ∧
    (∑ i, A.b i * A.c i * ac5 A i) = 1/8 ∧
    (∑ i, A.b i * (ac5 A i - (A.c i)^2/2)^2) = 0 := by
  have cproj : ContDiff ℝ ⊤ (fun w : ℝ × Plane5 => w.2 0) := by
    change ContDiff ℝ ⊤ (fun w : ℝ × Plane5 => EuclideanSpace.proj 0 w.2)
    fun_prop
  refine ⟨?_, ?_, ?_⟩
  · apply sub_eq_zero.mp
    apply plane_order_tester5 A ho (fun t _ => t) (fun t => t^2/2) 2 (by decide)
    · unfold plane5Mk; fun_prop
    · norm_num
    · norm_num
    · intro t
      exact plane_exact_tester5 t
    · intro h
      rw [sub_mul, Finset.sum_mul, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro j _
        ring
      · ring
  · apply sub_eq_zero.mp
    apply plane_order_tester5 A ho (fun t z => t*z) (fun t => t^4/8) 4 (by decide)
    · unfold plane5Mk; fun_prop
    · norm_num
    · norm_num
    · intro t
      convert ((hasDerivAt_id t).pow 4).div_const 8 using 1 <;> simp [id] <;> ring
    · intro h
      rw [sub_mul, Finset.sum_mul, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro j _
        ring
      · ring
  · apply plane_order_tester5 A ho (fun t z => (z-t^2/2)^2) (fun _ => 0) 5 (by decide)
    · unfold plane5Mk; fun_prop
    · norm_num
    · rfl
    · intro t
      simpa using (hasDerivAt_const t (0:ℝ))
    · intro h
      rw [sub_zero, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
#print axioms actual_order_five_conditions

theorem pairing_real_eq_mulVec5 {I : Type*} [Fintype I] (D : Matrix I I ℝ) (x : I → ℝ) :
    pairing D x = x ⬝ᵥ (D *ᵥ x) := by
  unfold pairing Matrix.mulVec dotProduct
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem real_psd_kernel5 {I : Type*} [Fintype I] [DecidableEq I]
    (S : Matrix I I ℝ) (hS : S.PosSemidef) (x : I → ℝ) (hx : pairing S x = 0) :
    S *ᵥ x = 0 := by
  obtain ⟨B,hB⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hS
  rw [pairing_real_eq_mulVec5, hB, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec] at hx
  have H : B *ᵥ x = 0 := by
    rw [Matrix.vecMul_conjTranspose, star_trivial] at hx
    exact dotProduct_self_eq_zero.mp hx
  rw [hB, ← Matrix.mulVec_mulVec,H, Matrix.mulVec_zero]

theorem m_pairing_real5 {n : ℕ} (A : Tableau n) (x : Fin n → ℝ) :
    pairing (fun i j => m A.a A.b i j) x =
      2 * (∑ i, A.b i * x i * ∑ j, A.a i j * x j) - (∑ i, A.b i * x i)^2 := by
  have hi (a b : ℝ) : ⟪a,b⟫_ℝ = a*b := by
    simp [RCLike.inner_apply, starRingEnd_apply, mul_comm]
  unfold pairing m
  simp_rw [hi, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hh : (∑ i, ∑ j, A.b i * A.a i j * (x i*x j)) =
      ∑ i, A.b i * x i * ∑ j, A.a i j * x j := by
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    ring
  have hs : (∑ i, ∑ j, A.b j * A.a j i * (x i*x j)) =
       ∑ i, ∑ j, A.b i * A.a i j * (x i*x j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  have ht : (∑ i, ∑ j, A.b i * A.b j * (x i*x j)) = (∑ i, A.b i*x i)^2 := by
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    ring
  rw [hs,hh,ht]
  ring

theorem rowDiff_dot5 {n : ℕ} (A : Tableau n) (e : Edges A) (x : Fin n → ℝ) :
    (∑ i, rowDiff A e i * x i) =
      (∑ i, A.a e.val.1 i * x i) - (∑ i, A.a e.val.2 i * x i) := by
  simp [rowDiff,sub_mul,Finset.sum_sub_distrib]

theorem basisDiff_dot5 {n : ℕ} (A : Tableau n) (e : Edges A) (x : Fin n → ℝ) :
    (∑ i, basisDiff A e i * x i) = x e.val.1 - x e.val.2 := by
  simp [basisDiff, sub_mul, Finset.sum_sub_distrib, ite_mul]

theorem zero_energy_edge5 {n : ℕ} (A : Tableau n) (ρ : ℝ) (hρ : 0 < ρ)
    (γ : Edges A → ℝ) (hγ : ∀ e, 0 ≤ γ e) (x : Fin n → ℝ)
    (hxd : ∀ e, 0 < γ e → x e.val.1 = x e.val.2)
    (hS : 0 ≤ pairing (certificate A ρ γ) x)
    (hx : pairing (fun i j => m A.a A.b i j) x = 0) :
    pairing (certificate A ρ γ) x = 0 ∧
    ∀ e, 0 < γ e → (∑ j, A.a e.val.1 j * x j) = ∑ j, A.a e.val.2 j * x j := by
  classical
  have he (e : Edges A) : γ e * pairing (q A ρ e) x =
      γ e * (ρ^2 * ‖∑ i, rowDiff A e i * x i‖^2) := by
    by_cases hh : 0 < γ e
    · rw [q_pairing, hxd e hh]; simp [smul_eq_mul]
    · have hz : γ e = 0 := le_antisymm (le_of_not_gt hh) (hγ e)
      simp [hz]
  have hn (e : Edges A) : 0 ≤ γ e * pairing (q A ρ e) x := by
    rw [he]; exact mul_nonneg (hγ e) (by positivity)
  have h := certificate_pairing A ρ γ x
  rw [hx] at h
  have hs : (∑ e, γ e * pairing (q A ρ e) x) = 0 := by
    linarith [Finset.sum_nonneg (fun e (_ : e ∈ Finset.univ) => hn e)]
  refine ⟨by linarith,fun e hge => ?_⟩
  have hc : γ e * pairing (q A ρ e) x ≤ ∑ e', γ e' * pairing (q A ρ e') x :=
    Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) => hn i) (Finset.mem_univ e)
  rw [hs,he,rowDiff_dot5] at hc
  by_contra hne
  have hp : 0 < γ e * (ρ ^ 2 * ‖(∑ j, A.a e.val.1 j * x j) - (∑ j, A.a e.val.2 j * x j)‖ ^ 2) := by
    exact mul_pos hge (mul_pos (pow_pos hρ _) (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) _))
  linarith

theorem cert_mulVec_eq_m5 {n : ℕ} (A : Tableau n) (ρ : ℝ) (γ : Edges A → ℝ)
    (x : Fin n → ℝ) (hx : ∀ e, 0 < γ e → x e.val.1 = x e.val.2)
    (ha : ∀ e, 0 < γ e → (∑ j, A.a e.val.1 j * x j) = ∑ j, A.a e.val.2 j * x j)
    (hg : ∀ e, 0 ≤ γ e) (i : Fin n) :
    ((certificate A ρ γ) *ᵥ x) i = ∑ j, m A.a A.b i j * x j := by
  unfold Matrix.mulVec dotProduct certificate
  simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm (f := fun j e => γ e * (q A ρ e i j * x j))]
  have hzero : ∀ e : Edges A, (∑ j, γ e * (q A ρ e i j * x j)) = 0 := by
    intro e
    by_cases he : 0 < γ e
    · have hd : (∑ j, basisDiff A e j * x j) = 0 :=
        (basisDiff_dot5 A e x).trans (sub_eq_zero.mpr (hx e he))
      have hr : (∑ j, rowDiff A e j * x j) = 0 :=
        (rowDiff_dot5 A e x).trans (sub_eq_zero.mpr (ha e he))
      calc
        _ = γ e * (ρ^2 * rowDiff A e i * (∑ j, rowDiff A e j * x j)
            - basisDiff A e i * (∑ j, basisDiff A e j * x j)) := by
          rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
            Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j _
          simp only [q]
          ring
        _ = 0 := by rw [hr,hd]; ring
    · have hz : γ e = 0 := le_antisymm (le_of_not_gt he) (hg e)
      simp [hz]
  simp [hzero]

theorem m_action_on_weight_zero5 {n : ℕ} (A : Tableau n) (x : Fin n → ℝ)
    (hx : ∀ j, A.b j * x j = 0) (i : Fin n) :
    (∑ j, m A.a A.b i j * x j) = A.b i * ∑ j, A.a i j * x j := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold m
  calc
    (A.b i * A.a i j + A.b j * A.a j i - A.b i * A.b j) * x j =
        A.b i * (A.a i j * x j) + (A.a j i - A.b i) * (A.b j*x j) := by ring
    _ = _ := by rw [hx j]; ring


def sentinelMask5 {n : ℕ} (o : Option (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i => if o = some i then 0 else 1

theorem mask_vec5 {n : ℕ} (o : Option (Fin n)) (x : Fin n → ℝ) :
    (sentinelMask5 o) *ᵥ x = fun i => if o = some i then 0 else x i := by
  funext i
  by_cases hi : o = some i <;> simp [sentinelMask5,Matrix.mulVec_diagonal,hi]

theorem mask_pairing5 {n : ℕ} (o : Option (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (hx : ∀ i, o = some i → x i = 0) :
    pairing ((sentinelMask5 o) * S * (sentinelMask5 o)) x = pairing S x := by
  have hfix : (sentinelMask5 o) *ᵥ x = x := by
    rw [mask_vec5]
    funext i
    by_cases hi : o = some i <;> simp [hi,hx]
  rw [pairing_real_eq_mulVec5,pairing_real_eq_mulVec5,← Matrix.mulVec_mulVec,hfix,
    ← Matrix.mulVec_mulVec, mask_vec5]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : o = some i <;> simp [hi,hx]

theorem no_order_five_psd_certificate_with_sentinel {n : ℕ} (A : Tableau n)
    (ho : orderFiveZeroStartPlane A) (ρ : ℝ) (hp : 0 < ρ)
    (hb : ∀ i, 0 ≤ A.b i) (γ : Edges A → ℝ) (hg : ∀ e, 0 ≤ γ e)
    (o : Option (Fin n)) (hz : ∀ i, o = some i → A.c i = 0 ∧ A.b i = 0) :
    ¬ ((sentinelMask5 o) * (certificate A ρ γ) * (sentinelMask5 o)).PosSemidef := by
  classical
  intro hS
  obtain ⟨h1,h2,h3⟩ := actual_order_five_conditions A ho
  let C := A.c
  let R := ac5 A
  have hc (e : Edges A) (he : 0 < γ e) : C e.val.1 = C e.val.2 := e.property.2
  have hCm : pairing (fun i j => m A.a A.b i j) C = 0 := by
    rw [m_pairing_real5]
    change 2 * (∑ i, A.b i * A.c i * ac5 A i) - (∑ i, A.b i * A.c i)^2 = 0
    rw [h1,h2]; norm_num
  have cert_nonneg (x : Fin n → ℝ) (hx : ∀ i, o = some i → x i = 0) :
      0 ≤ pairing (certificate A ρ γ) x := by
    rw [← mask_pairing5 o _ x hx]
    exact psd_pairing _ hS x
  have hr : ∀ e, 0 < γ e → R e.val.1 = R e.val.2 :=
    (zero_energy_edge5 A ρ hp γ hg C hc (cert_nonneg C (fun i hi => (hz i hi).1)) hCm).2
  let D (i j : Fin n) : Prop := ∃ e : Edges A,
    0 < γ e ∧ e.val.1 = i ∧ e.val.2 = j
  let B := Relation.EqvGen D
  have foldB (F : Fin n → ℝ) (hF : ∀ e, 0 < γ e → F e.val.1 = F e.val.2)
      {i j} (hij : B i j) : F i = F j := by
    induction hij with
    | rel i j h => obtain ⟨e,he,rfl,rfl⟩ := h; exact hF e he
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ hi hj => exact hi.trans hj
  let active (i : Fin n) : Prop := ∃ j, B j i ∧ 0 < A.b j
  have hclass (i j : Fin n) (hij : B i j) : active i ↔ active j := by
    constructor
    · rintro ⟨k,hk,hb⟩
      exact ⟨k,Relation.EqvGen.trans _ _ _ hk hij,hb⟩
    · rintro ⟨k,hk,hb⟩
      exact ⟨k,Relation.EqvGen.trans _ _ _ hk (Relation.EqvGen.symm _ _ hij),hb⟩
  have hactive (i : Fin n) (hi : 0 < A.b i) : active i := ⟨i,Relation.EqvGen.refl _,hi⟩
  have hrshape (i : Fin n) (hi : active i) : R i = (C i)^2/2 := by
    obtain ⟨j,hij,hbj⟩ := hi
    rw [← foldB C hc hij, ← foldB R hr hij]
    have upper := Finset.single_le_sum
      (fun k (_ : k ∈ Finset.univ) => mul_nonneg (hb k)
        (sq_nonneg (ac5 A k - A.c k ^ 2 / 2))) (Finset.mem_univ j)
    rw [h3] at upper
    by_contra hh
    have hpos := mul_pos hbj (sq_pos_of_ne_zero (sub_ne_zero.mpr hh))
    exact (not_lt_of_ge upper) hpos
  let v (i : Fin n) : ℝ := if active i then 0 else C i
  have hvd (e : Edges A) (he : 0 < γ e) : v e.val.1 = v e.val.2 := by
    have hij : B e.val.1 e.val.2 := Relation.EqvGen.rel _ _ ⟨e,he,rfl,rfl⟩
    simp [v, hclass _ _ hij, hc e he]
  have hbv (i : Fin n) : A.b i * v i = 0 := by
    by_cases hi : 0 < A.b i
    · simp [v,hactive i hi]
    · have hz : A.b i = 0 := le_antisymm (le_of_not_gt hi) (hb i)
      simp [hz]
  have hvm : pairing (fun i j => m A.a A.b i j) v = 0 := by
    rw [m_pairing_real5]
    simp [hbv]
  have hv0 (i : Fin n) (hi : o = some i) : v i = 0 := by
    simp [v, C, (hz i hi).1]
  obtain ⟨hvs,hva⟩ := zero_energy_edge5 A ρ hp γ hg v hvd (cert_nonneg v hv0) hvm
  have hkernel := real_psd_kernel5 _ hS v ((mask_pairing5 o _ v hv0).trans hvs)
  have hvfix : (sentinelMask5 o) *ᵥ v = v := by
    rw [mask_vec5]; funext i
    by_cases hi : o = some i <;> simp [hi,hv0]
  rw [← Matrix.mulVec_mulVec,hvfix,← Matrix.mulVec_mulVec,mask_vec5] at hkernel
  have avzero (i : Fin n) (hbi : 0 < A.b i) : (∑ j, A.a i j * v j) = 0 := by
    have hi : o ≠ some i := fun hi => (ne_of_gt hbi) (hz i hi).2
    have hh := congrFun hkernel i
    simp only [if_neg hi,Pi.zero_apply] at hh
    rw [cert_mulVec_eq_m5 A ρ γ v hvd hva hg, m_action_on_weight_zero5 A v hbv] at hh
    exact (mul_eq_zero.mp hh).resolve_left (ne_of_gt hbi)
  let good := (Finset.univ : Finset (Fin n)).filter fun i => active i ∧ C i ≠ 0
  have hgood : good.Nonempty := by
    by_contra he
    have hz (i : Fin n) : A.b i * A.c i = 0 := by
      by_cases hbi : 0 < A.b i
      · have hi : C i = 0 := by
          by_contra hc0
          exact he ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hactive _ hbi,hc0⟩⟩
        simp [C] at hi
        simp [hi]
      · have hi : A.b i = 0 := le_antisymm (le_of_not_gt hbi) (hb i)
        simp [hi]
    simp [hz] at h1
  let i := good.min' hgood
  have hai := (Finset.mem_filter.mp (good.min'_mem hgood)).2
  obtain ⟨j,hji,hjb⟩ := hai.1
  have heq : R i = ∑ k, A.a i k * v k := by
    unfold R ac5
    apply Finset.sum_congr rfl
    intro k _
    by_cases ha : active k
    · by_cases hk : C k = 0
      · simp [v,ha,← show C k = A.c k from rfl,hk]
      · have hki : k ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,hk⟩
        have hik : i ≤ k := good.min'_le k hki
        rw [A.explicit i k hik]
        simp
    · simp [v,ha,C]
  rw [← foldB (fun i => ∑ j, A.a i j * v j) hva hji,avzero j hjb] at heq
  rw [hrshape i hai.1] at heq
  exact hai.2 (by nlinarith)
theorem no_order_five_psd_certificate {n : ℕ} (A : Tableau n)
    (ho : orderFiveZeroStartPlane A) (ρ : ℝ) (hp : 0 < ρ)
    (hb : ∀ i, 0 ≤ A.b i) (γ : Edges A → ℝ) (hg : ∀ e, 0 ≤ γ e) :
    ¬ (certificate A ρ γ).PosSemidef := by
  have hh := no_order_five_psd_certificate_with_sentinel A ho ρ hp hb γ hg none (by simp)
  simpa [sentinelMask5] using hh

def classicalOrderAtLeastFivePlane {n : ℕ} (A : Tableau n) : Prop :=
  ∀ (f : ℝ × Plane5 → Plane5) (u : ℝ → Plane5) (t : ℝ),
    ContDiff ℝ ⊤ f →
    (∀ᶠ s in nhds t, HasDerivAt u (f (s,u s)) s) →
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ h : ℝ, 0 < h → h < ε →
       ‖step A t h (u t) (fun s v => f (s,v)) - u (t+h)‖ ≤ C * h^6

theorem no_classical_order_five_uniform_certificate {n : ℕ} (A : Tableau n)
    (ho : classicalOrderAtLeastFivePlane A) (ρ : ℝ) (hp : 0 < ρ)
    (hb : ∀ i, 0 ≤ A.b i) (γ : Edges A → ℝ) (hg : ∀ e, 0 ≤ γ e) :
    ¬ (certificate A ρ γ).PosSemidef :=
  no_order_five_psd_certificate A (fun f u t hf _ hu => ho f u t hf hu) ρ hp hb γ hg

theorem sentinel_stage_sample_zero {n : ℕ} (A : Tableau n) (s : Fin n)
    (hc : A.c s = 0) (ha : ∀ j, A.a s j = 0) (t h : ℝ) (u : Plane5)
    (f : ℝ → Plane5 → Plane5) (hf : f t u = 0) :
    slope A t h u f s = 0 := by
  unfold slope
  rw [hc,stage_full]
  simpa [ha] using hf

#print axioms no_order_five_psd_certificate
#print axioms no_classical_order_five_uniform_certificate
#print axioms sentinel_stage_sample_zero
#print axioms no_order_five_psd_certificate_with_sentinel
end RKClockHistory

namespace RKClockHistory
open scoped BigOperators
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ}

def mergeOne (A : Tableau (n+1)) (p : Fin (n+1)) (r : Fin n)
    (hr : p.succAbove r < p) : Tableau n where
  a i j := A.a (p.succAbove i) (p.succAbove j) +
    if j = r then A.a (p.succAbove i) p else 0
  b i := A.b (p.succAbove i) + if i = r then A.b p else 0
  c i := A.c (p.succAbove i)
  explicit i j hij := by
    have hij' : i ≤ j := hij
    have hs : p.succAbove i ≤ p.succAbove j := by
      change (p.succAbove i).val ≤ (p.succAbove j).val
      unfold Fin.succAbove
      split_ifs <;> simp only [Fin.coe_castSucc, Fin.val_succ, Fin.lt_def] at * <;> omega
    rw [A.explicit _ _ hs]
    split_ifs with hj
    · subst j
      rw [A.explicit _ _ (le_trans hs hr.le), add_zero]
    · rw [add_zero]

theorem merge_sum (p : Fin (n+1)) (r : Fin n) (a : Fin (n+1) → ℝ)
    (k : Fin (n+1) → E) (hk : k p = k (p.succAbove r)) :
    (∑ j : Fin n, (a (p.succAbove j) + (if j = r then a p else 0)) •
      k (p.succAbove j)) = ∑ j : Fin (n+1), a j • k j := by
  classical
  rw [Fin.sum_univ_succAbove _ p]
  simp [add_smul, Finset.sum_add_distrib, ite_smul, hk, add_comm]

theorem mergeOne_stages (A : Tableau (n+1)) (p : Fin (n+1)) (r : Fin n)
    (hr : p.succAbove r < p) (hc : A.c p = A.c (p.succAbove r))
    (ha : A.a p = A.a (p.succAbove r))
    (t h : ℝ) (u : E) (f : ℝ → E → E) :
    ∀ i, stage (mergeOne A p r hr) t h u f i = stage A t h u f (p.succAbove i) := by
  let B := mergeOne A p r hr
  let k := slope A t h u f
  have hk : k p = k (p.succAbove r) := by
    change f (t + A.c p * h) (stage A t h u f p) =
      f (t + A.c (p.succAbove r) * h) (stage A t h u f (p.succAbove r))
    rw [stage_full, stage_full, hc, ha]
  intro i
  apply (measure (fun i : Fin n => i.val)).wf.induction i
  intro i ih
  change stage B t h u f i = _
  rw [stage_full, stage_full]
  congr 2
  calc
    (∑ j, B.a i j • slope B t h u f j) = ∑ j, B.a i j • k (p.succAbove j) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j.val < i.val
      · have hh : slope B t h u f j = k (p.succAbove j) := by
          unfold slope k
          rw [ih j hj]
          rfl
        rw [hh]
      · rw [B.explicit _ _ (Nat.le_of_not_gt hj), zero_smul, zero_smul]
    _ = _ := merge_sum p r (A.a (p.succAbove i)) k hk

theorem mergeOne_step (A : Tableau (n+1)) (p : Fin (n+1)) (r : Fin n)
    (hr : p.succAbove r < p) (hc : A.c p = A.c (p.succAbove r))
    (ha : A.a p = A.a (p.succAbove r))
    (t h : ℝ) (u : E) (f : ℝ → E → E) :
    step (mergeOne A p r hr) t h u f = step A t h u f := by
  have hk : slope A t h u f p = slope A t h u f (p.succAbove r) := by
    unfold slope
    rw [stage_full, stage_full, hc, ha]
  unfold step
  congr 2
  have hp (j : Fin n) : slope (mergeOne A p r hr) t h u f j =
      slope A t h u f (p.succAbove j) := by
    unfold slope
    rw [mergeOne_stages A p r hr hc ha]
    rfl
  simp_rw [hp]
  exact merge_sum p r A.b _ hk

theorem exists_reduced_same_step (A : Tableau n) :
    ∃ (m : ℕ) (_ : m ≤ n) (B : Tableau m),
      (∀ i j, i < j → B.c i = B.c j → B.a i ≠ B.a j) ∧
      (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        (t h : ℝ) (u : E) (f : ℝ → E → E), step B t h u f = step A t h u f) := by
  classical
  induction n with
  | zero =>
    exact ⟨0, le_rfl, A, fun i => Fin.elim0 i, fun _ _ _ _ _ _ _ => rfl⟩
  | succ n ih =>
    by_cases hA : ∀ i j, i < j → A.c i = A.c j → A.a i ≠ A.a j
    · exact ⟨n+1, le_rfl, A, hA, fun _ _ _ _ _ _ _ => rfl⟩
    · push_neg at hA
      obtain ⟨i, j, hij, hc, ha⟩ := hA
      obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq (ne_of_lt hij)
      have hlt : j.succAbove r < j := hr ▸ hij
      rw [← hr] at hc ha
      obtain ⟨m, hmn, B, hred, hs⟩ := ih (mergeOne A j r hlt)
      refine ⟨m, Nat.le_succ_of_le hmn, B, hred, ?_⟩
      intro H _ _ t h u f
      rw [hs H t h u f, mergeOne_step A j r hlt hc.symm ha.symm]

#print axioms mergeOne_stages
#print axioms mergeOne_step
#print axioms exists_reduced_same_step
end
end RKClockHistory


namespace RKClockHistory
noncomputable section
variable {n : ℕ}

theorem exact_uniform_criterion_all_tableaux (A : Tableau n) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ (m : ℕ) (_ : m ≤ n) (B : Tableau m),
      ReducedKeys B ∧
      (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        (t h : ℝ) (u : H) (f : ℝ → H → H), step B t h u f = step A t h u f) ∧
      (ActualUniform A ρ ↔ (∀ i, 0 ≤ B.b i) ∧
        ∃ γ : Edges B → ℝ, (∀ e, 0 ≤ γ e) ∧ (certificate B ρ γ).PosSemidef) := by
  obtain ⟨m, hm, B, hB, hStep⟩ := exists_reduced_same_step A
  have hred : ReducedKeys B := by
    intro i j hij hc ha
    rcases lt_or_gt_of_ne hij with h | h
    · exact hB i j h hc ha
    · exact hB j i h hc.symm ha.symm
  refine ⟨m,hm,B,hred,hStep,?_⟩
  have hu : ActualUniform A ρ ↔ ActualUniform B ρ := by
    constructor
    · intro hu H _ _ _ t h L u f hh hL hf hs hp
      rw [hStep H t h u f]
      exact hu H t h L u f hh hL hf hs hp
    · intro hu H _ _ _ t h L u f hh hL hf hs hp
      rw [← hStep H t h u f]
      exact hu H t h L u f hh hL hf hs hp
  exact hu.trans (exact_uniform_criterion_for_reduced B hred ρ hρ)

theorem no_uniform_method_of_classical_order_five (A : Tableau n)
    (ρ : ℝ) (hρ : 0 < ρ) (ho : classicalOrderAtLeastFivePlane A) :
    ¬ActualUniform A ρ := by
  obtain ⟨m,_,B,_,hStep,hiff⟩ := exact_uniform_criterion_all_tableaux A ρ hρ
  have hbo : classicalOrderAtLeastFivePlane B := by
    intro f u t hf hd
    obtain ⟨C,ε,hC,hε,h⟩ := ho f u t hf hd
    refine ⟨C,ε,hC,hε,?_⟩
    intro x hx hx'
    rw [hStep Plane5]
    exact h x hx hx'
  intro hu
  obtain ⟨hb,γ,hγ,hcert⟩ := hiff.mp hu
  exact no_classical_order_five_uniform_certificate B hbo ρ hρ hb γ hγ hcert

#print axioms exact_uniform_criterion_all_tableaux
#print axioms no_uniform_method_of_classical_order_five
end
end RKClockHistory

open scoped Matrix BigOperators InnerProductSpace
namespace RKClockHistoryDual
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
def canonicalGroundUnit (I : Type*) [Fintype I] : EuclideanSpace ℝ (Option I) :=
  WithLp.toLp 2 (fun i => i.elim 1 (fun _ => 0))

theorem gram_with_canonical_unit_of_psd (G : Matrix I I ℝ) (hG : G.PosSemidef) :
    ∃ (p : I → EuclideanSpace ℝ (Option I)),
      ‖canonicalGroundUnit I‖=1 ∧ (∀ i, ⟪canonicalGroundUnit I,p i⟫_ℝ=0) ∧ gram p=G := by
  classical
  obtain ⟨B,rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hG
  let u := canonicalGroundUnit I
  let p (j : I) : EuclideanSpace ℝ (Option I) := WithLp.toLp 2 (fun i => i.elim 0 (fun i => B i j))
  have huo : ⟪u,u⟫_ℝ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [u,canonicalGroundUnit,dotProduct,Fintype.sum_option]
  refine ⟨p, ?_, ?_, ?_⟩
  · rw [real_inner_self_eq_norm_sq] at huo
    nlinarith [norm_nonneg u]
  · intro i
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [u,p,canonicalGroundUnit,dotProduct,Fintype.sum_option]
  · ext i j
    have hh : gram p i j = ⟪p i,p j⟫_ℝ := rfl
    rw [hh,EuclideanSpace.inner_eq_star_dotProduct,Matrix.mul_apply]
    simp [p,dotProduct,Fintype.sum_option,mul_comm]

end
end RKClockHistoryDual
open Filter Set Metric
open scoped BigOperators InnerProductSpace NNReal Topology
namespace RKClockHistory
noncomputable section
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
theorem every_small_amplitude_has_actual_instability_samples
    (A : Tableau n) (t h Λ : ℝ) (hh : 0 < h) (hΛ : 0 < Λ)
    (u : H) (p : Fin n → H) (r : Fin n → ℝ) (hu : ‖u‖=1)
    (horth : ∀ i, ⟪u,p i⟫_ℝ=0) (hr : ∀ i, r i≤0)
    (hstrict : ∀ i j, i≠j → A.c i=A.c j →
      ‖p i-p j‖ < Λ*‖h • (rayStageVec A p i-rayStageVec A p j)‖)
    (hbad : 0 < 2*h*(∑ i,A.b i*r i)-h^2*pairing (fun i j => m A.a A.b i j) p) :
    ∃ (L : ℝ≥0) (R B : ℝ), (L:ℝ) < Λ ∧ 0 < R ∧ 0 < B ∧
      ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < δ ∧
        (∀ i, ‖witnessSlope A h u p r δ i‖ ≤ δ*B) ∧
        (∀ i, dist (witnessState A h u p r δ i) u < 1/4) ∧
        (∀ i, ⟪witnessState A h u p r δ i,witnessSlope A h u p r δ i⟫_ℝ = δ^2*r i) ∧
        (∀ i j, i ≠ j → t+A.c i*h=t+A.c j*h →
          δ*R ≤ dist (witnessState A h u p r δ i) (witnessState A h u p r δ j)) ∧
        (∀ i j, t+A.c i*h=t+A.c j*h →
          dist (witnessSlope A h u p r δ i) (witnessSlope A h u p r δ j) ≤
          (L:ℝ)*dist (witnessState A h u p r δ i) (witnessState A h u p r δ j)) ∧
        ‖u‖ < ‖u+h • ∑ i,A.b i • witnessSlope A h u p r δ i‖ := by
  classical
  let X (δ : ℝ) := witnessState A h u p r δ
  let K (δ : ℝ) := witnessSlope A h u p r δ
  let V (δ : ℝ) := normalizedSlope A h u p r δ
  let Z (δ : ℝ) (i j : Fin n) := h • (rayStageVec A (V δ) i-rayStageVec A (V δ) j)
  let D (δ : ℝ) (i : Fin n) := 1+h*δ^2*∑ j,A.a i j*radialAmplitude A h (dissNumerator A h p r) δ j
  let F := {e : Fin n × Fin n // e.1 ≠ e.2 ∧ A.c e.1 = A.c e.2}
  have hV (i) : ContinuousAt (fun δ => V δ i) 0 := normalizedSlope_cont A h u p r i
  have hK (i) : ContinuousAt (fun δ => K δ i) 0 := by
    simp_rw [K,witnessSlope_normalize]
    exact continuousAt_id.smul (hV i)
  have hX (i) : ContinuousAt (fun δ => X δ i) 0 := by
    unfold X witnessState
    exact continuousAt_const.add ((ca_finite_sum _ 0 (fun j =>
      continuousAt_const.smul (hK j))).const_smul h)
  have hX0 (i) : X 0 i=u := by simp [X,witnessState,witnessSlope]
  have hD (i) : ContinuousAt (fun δ => D δ i) 0 := by
    apply continuousAt_const.add ((by fun_prop : ContinuousAt (fun δ : ℝ => h*δ^2) 0).mul _)
    exact ca_finite_sum _ 0 (fun j => continuousAt_const.mul (radialAmplitude_cont A h _ j))
  have hZ (i j) : ContinuousAt (fun δ => Z δ i j) 0 := by
    unfold Z rayStageVec
    exact ((ca_finite_sum _ 0 (fun k => continuousAt_const.smul (hV k))).sub
      (ca_finite_sum _ 0 (fun k => continuousAt_const.smul (hV k)))).const_smul h
  have hv0 : V 0=p := funext (normalizedSlope_zero A h u p r)
  have hL_each (e : F) : ∀ᶠ L' : ℝ in nhdsWithin Λ (Set.Iio Λ),
      ‖p e.val.1-p e.val.2‖ < L' * ‖Z 0 e.val.1 e.val.2‖ := by
    have hc : Continuous (fun L' : ℝ => L' * ‖Z 0 e.val.1 e.val.2‖) := by fun_prop
    have hh' : ‖p e.val.1-p e.val.2‖ < Λ * ‖Z 0 e.val.1 e.val.2‖ := by
      simpa [Z,hv0] using hstrict e.val.1 e.val.2 e.property.1 e.property.2
    exact mem_nhdsWithin_of_mem_nhds (hc.continuousAt.eventually (Ioi_mem_nhds hh'))
  have hL_pack : ∀ᶠ L' : ℝ in nhdsWithin Λ (Set.Iio Λ),
      0 < L' ∧ L'<Λ ∧ ∀ e : F, ‖p e.val.1-p e.val.2‖ < L' * ‖Z 0 e.val.1 e.val.2‖ := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hΛ),self_mem_nhdsWithin,
      Filter.eventually_all.mpr hL_each] with L' h0 h1 hp
    exact ⟨h0,h1,hp⟩
  obtain ⟨L',hL0,hL1,hLt⟩ := hL_pack.exists
  let L : ℝ≥0 := ⟨L',le_of_lt hL0⟩
  have hZpos (e : F) : 0 < ‖Z 0 e.val.1 e.val.2‖ := by
    by_contra! hn
    exact (not_lt_of_ge (norm_nonneg _)) ((hLt e).trans_le (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hL0) hn))
  have hRe_each (e : F) : ∀ᶠ R' : ℝ in nhdsWithin 0 (Set.Ioi 0),
      R' < ‖Z 0 e.val.1 e.val.2‖ :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hZpos e))
  have hR_pack : ∀ᶠ R' : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0 < R' ∧ ∀ e : F, R' < ‖Z 0 e.val.1 e.val.2‖ := by
    filter_upwards [self_mem_nhdsWithin,Filter.eventually_all.mpr hRe_each] with R' hp h
    exact ⟨hp,h⟩
  obtain ⟨R',hR0,hRz⟩ := hR_pack.exists
  have hZev (e : F) : ∀ᶠ δ : ℝ in nhds 0,
      R' < ‖Z δ e.val.1 e.val.2‖ ∧
      ‖V δ e.val.1 - V δ e.val.2‖ < (L:ℝ)*‖Z δ e.val.1 e.val.2‖ := by
    have hz := (hZ e.val.1 e.val.2).norm
    have hl := ((hV e.val.1).sub (hV e.val.2)).norm
    exact (hz.eventually (Ioi_mem_nhds (hRz e))).and
      (hl.eventually_lt ((continuousAt_const (y := (L:ℝ))).mul hz) (by simpa [hv0,L] using hLt e))
  let B₀ := 1+∑ i, ‖p i‖
  have hB0 : 0 < B₀ := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun i _ => norm_nonneg _)
  have hVev (i : Fin n) : ∀ᶠ δ : ℝ in nhds 0, ‖V δ i‖ < B₀ := by
    have hh := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => norm_nonneg (p j)) (Finset.mem_univ i)
    have h0 : ‖V 0 i‖ < B₀ := by rw [hv0]; dsimp [B₀]; linarith
    exact (hV i).norm.eventually (Iio_mem_nhds h0)
  have hXev (i : Fin n) : ∀ᶠ δ : ℝ in nhds 0, dist (X δ i) u < 1/4 :=
    ((hX i).dist continuousAt_const).eventually (Iio_mem_nhds (by change dist (X 0 i) u < _; rw [hX0,dist_self]; norm_num))
  have hDev (i : Fin n) : ∀ᶠ δ : ℝ in nhds 0, D δ i ≠ 0 :=
    (hD i).eventually (isOpen_ne.mem_nhds (by simp [D] : D 0 i ≠ 0))
  have hGev := normalizedGrowth_positive A h u p r hu horth hbad
  refine ⟨L,R',B₀,hL1,hR0,hB0,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Filter.eventually_all.mpr hZev),
    mem_nhdsWithin_of_mem_nhds (Filter.eventually_all.mpr hVev),
    mem_nhdsWithin_of_mem_nhds (Filter.eventually_all.mpr hXev),
    mem_nhdsWithin_of_mem_nhds (Filter.eventually_all.mpr hDev),hGev] with δ hδ hz hv hx hd hG
  have hre (i : Fin n) : ⟪X δ i,K δ i⟫_ℝ = δ^2*r i :=
    witnessDissipation_exact A h u p r hu horth δ i (hd i)
  have hseptime (i j : Fin n) (he : t+A.c i*h=t+A.c j*h) : A.c i=A.c j :=
    mul_right_cancel₀ (ne_of_gt hh) (add_left_cancel he)
  have hsep (i j : Fin n) (he : t+A.c i*h=t+A.c j*h) (hne : i≠j) :
      δ*R' ≤ dist (X δ i) (X δ j) := by
    have hs := (hz ⟨(i,j),hne,hseptime i j he⟩).1
    rw [dist_eq_norm,witnessState_normalize_diff,norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
    exact mul_le_mul_of_nonneg_left (le_of_lt hs) (le_of_lt hδ)
  have hcmp (i j : Fin n) (he : t+A.c i*h=t+A.c j*h) :
      dist (K δ i) (K δ j) ≤ (L:ℝ)*dist (X δ i) (X δ j) := by
    by_cases hn : i=j
    · rw [hn,dist_self,dist_self,mul_zero]
    · have hs := (hz ⟨(i,j),hn,hseptime i j he⟩).2
      have hk (i : Fin n) : K δ i=δ • V δ i := witnessSlope_normalize A h u p r δ i
      have hXd : X δ i-X δ j=δ • Z δ i j := witnessState_normalize_diff A h u p r δ i j
      rw [dist_eq_norm,dist_eq_norm,hk i,hk j,← smul_sub,hXd,norm_smul,norm_smul,
        Real.norm_eq_abs,abs_of_pos hδ]
      calc
        _ ≤ δ*((L:ℝ)*‖Z δ i j‖) := mul_le_mul_of_nonneg_left hs.le hδ.le
        _ = _ := by ring
  have hqb (i : Fin n) : ‖K δ i‖ ≤ δ*B₀ := by
    change ‖witnessSlope A h u p r δ i‖ ≤ _
    rw [witnessSlope_normalize,norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
    exact mul_le_mul_of_nonneg_left (hv i).le hδ.le
  exact ⟨hδ,hqb,hx,hre,fun i j hne he => hsep i j he hne,hcmp,hG⟩


end
end RKClockHistory


namespace RKClockHistoryExt
open scoped BigOperators ContDiff NNReal
open Set Metric
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

theorem smooth_exact_sample_correction
    {I : Type*} [Fintype I] [DecidableEq I]
    (p e : I → H) (r E : ℝ) (hr : 0 < r) (he : ∀ i, ‖e i‖ ≤ E)
    (hsep : ∀ i j, i ≠ j → r ≤ dist (p i) (p j))
    (ψ : ContDiffBump (0:H)) (hOut : ψ.rOut = 1)
    (K : ℝ≥0) (hψ : LipschitzWith K ψ) :
    ∃ C : H → H, ContDiff ℝ ∞ C ∧
      (∀ i, C (p i) = e i) ∧
      (∀ x, ‖C x‖ ≤ (Fintype.card I : ℝ)*E) ∧
      (∀ x y, ‖C x-C y‖ ≤ (Fintype.card I : ℝ)*E*((K:ℝ)/r)*‖x-y‖) := by
  let χ (i : I) := bumpAtScale ψ r (p i)
  let C (x : H) : H := ∑ i, χ i x • e i
  refine ⟨C,?_,?_,?_,?_⟩
  · apply ContDiff.sum
    intro i _
    exact (ψ.contDiff.comp (contDiff_const.smul (contDiff_id.sub contDiff_const))).smul contDiff_const
  · intro i
    dsimp [C]
    rw [Finset.sum_eq_single i]
    · have hi : χ i (p i) = 1 := by
        dsimp [χ,bumpAtScale]
        rw [sub_self,smul_zero]
        exact ψ.one_of_mem_closedBall (mem_closedBall_self (le_of_lt ψ.rIn_pos))
      simp [hi]
    · intro j _ hji
      have h : χ j (p i) = 0 := by
        apply ψ.zero_of_le_dist
        rw [hOut,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
          ← div_eq_inv_mul,le_div_iff₀ hr,one_mul,← dist_eq_norm]
        exact hsep i j hji.symm
      simp [h]
    · simp
  · intro x
    calc
      ‖C x‖ ≤ ∑ i, ‖χ i x • e i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : I, E := by
        apply Finset.sum_le_sum
        intro i _
        have h0 : 0 ≤ χ i x := ψ.nonneg
        have h1 : χ i x ≤ 1 := ψ.le_one
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h0]
        exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans (by simpa using he i)
      _ = _ := by simp
  · intro x y
    have hdiff : C x-C y = ∑ i, (χ i x-χ i y) • e i := by
      simp [C,sub_smul,Finset.sum_sub_distrib]
    rw [hdiff]
    calc
      _ ≤ ∑ i, ‖(χ i x-χ i y) • e i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : I, E*((K:ℝ)/r)*‖x-y‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul,Real.norm_eq_abs]
        have he' : |χ i x-χ i y| ≤ (K:ℝ)/r*‖x-y‖ := by
          have ht := hψ.dist_le_mul (r⁻¹ • (x-p i)) (r⁻¹ • (y-p i))
          rw [Real.dist_eq,dist_eq_norm,← smul_sub,sub_sub_sub_cancel_right,norm_smul,
            Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)] at ht
          change |χ i x-χ i y| ≤ _ at ht
          calc
            _ ≤ (K:ℝ)*(r⁻¹*‖x-y‖) := ht
            _ = _ := by ring
        calc
          _ ≤ ((K:ℝ)/r*‖x-y‖)*E :=
            mul_le_mul he' (he i) (norm_nonneg _) (by positivity)
          _ = _ := by ring
      _ = _ := by simp; ring

end
end RKClockHistoryExt

namespace RKClockHistoryExt
open scoped BigOperators InnerProductSpace ContDiff NNReal
open Set Metric MeasureTheory
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
theorem smooth_exact_semibounded_slice_with_optional_anchor
    {I : Type*} [Fintype I] [DecidableEq I]
    (μ : Measure H) [μ.IsAddHaarMeasure]
    (u : H) (hu : ‖u‖=1) (CT : ℝ≥0) (hC : LipschitzWith CT (sampleProjection u))
    (p q : I → H) (L : ℝ≥0) (B r R ε : ℝ) (hB : 0 ≤ B)
    (hr : 0 < r) (hR : 0 ≤ R) (hε : 0 < ε)
    (hnear : ∀ i, dist (p i) u ≤ 1/4) (hball : ∀ i, ‖p i‖+r ≤ R)
    (hsep : ∀ i j, i ≠ j → r ≤ dist (p i) (p j))
    (anchor : Option I) (ha0 : ∀ i, anchor = some i → p i = u ∧ q i = 0)
    (hqnorm : ∀ i, ‖q i‖ ≤ B) (hsem : ∀ i, ⟪p i,q i⟫_ℝ ≤ 0)
    (hpair : ∀ i j, dist (q i) (q j) ≤ (L:ℝ)*dist (p i) (p j))
    (ψ : ContDiffBump (0:H)) (hOut : ψ.rOut=1) (K : ℝ≥0) (hψ : LipschitzWith K ψ) :
    ∃ g : H → H, ContDiff ℝ ∞ g ∧
      (∀ x, ⟪x,g x⟫_ℝ ≤ 0) ∧ (∀ i, g (p i)=q i) ∧ (∀ i, anchor = some i → g u = 0) ∧
      ∀ x y, ‖g x-g y‖ ≤
        ((L:ℝ) + (Fintype.card I : ℝ)*(2*(L:ℝ)*ε)*((K:ℝ)/r) +
          (CT:ℝ)*(2*B+(Fintype.card I : ℝ)*(2*(L:ℝ)*ε)) + (∑ i, -⟪p i,q i⟫_ℝ/‖p i‖^2)*(1+R*(K:ℝ)/r))*‖x-y‖ := by
  classical
  let T := sampleProjection u
  obtain ⟨hTc,_,hTnorm,hTorth,hTsample⟩ := sampleProjection_structure u hu
  have hp : Function.Injective p := by
    intro i j hij
    by_contra hn
    have hh := hsep i j hn
    rw [hij, dist_self] at hh
    linarith
  let s := Set.range p
  let f (x : H) := if h : x ∈ s then q (Classical.choose h) else 0
  have hfi (i : I) : f (p i) = q i := by
    have hm : p i ∈ s := mem_range_self _
    change (if h : p i ∈ s then q (Classical.choose h) else 0) = q i
    rw [dif_pos hm]
    congr 1
    exact hp (Classical.choose_spec hm)
  have fL : LipschitzOnWith L f s :=
    LipschitzOnWith.of_dist_le_mul (fun x hx y hy => by
      obtain ⟨i,rfl⟩ := hx
      obtain ⟨j,rfl⟩ := hy
      simpa only [hfi] using hpair i j)
  obtain ⟨v,hv,hve⟩ := kirszbraun_on_hilbert_proper s f L fL
  obtain ⟨cl,hcl, hclnorm, hcle⟩ := exists_bounded_nonexpansive_retraction (E:=H) B hB
  let w := cl ∘ v
  have hw : LipschitzWith L w := by simpa [w,one_mul] using hcl.comp hv
  have hwi (i : I) : w (p i) = q i := by
    have hvi := hve (mem_range_self i)
    rw [hfi] at hvi
    simp [w,hvi,hcle _ (hqnorm i)]
  obtain ⟨a,has,hal,hae,han⟩ := smooth_lipschitz_approx μ w L hw ε hε B (fun x => hclnorm _)
  let d (i : I) := -⟪p i,q i⟫_ℝ/‖p i‖^2
  have hdn (i : I) : 0 ≤ d i := div_nonneg (neg_nonneg.mpr (hsem i)) (sq_nonneg _)
  obtain ⟨b,hbs,hbo,hbe,hbl⟩ :=
    scaled_radial_data p d hdn ψ hOut K hψ r R hr hR hball hsep

  let shift := anchor.elim (0 : H) (fun _ => a u)
  let e (i : I) := q i - (a (p i)-shift)
  let E := 2*(L:ℝ)*ε
  have hsh : ‖shift‖ ≤ (L:ℝ)*ε := by
    cases ho : anchor with
    | none => simp [shift,ho]; positivity
    | some j =>
      obtain ⟨hp,hq⟩ := ha0 j ho
      have h := hae (p j)
      rw [hwi j,hq,hp,dist_zero_right] at h
      simpa [shift,ho] using h
  have hshB : ‖shift‖ ≤ B := by
    cases ho : anchor with
    | none => simpa [shift,ho] using hB
    | some j => simpa [shift,ho] using han u
  have he (i : I) : ‖e i‖ ≤ E := by
    have h := hae (p i)
    rw [hwi i,dist_eq_norm] at h
    have hh : e i = -(a (p i)-q i)+shift := by dsimp [e]; abel
    rw [hh]
    exact (norm_add_le _ _).trans (by rw [norm_neg]; dsimp [E]; linarith [hsh])
  obtain ⟨W,hWs,hWe,hWn,hWl⟩ := smooth_exact_sample_correction p e r E hr he hsep ψ hOut K hψ
  let v (x : H) := a x-shift+W x
  have hvs : ContDiff ℝ ∞ v := (has.sub contDiff_const).add hWs
  have hvn (x : H) : ‖v x‖ ≤ 2*B+(Fintype.card I : ℝ)*E :=
    (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (by linarith [han x,hshB])) (hWn x))
  have hvl (x y : H) : ‖v x-v y‖ ≤ ((L:ℝ)+(Fintype.card I : ℝ)*E*((K:ℝ)/r))*‖x-y‖ := by
    have hh : v x-v y = (a x-a y)+(W x-W y) := by dsimp [v]; abel
    rw [hh,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (by simpa [dist_eq_norm] using hal.dist_le_mul x y) (hWl x y))
  let g (x : H) := T x (v x) + b x
  have hg (i : I) : g (p i)=q i := by
    have hvi : v (p i)=q i := by dsimp [v]; rw [hWe]; dsimp [e]; abel
    dsimp [g]
    rw [hvi,hTsample _ (hnear i),hbe i]
    simp only [d,neg_div,neg_smul]
    abel
  refine ⟨g,(hTc.clm_apply hvs).add hbs,?_,hg,?_,?_⟩
  · intro x
    simp only [g,inner_add_right,T,hTorth,zero_add]
    exact hbo x
  · intro j hj
    obtain ⟨hp,hq⟩ := ha0 j hj
    simpa [hp,hq] using hg j
  · intro x y
    have hh : g x-g y = T x (v x-v y) + (T x-T y) (v y) + (b x-b y) := by
      dsimp [g]
      simp only [map_sub,ContinuousLinearMap.sub_apply]
      abel
    have e₁ : ‖T x (v x-v y)‖ ≤ ((L:ℝ)+(Fintype.card I : ℝ)*E*((K:ℝ)/r))*‖x-y‖ := by
      refine ((T x).le_opNorm _).trans ((mul_le_mul_of_nonneg_right (hTnorm x) (norm_nonneg _)).trans ?_)
      simpa using hvl x y
    have e₂ : ‖(T x-T y) (v y)‖ ≤ (CT:ℝ)*(2*B+(Fintype.card I : ℝ)*E)*‖x-y‖ := by
      have ht : ‖T x-T y‖ ≤ (CT:ℝ)*‖x-y‖ := by simpa [T,dist_eq_norm] using hC.dist_le_mul x y
      exact ((T x-T y)).le_opNorm _ |>.trans
        ((mul_le_mul ht (hvn y) (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring)))
    rw [hh]
    calc
      _ ≤ ‖T x (v x-v y)‖ + ‖(T x-T y) (v y)‖ + ‖b x-b y‖ :=
        (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
      _ ≤ _ := (add_le_add (add_le_add e₁ e₂) (hbl x y)).trans_eq (by dsimp only [E,d]; ring)

#print axioms smooth_exact_semibounded_slice_with_optional_anchor
end
end RKClockHistoryExt

namespace RKClockHistoryExt
open scoped ContDiff InnerProductSpace
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem multiply_cutoff_at_anchor
    (g : H → H) (φ : H → ℝ) (u : H) (L K r : ℝ)
    (hL : 0 ≤ L) (hK : 0 ≤ K) (hr : 0 < r)
    (hgu : g u = 0) (hv : ∀ x y, ‖g x-g y‖ ≤ L*‖x-y‖)
    (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (hφL : ∀ x y, |φ x-φ y| ≤ (K/r)*‖x-y‖)
    (hφout : ∀ x y, r ≤ ‖x-u‖ → r ≤ ‖y-u‖ → φ x = φ y) :
    ∀ x y, ‖φ x • g x-φ y • g y‖ ≤ (L+K*L)*‖x-y‖ := by
  have hbound (x : H) : ‖g x‖ ≤ L*‖x-u‖ := by simpa [hgu] using hv x u
  have hone (x y : H) (hy : ‖y-u‖ ≤ r) :
      ‖φ x • g x-φ y • g y‖ ≤ (L+K*L)*‖x-y‖ := by
    have h : φ x • g x-φ y • g y =
        φ x • (g x-g y)+(φ x-φ y) • g y := by simp [smul_sub,sub_smul] <;> abel
    rw [h]
    calc
      _ ≤ ‖φ x • (g x-g y)‖+‖(φ x-φ y) • g y‖ := norm_add_le _ _
      _ ≤ L*‖x-y‖+((K/r)*‖x-y‖)*(L*r) := by
        apply add_le_add
        · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hφ x).1]
          exact (mul_le_mul_of_nonneg_right (hφ x).2 (norm_nonneg _)).trans (by simpa using hv x y)
        · rw [norm_smul,Real.norm_eq_abs]
          exact mul_le_mul (hφL x y)
            ((hbound y).trans (mul_le_mul_of_nonneg_left hy hL)) (norm_nonneg _) (by positivity)
      _ = _ := by field_simp [ne_of_gt hr] <;> ring
  intro x y
  by_cases hy : ‖y-u‖ ≤ r
  · exact hone x y hy
  · by_cases hx : ‖x-u‖ ≤ r
    · simpa [norm_sub_rev] using hone y x hx
    · have heq := hφout x y (le_of_lt (lt_of_not_ge hx)) (le_of_lt (lt_of_not_ge hy))
      rw [heq,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hφ y).1]
      calc
        _ ≤ L*‖x-y‖ := (mul_le_mul_of_nonneg_right (hφ y).2 (norm_nonneg _)).trans (by simpa using hv x y)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)

end
end RKClockHistoryExt

#print axioms RKClockHistoryExt.multiply_cutoff_at_anchor


namespace RKClockHistoryExt
open scoped ContDiff NNReal InnerProductSpace
open Set Metric
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

theorem radial_window_scaled (ψ : ContDiffBump (0:H))
    (hIn : ψ.rIn = 1/2) (hOut : ψ.rOut = 1)
    (K : ℝ≥0) (hψ : LipschitzWith K ψ) (u : H) (r : ℝ) (hr : 0 < r) :
    ∃ φ : H → ℝ, ContDiff ℝ ∞ φ ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      (∀ x, ‖x-u‖ ≤ r/2 → φ x=1) ∧ (∀ x, r ≤ ‖x-u‖ → φ x=0) ∧
      ∀ x y, |φ x-φ y| ≤ ((K:ℝ)/r)*‖x-y‖ := by
  let φ := bumpAtScale ψ r u
  refine ⟨φ,ψ.contDiff.comp (contDiff_const.smul (contDiff_id.sub contDiff_const)),
    fun x => ⟨ψ.nonneg,ψ.le_one⟩,?_,?_,?_⟩
  · intro x hx
    apply ψ.one_of_mem_closedBall
    rw [mem_closedBall,dist_zero_right,hIn,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
      ← div_eq_inv_mul,div_le_iff₀ hr]
    exact hx.trans_eq (by ring)
  · intro x hx
    apply ψ.zero_of_le_dist
    rw [hOut,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
      ← div_eq_inv_mul,le_div_iff₀ hr,one_mul]
    exact hx
  · intro x y
    have ht := hψ.dist_le_mul (r⁻¹ • (x-u)) (r⁻¹ • (y-u))
    rw [Real.dist_eq,dist_eq_norm,← smul_sub,sub_sub_sub_cancel_right,norm_smul,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)] at ht
    change |φ x-φ y| ≤ _ at ht
    exact ht.trans (le_of_eq (by ring))


end
end RKClockHistoryExt


open scoped BigOperators InnerProductSpace ContDiff NNReal
open Set Metric MeasureTheory
namespace RKClockHistoryExt
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
[MeasurableSpace H] [BorelSpace H]
theorem scaled_radial_data_with_sup
    {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → H) (a : I → ℝ) (ha : ∀ i, 0 ≤ a i)
    (ψ : ContDiffBump (0 : H)) (hOut : ψ.rOut = 1)
    (K : ℝ≥0) (hψ : LipschitzWith K ψ)
    (r R : ℝ) (hr : 0 < r) (hR : 0 ≤ R)
    (hball : ∀ i, ‖p i‖+r ≤ R)
    (hsep : ∀ i j, i ≠ j → r ≤ dist (p i) (p j)) :
    ∃ b : H → H, ContDiff ℝ ∞ b ∧ (∀ x, ⟪x,b x⟫_ℝ ≤ 0) ∧
      (∀ i, b (p i) = -(a i • p i)) ∧
      (∀ x, ‖b x‖ ≤ R*(∑ i,a i)) ∧
      ∀ x y, ‖b x-b y‖ ≤ ((∑ i,a i)*(1+R*(K:ℝ)/r))*‖x-y‖ := by
  let χ (i : I) := bumpAtScale ψ r (p i)
  have h0 (i : I) (x : H) : 0 ≤ χ i x := ψ.nonneg
  have h1 (i : I) (x : H) : χ i x ≤ 1 := ψ.le_one
  have hC : 0 ≤ (K:ℝ)/r := div_nonneg K.2 (le_of_lt hr)
  have hb (i : I) (x : H) (hx : χ i x ≠ 0) : ‖x‖ ≤ R := by
    have he : ‖r⁻¹ • (x-p i)‖ < 1 := by
      have hsu : r⁻¹ • (x-p i) ∈ Function.support ψ := hx
      rwa [ψ.support_eq,hOut,mem_ball,dist_zero_right] at hsu
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)] at he
    have hn : ‖x-p i‖ < r := by
      rw [← div_eq_inv_mul,div_lt_iff₀ hr,one_mul] at he
      exact he
    have ht := norm_add_le (x-p i) (p i)
    rw [sub_add_cancel] at ht
    linarith [hball i]
  have hl (i : I) (x y : H) : |χ i x-χ i y| ≤ (K:ℝ)/r*‖x-y‖ := by
    have hh := hψ.dist_le_mul (r⁻¹ • (x-p i)) (r⁻¹ • (y-p i))
    change |χ i x-χ i y| ≤ _ 
    rw [Real.dist_eq,dist_eq_norm,← smul_sub,sub_sub_sub_cancel_right,norm_smul,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)] at hh
    calc
      _ ≤ (K:ℝ)*(r⁻¹*‖x-y‖) := hh
      _ = _ := by ring
  let b (x : H) := -(∑ i, (a i * χ i x) • x)
  refine ⟨b,?_, ?_, ?_, ?_,?_⟩
  · have hs (i : I) : ContDiff ℝ ∞ (χ i) :=
      ψ.contDiff.comp (contDiff_const.smul (contDiff_id.sub contDiff_const))
    exact (ContDiff.sum (fun i (_ : i ∈ Finset.univ) =>
      (contDiff_const.mul (hs i)).smul contDiff_id)).neg
  · intro x
    dsimp [b]
    rw [inner_neg_right,inner_sum,neg_nonpos]
    apply Finset.sum_nonneg
    intro i _
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
    exact mul_nonneg (mul_nonneg (ha i) (h0 i x)) (sq_nonneg _)
  · intro i
    dsimp [b]
    congr 1
    rw [Finset.sum_eq_single i]
    · have hh : χ i (p i) = 1 := by
        dsimp [χ,bumpAtScale]
        rw [sub_self,smul_zero]
        exact ψ.one_of_mem_closedBall (mem_closedBall_self (le_of_lt ψ.rIn_pos))
      simp [hh]
    · intro j _ hji
      have hh : χ j (p i) = 0 := by
        apply ψ.zero_of_le_dist
        rw [hOut,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
          ← div_eq_inv_mul,le_div_iff₀ hr,one_mul,← dist_eq_norm]
        exact hsep i j hji.symm
      simp [hh]
    · simp
  · intro x
    dsimp [b]
    rw [norm_neg, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    by_cases hzero : χ i x = 0
    · simp [hzero,mul_nonneg hR (ha i)]
    · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (ha i) (h0 i x))]
      have hc : a i * χ i x ≤ a i := by simpa using mul_le_mul_of_nonneg_left (h1 i x) (ha i)
      exact (mul_le_mul hc (hb i x hzero) (norm_nonneg _) (ha i)).trans (le_of_eq (mul_comm _ _))
  · intro x y
    have he : b x-b y = -(∑ i, a i • (χ i x • x-χ i y • y)) := by
      dsimp [b]
      simp_rw [smul_sub,Finset.sum_sub_distrib,← mul_smul]
      abel
    rw [he,norm_neg]
    calc
      _ ≤ ∑ i, ‖a i • (χ i x • x - χ i y • y)‖ := norm_sum_le _ _
      _ ≤ ∑ i, a i*((1+R*((K:ℝ)/r))*‖x-y‖) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (ha i)]
        exact mul_le_mul_of_nonneg_left (radial_bump_lipschitz _ _ _ hC hR (h0 i) (h1 i) (hb i) (hl i) x y) (ha i)
      _ = _ := by rw [← Finset.sum_mul]; ring

theorem smooth_exact_semibounded_slice_with_sup
    {I : Type*} [Fintype I] [DecidableEq I]
    (μ : Measure H) [μ.IsAddHaarMeasure]
    (u : H) (hu : ‖u‖=1) (CT : ℝ≥0) (hC : LipschitzWith CT (sampleProjection u))
    (p q : I → H) (L : ℝ≥0) (B r R ε : ℝ) (hB : 0 ≤ B)
    (hr : 0 < r) (hR : 0 ≤ R) (hε : 0 < ε)
    (hnear : ∀ i, dist (p i) u ≤ 1/4) (hball : ∀ i, ‖p i‖+r ≤ R)
    (hsep : ∀ i j, i ≠ j → r ≤ dist (p i) (p j))
    (anchor : Option I) (ha0 : ∀ i, anchor = some i → p i = u ∧ q i = 0)
    (hqnorm : ∀ i, ‖q i‖ ≤ B) (hsem : ∀ i, ⟪p i,q i⟫_ℝ ≤ 0)
    (hpair : ∀ i j, dist (q i) (q j) ≤ (L:ℝ)*dist (p i) (p j))
    (ψ : ContDiffBump (0:H)) (hOut : ψ.rOut=1) (K : ℝ≥0) (hψ : LipschitzWith K ψ) :
    ∃ g : H → H, ContDiff ℝ ∞ g ∧
      (∀ x, ⟪x,g x⟫_ℝ ≤ 0) ∧ (∀ i, g (p i)=q i) ∧ (∀ i, anchor = some i → g u = 0) ∧
      (∀ x, ‖g x‖ ≤ 2*B+(Fintype.card I : ℝ)*(2*(L:ℝ)*ε) +
        R*(∑ i,-⟪p i,q i⟫_ℝ/‖p i‖^2)) ∧
      ∀ x y, ‖g x-g y‖ ≤
        ((L:ℝ) + (Fintype.card I : ℝ)*(2*(L:ℝ)*ε)*((K:ℝ)/r) +
          (CT:ℝ)*(2*B+(Fintype.card I : ℝ)*(2*(L:ℝ)*ε)) + (∑ i, -⟪p i,q i⟫_ℝ/‖p i‖^2)*(1+R*(K:ℝ)/r))*‖x-y‖ := by
  classical
  let T := sampleProjection u
  obtain ⟨hTc,_,hTnorm,hTorth,hTsample⟩ := sampleProjection_structure u hu
  have hp : Function.Injective p := by
    intro i j hij
    by_contra hn
    have hh := hsep i j hn
    rw [hij, dist_self] at hh
    linarith
  let s := Set.range p
  let f (x : H) := if h : x ∈ s then q (Classical.choose h) else 0
  have hfi (i : I) : f (p i) = q i := by
    have hm : p i ∈ s := mem_range_self _
    change (if h : p i ∈ s then q (Classical.choose h) else 0) = q i
    rw [dif_pos hm]
    congr 1
    exact hp (Classical.choose_spec hm)
  have fL : LipschitzOnWith L f s :=
    LipschitzOnWith.of_dist_le_mul (fun x hx y hy => by
      obtain ⟨i,rfl⟩ := hx
      obtain ⟨j,rfl⟩ := hy
      simpa only [hfi] using hpair i j)
  obtain ⟨v,hv,hve⟩ := kirszbraun_on_hilbert_proper s f L fL
  obtain ⟨cl,hcl, hclnorm, hcle⟩ := exists_bounded_nonexpansive_retraction (E:=H) B hB
  let w := cl ∘ v
  have hw : LipschitzWith L w := by simpa [w,one_mul] using hcl.comp hv
  have hwi (i : I) : w (p i) = q i := by
    have hvi := hve (mem_range_self i)
    rw [hfi] at hvi
    simp [w,hvi,hcle _ (hqnorm i)]
  obtain ⟨a,has,hal,hae,han⟩ := smooth_lipschitz_approx μ w L hw ε hε B (fun x => hclnorm _)
  let d (i : I) := -⟪p i,q i⟫_ℝ/‖p i‖^2
  have hdn (i : I) : 0 ≤ d i := div_nonneg (neg_nonneg.mpr (hsem i)) (sq_nonneg _)
  obtain ⟨b,hbs,hbo,hbe,hbn,hbl⟩ :=
    scaled_radial_data_with_sup p d hdn ψ hOut K hψ r R hr hR hball hsep

  let shift := anchor.elim (0 : H) (fun _ => a u)
  let e (i : I) := q i - (a (p i)-shift)
  let E := 2*(L:ℝ)*ε
  have hsh : ‖shift‖ ≤ (L:ℝ)*ε := by
    cases ho : anchor with
    | none => simp [shift,ho]; positivity
    | some j =>
      obtain ⟨hp,hq⟩ := ha0 j ho
      have h := hae (p j)
      rw [hwi j,hq,hp,dist_zero_right] at h
      simpa [shift,ho] using h
  have hshB : ‖shift‖ ≤ B := by
    cases ho : anchor with
    | none => simpa [shift,ho] using hB
    | some j => simpa [shift,ho] using han u
  have he (i : I) : ‖e i‖ ≤ E := by
    have h := hae (p i)
    rw [hwi i,dist_eq_norm] at h
    have hh : e i = -(a (p i)-q i)+shift := by dsimp [e]; abel
    rw [hh]
    exact (norm_add_le _ _).trans (by rw [norm_neg]; dsimp [E]; linarith [hsh])
  obtain ⟨W,hWs,hWe,hWn,hWl⟩ := smooth_exact_sample_correction p e r E hr he hsep ψ hOut K hψ
  let v (x : H) := a x-shift+W x
  have hvs : ContDiff ℝ ∞ v := (has.sub contDiff_const).add hWs
  have hvn (x : H) : ‖v x‖ ≤ 2*B+(Fintype.card I : ℝ)*E :=
    (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (by linarith [han x,hshB])) (hWn x))
  have hvl (x y : H) : ‖v x-v y‖ ≤ ((L:ℝ)+(Fintype.card I : ℝ)*E*((K:ℝ)/r))*‖x-y‖ := by
    have hh : v x-v y = (a x-a y)+(W x-W y) := by dsimp [v]; abel
    rw [hh,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (by simpa [dist_eq_norm] using hal.dist_le_mul x y) (hWl x y))
  let g (x : H) := T x (v x) + b x
  have hg (i : I) : g (p i)=q i := by
    have hvi : v (p i)=q i := by dsimp [v]; rw [hWe]; dsimp [e]; abel
    dsimp [g]
    rw [hvi,hTsample _ (hnear i),hbe i]
    simp only [d,neg_div,neg_smul]
    abel
  refine ⟨g,(hTc.clm_apply hvs).add hbs,?_,hg,?_,?_,?_⟩
  · intro x
    simp only [g,inner_add_right,T,hTorth,zero_add]
    exact hbo x
  · intro j hj
    obtain ⟨hp,hq⟩ := ha0 j hj
    simpa [hp,hq] using hg j
  · intro x
    have hTv : ‖T x (v x)‖ ≤ ‖v x‖ := by
      exact ((T x).le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right (hTnorm x) (norm_nonneg (v x)))
    exact (norm_add_le _ _).trans (add_le_add (hTv.trans (hvn x)) (hbn x))
  · intro x y
    have hh : g x-g y = T x (v x-v y) + (T x-T y) (v y) + (b x-b y) := by
      dsimp [g]
      simp only [map_sub,ContinuousLinearMap.sub_apply]
      abel
    have e₁ : ‖T x (v x-v y)‖ ≤ ((L:ℝ)+(Fintype.card I : ℝ)*E*((K:ℝ)/r))*‖x-y‖ := by
      refine ((T x).le_opNorm _).trans ((mul_le_mul_of_nonneg_right (hTnorm x) (norm_nonneg _)).trans ?_)
      simpa using hvl x y
    have e₂ : ‖(T x-T y) (v y)‖ ≤ (CT:ℝ)*(2*B+(Fintype.card I : ℝ)*E)*‖x-y‖ := by
      have ht : ‖T x-T y‖ ≤ (CT:ℝ)*‖x-y‖ := by simpa [T,dist_eq_norm] using hC.dist_le_mul x y
      exact ((T x-T y)).le_opNorm _ |>.trans
        ((mul_le_mul ht (hvn y) (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring)))
    rw [hh]
    calc
      _ ≤ ‖T x (v x-v y)‖ + ‖(T x-T y) (v y)‖ + ‖b x-b y‖ :=
        (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
      _ ≤ _ := (add_le_add (add_le_add e₁ e₂) (hbl x y)).trans_eq (by dsimp only [E,d]; ring)

end
end RKClockHistoryExt



namespace RKClockHistoryExt
open Set Metric MeasureTheory
open scoped BigOperators InnerProductSpace ContDiff NNReal
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]

theorem exact_compact_clock_slice_family
    {I : Type*} [Fintype I] (μ : Measure H) [μ.IsAddHaarMeasure]
    (u : H) (hu : ‖u‖=1) (CT : ℝ≥0) (hC : LipschitzWith CT (sampleProjection u))
    (τ : I → ℝ) (p q : I → H)
    (L : ℝ≥0) (B r R ε Λ M : ℝ) (hB : 0 ≤ B) (hr : 0 < r) (hR : 0 ≤ R) (hε : 0 < ε)
    (hnear : ∀ i, dist (p i) u ≤ 1/4) (hball : ∀ i, ‖p i‖+r ≤ R)
    (hsep : ∀ i j, τ i=τ j → i ≠ j → r ≤ dist (p i) (p j))
    (hqnorm : ∀ i, ‖q i‖ ≤ B) (hsem : ∀ i, ⟪p i,q i⟫_ℝ ≤ 0)
    (hpair : ∀ i j, τ i=τ j → dist (q i) (q j) ≤ (L:ℝ)*dist (p i) (p j))
    (ψ : ContDiffBump (0:H)) (hIn : ψ.rIn=1/2) (hOut : ψ.rOut=1)
    (K : ℝ≥0) (hψ : LipschitzWith K ψ)
    (hΛ : (L:ℝ) + (Fintype.card I : ℝ)*(2*(L:ℝ)*ε)*((K:ℝ)/r) +
          (CT:ℝ)*(2*B+(Fintype.card I : ℝ)*(2*(L:ℝ)*ε)) +
          (∑ i,-⟪p i,q i⟫_ℝ/‖p i‖^2)*(1+R*(K:ℝ)/r) ≤ Λ)
    (hM : 2*B+(Fintype.card I : ℝ)*(2*(L:ℝ)*ε) +
          R*(∑ i,-⟪p i,q i⟫_ℝ/‖p i‖^2) ≤ M) :
    ∃ g : Set.range τ → H → H,
      (∀ t, ContDiff ℝ ∞ (g t)) ∧ (∀ t x, ⟪x,g t x⟫_ℝ ≤ 0) ∧
      (∀ i, g ⟨τ i,Set.mem_range_self i⟩ (p i) = q i) ∧
      (∀ t x, 1/2 ≤ ‖x-u‖ → g t x=0) ∧
      (∀ t x, ‖g t x‖ ≤ M) ∧
      ∀ t x y, ‖g t x-g t y‖ ≤ (Λ+2*(K:ℝ)*M)*‖x-y‖ := by
  classical
  let T := Set.range τ
  let cl (v : T) := {i : I // τ i=(v:ℝ)}
  let D (i : I) := -⟪p i,q i⟫_ℝ/‖p i‖^2
  have hDp (i : I) : 0 ≤ D i := div_nonneg (neg_nonneg.mpr (hsem i)) (sq_nonneg _)
  have hfactor : 0 ≤ 1+R*(K:ℝ)/r := by positivity
  obtain ⟨φ,hφs,hφ01,hφ1,hφ0,hφL⟩ := radial_window_scaled ψ hIn hOut K hψ u (1/2) (by norm_num)
  have hDsum : 0 ≤ ∑ i,D i := Finset.sum_nonneg fun i _ => hDp i
  have hMl : 0 ≤ M := (show 0 ≤ 2*B+(Fintype.card I : ℝ)*(2*(L:ℝ)*ε)+R*(∑ i,D i) by positivity).trans hM
  have each (v : T) : ∃ g : H → H, ContDiff ℝ ∞ g ∧
      (∀ x, ⟪x,g x⟫_ℝ ≤ 0) ∧ (∀ i : cl v, g (p i)=q i) ∧
      (∀ x, 1/2 ≤ ‖x-u‖ → g x=0) ∧ (∀ x, ‖g x‖≤M) ∧
      ∀ x y, ‖g x-g y‖ ≤ (Λ+2*(K:ℝ)*M)*‖x-y‖ := by
    obtain ⟨g,hgc,hgo,hga,_,hgn,hgl⟩ := smooth_exact_semibounded_slice_with_sup μ u hu CT hC
      (fun i : cl v => p i) (fun i : cl v => q i) L B r R ε hB hr hR hε
      (fun i => hnear i) (fun i => hball i)
      (fun i j hij => hsep i j (i.property.trans j.property.symm) (fun he => hij (Subtype.ext he)))
      none (fun _ h => by simp at h)
      (fun i => hqnorm i) (fun i => hsem i) (fun i j => hpair i j (i.property.trans j.property.symm))
      ψ hOut K hψ
    have hcard : (Fintype.card (cl v):ℝ) ≤ (Fintype.card I:ℝ) := by
      exact_mod_cast Fintype.card_le_of_injective (fun j : cl v => (j:I)) Subtype.val_injective
    have hD : (∑ i : {i : I // τ i=(v:ℝ)}, D i) ≤ ∑ i : I,D i := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun i => τ i=(v:ℝ)) D]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hDp i)
    have hcardE := mul_le_mul_of_nonneg_right hcard (by positivity : 0≤2*(L:ℝ)*ε)
    have hN (x : H) : ‖g x‖≤M := (hgn x).trans ((add_le_add
      (add_le_add_left hcardE _) (mul_le_mul_of_nonneg_left hD hR)).trans hM)
    have hLt (x y : H) : ‖g x-g y‖≤Λ*‖x-y‖ := by
      refine (hgl x y).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      refine le_trans ?_ hΛ
      exact add_le_add (add_le_add (add_le_add_left
        (mul_le_mul_of_nonneg_right hcardE (by positivity : 0≤(K:ℝ)/r)) _)
        (mul_le_mul_of_nonneg_left (add_le_add_left hcardE _) CT.2))
        (mul_le_mul_of_nonneg_right hD hfactor)
    let f (x : H) := φ x • g x
    refine ⟨f,hφs.smul hgc,?_,?_,?_,?_,?_⟩
    · intro x
      dsimp [f]
      rw [real_inner_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos (hφ01 x).1 (hgo x)
    · intro j
      have hj := hnear j
      rw [dist_eq_norm] at hj
      simp [f,hφ1 (p j) (by linarith [hj]), hga j]
    · intro x hx
      simp [f,hφ0 x hx]
    · intro x
      dsimp [f]
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hφ01 x).1]
      exact ((mul_le_mul_of_nonneg_right (hφ01 x).2 (norm_nonneg _)).trans (by simpa using hN x))
    · intro x y
      rw [show f x-f y = φ x • (g x-g y)+(φ x-φ y) • g y by
        dsimp [f]; simp [smul_sub,sub_smul] <;> abel]
      have ht : ‖φ x • (g x-g y)‖≤Λ*‖x-y‖ := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hφ01 x).1]
        exact (mul_le_mul_of_nonneg_right (hφ01 x).2 (norm_nonneg _)).trans (by simpa using hLt x y)
      have hs : ‖(φ x-φ y) • g y‖ ≤ 2*(K:ℝ)*M*‖x-y‖ := by
        rw [norm_smul,Real.norm_eq_abs]
        exact ((mul_le_mul (hφL x y) (hN y) (norm_nonneg _) (by positivity))).trans
          (le_of_eq (by ring))
      exact (norm_add_le _ _).trans ((add_le_add ht hs).trans_eq (by ring))
  choose g hgc hgo hga hOutside hBound hgl using each
  exact ⟨g,hgc,hgo,fun i => hga ⟨τ i,Set.mem_range_self i⟩ ⟨i,rfl⟩,hOutside,hBound,hgl⟩

end
end RKClockHistoryExt

namespace RKClockHistory
open Polynomial Filter
open scoped BigOperators ComplexConjugate Topology
noncomputable section
variable {n : ℕ}

def actualClockStagePolynomial (A : Tableau n) (i : Fin n) : ℂ[X] :=
  1 + X * (C Complex.I * ∑ j : Fin n, if _hj : j.val < i.val then
    C (A.a i j : ℂ) * actualClockStagePolynomial A j else 0)
termination_by i.val

theorem actualClockStagePolynomial_full (A : Tableau n) (i : Fin n) :
    actualClockStagePolynomial A i =
      1 + X * (C Complex.I * ∑ j, C (A.a i j : ℂ) * actualClockStagePolynomial A j) := by
  conv_lhs => rw [actualClockStagePolynomial]
  have h : (∑ j : Fin n, if j.val < i.val then
      C (A.a i j : ℂ) * actualClockStagePolynomial A j else 0) =
      ∑ j : Fin n, C (A.a i j : ℂ) * actualClockStagePolynomial A j := by
    apply Finset.sum_congr rfl
    intro j _
    split_ifs with hj
    · rfl
    · simp [A.explicit i j (Nat.le_of_not_gt hj)]
  simp only [dite_eq_ite]
  rw [h]

def actualClockOutputPolynomial (A : Tableau n) : ℂ[X] :=
  1 + X * (C Complex.I * ∑ j, C (A.b j : ℂ) * actualClockStagePolynomial A j)

def rotateClock (freq : ℝ) (z : ℂ) : ℂ := (freq : ℂ)*Complex.I*z

theorem actualClockStagePolynomial_eval (A : Tableau n) (h freq : ℝ) (i : Fin n) :
    stage A 0 h (1:ℂ) (fun _ z => rotateClock freq z) i =
      (actualClockStagePolynomial A i).eval ((h*freq:ℝ):ℂ) := by
  rw [stage_full,actualClockStagePolynomial_full]
  let t := ((h*freq : ℝ) : ℂ)
  have hs : (∑ j, A.a i j • slope A 0 h (1:ℂ) (fun _ z => rotateClock freq z) j) =
      (freq : ℂ)*Complex.I*∑ j,(A.a i j:ℂ)* (actualClockStagePolynomial A j).eval t := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j.val < i.val
    · unfold slope
      rw [actualClockStagePolynomial_eval A h freq j,Complex.real_smul]
      dsimp only [rotateClock,t]
      ring
    · simp [A.explicit _ _ (Nat.le_of_not_gt hj)]
  rw [hs,Complex.real_smul]
  simp only [eval_add,eval_one,eval_mul,eval_X,eval_C,Polynomial.eval_finset_sum, Complex.ofReal_mul]
  dsimp only [t]
  simp only [Complex.ofReal_mul]
  ring
termination_by i.val

theorem actualClockOutputPolynomial_eval (A : Tableau n) (h freq : ℝ) :
    step A 0 h (1:ℂ) (fun _ z => rotateClock freq z) =
      (actualClockOutputPolynomial A).eval ((h*freq:ℝ):ℂ) := by
  unfold step slope actualClockOutputPolynomial
  simp_rw [actualClockStagePolynomial_eval A h freq]
  simp only [rotateClock,eval_add,eval_one,eval_mul,eval_X,eval_C,Polynomial.eval_finset_sum,Complex.ofReal_mul,
    Complex.real_smul]
  congr 1
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem actualClockStage_coeff0 (A : Tableau n) (i : Fin n) :
    (actualClockStagePolynomial A i).coeff 0 = 1 := by
  rw [actualClockStagePolynomial_full]
  simp

theorem actualClockStage_coeff1 (A : Tableau n) (i : Fin n)
    (hrow : ∀ i, A.c i=∑ j,A.a i j) :
    (actualClockStagePolynomial A i).coeff 1 = Complex.I*(A.c i : ℂ) := by
  rw [actualClockStagePolynomial_full,coeff_add,coeff_X_mul]
  simp [coeff_one,coeff_C_mul, Polynomial.finset_sum_coeff, actualClockStage_coeff0,hrow]

theorem actualClockStage_coeff2 (A : Tableau n) (i : Fin n)
    (hrow : ∀ i, A.c i=∑ j,A.a i j) :
    (actualClockStagePolynomial A i).coeff 2 =
      -((∑ j,A.a i j*A.c j):ℝ) := by
  rw [actualClockStagePolynomial_full,coeff_add,coeff_X_mul]
  simp only [coeff_one,show (2:ℕ)≠0 by decide,ite_false,zero_add,coeff_C_mul,
    Polynomial.finset_sum_coeff,actualClockStage_coeff1 A _ hrow,Complex.ofReal_sum,Complex.ofReal_mul,
    Complex.ofReal_neg]
  rw [Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = (Complex.I * Complex.I) * ((A.a i j:ℂ)*(A.c j:ℂ)) := by ring
    _ = _ := by rw [Complex.I_mul_I]; ring

theorem actualClockOutput_low_coefficients (A : Tableau n)
    (hrow : ∀ i,A.c i=∑ j,A.a i j) (hb : (∑ j,A.b j)=1) (hb2 : (∑ j,A.b j*A.c j)=1/2) :
    (actualClockOutputPolynomial A).coeff 0=1 ∧
    (actualClockOutputPolynomial A).coeff 1=Complex.I ∧
    (actualClockOutputPolynomial A).coeff 2=-(1/2:ℂ) ∧
    ∃ z : ℝ, (actualClockOutputPolynomial A).coeff 3=Complex.I*(z:ℂ) := by
  refine ⟨?_,?_,?_,?_⟩
  · simp [actualClockOutputPolynomial]
  · unfold actualClockOutputPolynomial
    rw [coeff_add,coeff_X_mul]
    simp [coeff_one,coeff_C_mul, Polynomial.finset_sum_coeff,actualClockStage_coeff0,← Complex.ofReal_sum,hb]
  · unfold actualClockOutputPolynomial
    rw [coeff_add,coeff_X_mul]
    simp only [coeff_one,show (2:ℕ)≠0 by decide,ite_false,zero_add,coeff_C_mul,
      Polynomial.finset_sum_coeff,actualClockStage_coeff1 A _ hrow]
    have hs : Complex.I*(∑ j,(A.b j:ℂ)*(Complex.I*(A.c j:ℂ))) =
        -(∑ j,(A.b j:ℂ)*(A.c j:ℂ)) := by
      rw [Finset.mul_sum,← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      calc
        _ = (Complex.I*Complex.I)*((A.b j:ℂ)*(A.c j:ℂ)) := by ring
        _ = _ := by rw [Complex.I_mul_I]; ring
    have hc : (∑ j,(A.b j:ℂ)*(A.c j:ℂ)) = ((∑ j,A.b j*A.c j:ℝ):ℂ) := by simp
    rw [hs,hc,hb2]
    norm_num
  · refine ⟨-(∑ j,A.b j*(∑ i,A.a j i*A.c i)),?_⟩
    unfold actualClockOutputPolynomial
    rw [coeff_add,coeff_X_mul]
    simp [coeff_one,coeff_C_mul, Polynomial.finset_sum_coeff,actualClockStage_coeff2 A _ hrow,
      Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_neg_distrib]

def actualClockEnergyPolynomial (A : Tableau n) : ℂ[X] :=
  let p := actualClockOutputPolynomial A
  p * p.map (starRingEnd ℂ)-1

theorem actualClockEnergy_DivX4 (A : Tableau n)
    (hrow : ∀ i,A.c i=∑ j,A.a i j) (hb : (∑ j,A.b j)=1) (hb2 : (∑ j,A.b j*A.c j)=1/2) :
    X^4 ∣ actualClockEnergyPolynomial A := by
  obtain ⟨h0,h1,h2,z,h3⟩ := actualClockOutput_low_coefficients A hrow hb hb2
  rw [X_pow_dvd_iff]
  intro d hd
  unfold actualClockEnergyPolynomial
  simp only [coeff_sub,coeff_mul,coeff_map]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hm0 : starRingEnd ℂ ((actualClockOutputPolynomial A).coeff 0)=1 := by rw [h0,map_one]
  have hm1 : starRingEnd ℂ ((actualClockOutputPolynomial A).coeff 1) = -Complex.I := by
    rw [h1]
    exact Complex.conj_I
  have hm2 : starRingEnd ℂ ((actualClockOutputPolynomial A).coeff 2) = -(1/2:ℂ) := by
    rw [h2,map_neg,map_div₀,map_one,map_ofNat]
  have hm3 : starRingEnd ℂ ((actualClockOutputPolynomial A).coeff 3) = -Complex.I*(z:ℂ) := by
    rw [h3,map_mul]
    change conj Complex.I * conj (z:ℂ) = _
    rw [Complex.conj_I,Complex.conj_ofReal]
  interval_cases d <;>
    norm_num [Finset.sum_range_succ,coeff_one,h0,h1,h2,h3,hm0,hm1,hm2,hm3] <;>
    ring_nf <;> norm_num [Complex.I_sq, map_ofNat]

theorem actualClockEnergy_eval (A : Tableau n) (h freq : ℝ) :
    ((((‖step A 0 h (1:ℂ) (fun _ z => rotateClock freq z)‖^2-1:ℝ)):ℂ)) =
      (actualClockEnergyPolynomial A).eval ((h*freq:ℝ):ℂ) := by
  rw [actualClockOutputPolynomial_eval]
  let x := ((h*freq:ℝ):ℂ)
  let p := actualClockOutputPolynomial A
  have hev : (p.map (starRingEnd ℂ)).eval x = star (p.eval x) := by
    rw [Polynomial.eval_map]
    have hx : starRingEnd ℂ x=x := Complex.conj_ofReal _
    have he := eval₂_hom (p:=p) (starRingEnd ℂ) x
    rw [hx] at he
    exact he
  change (((‖p.eval x‖^2-1:ℝ)):ℂ) = (p*p.map (starRingEnd ℂ)-1).eval x
  rw [eval_sub,eval_mul,eval_one,hev,Complex.sq_norm,Complex.ofReal_sub,Complex.ofReal_one]
  rw [show star (p.eval x) = conj (p.eval x) from rfl,Complex.mul_conj]

theorem actualClock_squared_norm_error_order_four (A : Tableau n)
    (hrow : ∀ i,A.c i=∑ j,A.a i j) (hb : (∑ j,A.b j)=1) (hb2 : (∑ j,A.b j*A.c j)=1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in 𝓝 0,
      |‖step A 0 1 (1:ℂ) (fun _ z => rotateClock x z)‖^2-1| ≤ C*x^4 := by
  obtain ⟨S,hS⟩ := actualClockEnergy_DivX4 A hrow hb hb2
  let C := 1+‖S.eval 0‖
  have hC : 0 < C := by dsimp [C]; positivity
  have hc : Continuous (fun x : ℝ => ‖S.eval (x:ℂ)‖) :=
    (S.continuous.comp Complex.continuous_ofReal).norm
  have hc0 : ‖S.eval ((0:ℝ):ℂ)‖ < C := by simp only [Complex.ofReal_zero,C]; linarith
  refine ⟨C,hC,?_⟩
  filter_upwards [hc.continuousAt.eventually (Iio_mem_nhds hc0)] with x hx
  have hEq := actualClockEnergy_eval A 1 x
  rw [one_mul,hS,eval_mul,eval_pow,eval_X] at hEq
  have hN := congrArg (fun y : ℂ => ‖y‖) hEq
  dsimp only at hN
  rw [Complex.norm_real,Real.norm_eq_abs,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,← abs_pow,
    abs_of_nonneg (by positivity : 0 ≤ x^4)] at hN
  rw [hN]
  simpa [mul_comm] using mul_le_mul_of_nonneg_left hx.le (by positivity : 0 ≤ x^4)

theorem actualClock_stage_second_order_bound (A : Tableau n)
    (hrow : ∀ i,A.c i=∑ j,A.a i j) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in 𝓝 0, ∀ i,
      ‖stage A 0 1 (1:ℂ) (fun _ z => rotateClock x z) i -
        (1+Complex.I*(A.c i:ℂ)*(x:ℂ))‖ ≤ C*x^2 := by
  classical
  have hd (i : Fin n) :
      X^2 ∣ actualClockStagePolynomial A i-(1+C (Complex.I*(A.c i:ℂ))*X) := by
    rw [X_pow_dvd_iff]
    intro d hd
    interval_cases d <;>
      simp [coeff_one,coeff_C_mul, actualClockStage_coeff0,actualClockStage_coeff1 A _ hrow]
  choose T hT using hd
  let C₀ : ℝ := 1+∑ i,‖(T i).eval 0‖
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have he (i : Fin n) : ∀ᶠ x : ℝ in 𝓝 0, ‖(T i).eval (x:ℂ)‖ < C₀ := by
    have hc : Continuous (fun x : ℝ => ‖(T i).eval (x:ℂ)‖) :=
      ((T i).continuous.comp Complex.continuous_ofReal).norm
    have hs := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => norm_nonneg ((T j).eval 0))
      (Finset.mem_univ i)
    dsimp [C₀]
    have hstrict : ‖(T i).eval ((0:ℝ):ℂ)‖ < C₀ := by
      simpa only [Complex.ofReal_zero] using (show ‖(T i).eval 0‖ < 1+∑ j,‖(T j).eval 0‖ by linarith)
    exact hc.continuousAt.eventually (Iio_mem_nhds hstrict)
  refine ⟨C₀,hC₀,?_⟩
  filter_upwards [Filter.eventually_all.mpr he] with x hx
  intro i
  have hE := congrArg (fun p : ℂ[X] => p.eval (x:ℂ)) (hT i)
  dsimp only at hE
  simp only [eval_sub,eval_add,eval_mul,eval_one,eval_C,eval_X,eval_pow] at hE
  rw [actualClockStagePolynomial_eval,one_mul,hE,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs, sq_abs]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hx i).le (sq_nonneg x)

end
end RKClockHistory


#print axioms RKClockHistory.actualClock_squared_norm_error_order_four
#print axioms RKClockHistory.actualClock_stage_second_order_bound

namespace RKClockHistory
open scoped BigOperators InnerProductSpace ComplexConjugate
noncomputable section
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

abbrev ClockHilbert (H : Type*) := WithLp 2 (ℂ × H)

def joinClock (z : ℂ) (x : H) : ClockHilbert H := WithLp.toLp 2 (z,x)

theorem joinClock_fst (z : ℂ) (x : H) : (joinClock z x).fst=z := rfl
theorem joinClock_snd (z : ℂ) (x : H) : (joinClock z x).snd=x := rfl

theorem joinClock_add (z w : ℂ) (x y : H) :
    joinClock (z+w) (x+y) = joinClock z x+joinClock w y := rfl
theorem joinClock_smul (t : ℝ) (z : ℂ) (x : H) :
    joinClock (t • z) (t • x) = t • joinClock z x := rfl

theorem joinClock_sum {ι : Type*} (s : Finset ι) (z : ι → ℂ) (x : ι → H) :
    joinClock (∑ i ∈ s,z i) (∑ i ∈ s,x i)=∑ i ∈ s,joinClock (z i) (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => simp only [Finset.sum_insert hi,joinClock_add,ih]

theorem joinClock_energy (z : ℂ) (x : H) :
    ‖joinClock z x‖^2 = ‖z‖^2+‖x‖^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2,joinClock_fst,joinClock_snd]

theorem clock_tangent (freq : ℝ) (z : ℂ) : ⟪z,rotateClock freq z⟫_ℝ=0 := by
  rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply]
  change (rotateClock freq z * conj z).re = 0
  simp [rotateClock,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  <;> ring

private theorem clock_slope_of_identified_samples
    (A : Tableau n) (t h : ℝ) (u : H) (p q : Fin n → H) (f : ℝ → H → H)
    (hstage : ∀ i, p i = u + h • ∑ j,A.a i j • q j)
    (hf : ∀ i, f (t+A.c i*h) (p i)=q i) (i : Fin n) :
    slope A t h u f i = q i := by
  unfold slope
  have hsi : stage A t h u f i = p i := by
    rw [stage_full,hstage i]
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j.val < i.val
    · rw [clock_slope_of_identified_samples A t h u p q f hstage hf j]
    · rw [A.explicit i j (Nat.le_of_not_gt hj),zero_smul,zero_smul]
  rw [hsi,hf]
termination_by i.val

theorem exact_autonomous_clock_realizes_step
    (A : Tableau n) (h freq : ℝ) (u : H)
    (x k : Fin n → H) (g : ClockHilbert H → ClockHilbert H)
    (hx : ∀ i, x i = u+h • ∑ j,A.a i j • k j)
    (hg : ∀ i, g (joinClock (stage A 0 h (1:ℂ) (fun _ z => rotateClock freq z) i) (x i)) =
      joinClock (rotateClock freq (stage A 0 h (1:ℂ) (fun _ z => rotateClock freq z) i)) (k i)) :
    step A 0 h (joinClock 1 u) (fun _ z => g z) =
      joinClock (step A 0 h (1:ℂ) (fun _ z => rotateClock freq z)) (u+h • ∑ i,A.b i • k i) := by
  let ξ (i : Fin n) := stage A 0 h (1:ℂ) (fun _ z => rotateClock freq z) i
  let y (i : Fin n) := joinClock (ξ i) (x i)
  let p (i : Fin n) := joinClock (rotateClock freq (ξ i)) (k i)
  have hxy (i : Fin n) : y i=joinClock 1 u+h • ∑ j,A.a i j • p j := by
    have hξ (i : Fin n) : ξ i = 1+h • ∑ j,A.a i j • rotateClock freq (ξ j) := by
      exact stage_full A 0 h 1 (fun _ z => rotateClock freq z) i
    dsimp only [y,p]
    rw [hξ i,hx i,joinClock_add,joinClock_smul,joinClock_sum]
    congr 2
  have hs (i : Fin n) : slope A 0 h (joinClock 1 u) (fun _ z => g z) i = p i :=
    clock_slope_of_identified_samples A 0 h (joinClock 1 u) y p (fun _ z => g z) hxy hg i
  change _ = joinClock (1+h • ∑ i,A.b i • rotateClock freq (ξ i)) _
  simp only [step,hs,joinClock_add,joinClock_smul,joinClock_sum]
  congr 2

theorem exact_autonomous_clock_energy_increment
    (A : Tableau n) (h freq : ℝ) (u : H)
    (x k : Fin n → H) (g : ClockHilbert H → ClockHilbert H)
    (hx : ∀ i, x i = u+h • ∑ j,A.a i j • k j)
    (hg : ∀ i, g (joinClock (stage A 0 h (1:ℂ) (fun _ z => rotateClock freq z) i) (x i)) =
      joinClock (rotateClock freq (stage A 0 h (1:ℂ) (fun _ z => rotateClock freq z) i)) (k i)) :
    ‖step A 0 h (joinClock 1 u) (fun _ z => g z)‖^2-‖joinClock 1 u‖^2 =
      (‖step A 0 h (1:ℂ) (fun _ z => rotateClock freq z)‖^2-1) +
      (‖u+h • ∑ i,A.b i • k i‖^2-‖u‖^2) := by
  rw [exact_autonomous_clock_realizes_step A h freq u x k g hx hg,joinClock_energy,joinClock_energy,norm_one]
  ring

end
end RKClockHistory

#print axioms RKClockHistory.exact_autonomous_clock_energy_increment

namespace RKClockHistory
open Set Metric Filter
open scoped Topology BigOperators InnerProductSpace
noncomputable section
variable {n : ℕ}

theorem actual_clock_stage_rescale (A : Tableau n) (h freq : ℝ) (i : Fin n) :
    stage A 0 h (1:ℂ) (fun _ z => rotateClock freq z) i =
      stage A 0 1 (1:ℂ) (fun _ z => rotateClock (h*freq) z) i := by
  rw [actualClockStagePolynomial_eval,actualClockStagePolynomial_eval,one_mul]

theorem actual_clock_step_rescale (A : Tableau n) (h freq : ℝ) :
    step A 0 h (1:ℂ) (fun _ z => rotateClock freq z) =
      step A 0 1 (1:ℂ) (fun _ z => rotateClock (h*freq) z) := by
  rw [actualClockOutputPolynomial_eval,actualClockOutputPolynomial_eval,one_mul]

theorem actual_clock_stage_frequency_tendsto
    (A : Tableau n) (h : ℝ) (i : Fin n) :
    Tendsto (fun ε : ℝ => stage A 0 h (1:ℂ)
      (fun _ z => rotateClock (ε^2) z) i) (nhds 0) (nhds 1) := by
  have hC : Continuous (fun ε : ℝ =>
      (actualClockStagePolynomial A i).eval ((h*ε^2:ℝ):ℂ)) := by
    fun_prop
  have hVal : (actualClockStagePolynomial A i).eval ((h*(0:ℝ)^2:ℝ):ℂ)=1 := by
    simp only [zero_pow (by decide : (2:ℕ)≠0),mul_zero,Complex.ofReal_zero, ← Polynomial.coeff_zero_eq_eval_zero,
      actualClockStage_coeff0]
  have ht := (hC.continuousAt (x:=0)).tendsto
  rw [hVal] at ht
  simpa only [← actualClockStagePolynomial_eval] using ht


theorem clock_frequency_and_amplitude_eventual_compatibility
    (h d CQ Cδ KM K0 Ls L Cz : ℝ) (hh : 0<h) (hd : 0<d)
    (hLs : Ls<L) (hCz : 0<Cz) :
    ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0<ε ∧ CQ*(h*ε^2)^4<d*(ε^3)^2 ∧
      Cδ*(h*ε^2)^2≤Cz*(h*ε^2)/8 ∧
      ε^2*K0+Ls+KM*((ε^3)/(h*ε^2)) < L := by
  have a : ContinuousAt (fun ε : ℝ => CQ*h^4*ε^2) 0 := by fun_prop
  have ta : ∀ᶠ ε : ℝ in nhds (0:ℝ), CQ*h^4*ε^2<d :=
    a.eventually (Iio_mem_nhds (by simpa using hd))
  have b : ContinuousAt (fun ε : ℝ => Cδ*(h*ε^2)) 0 := by fun_prop
  have tb : ∀ᶠ ε : ℝ in nhds (0:ℝ), Cδ*(h*ε^2)<Cz/8 :=
    b.eventually (Iio_mem_nhds (by simp; positivity))
  have c : ContinuousAt (fun ε : ℝ => ε^2*K0+Ls+KM*(ε/h)) 0 := by fun_prop
  have tc : ∀ᶠ ε : ℝ in nhds (0:ℝ), ε^2*K0+Ls+KM*(ε/h)<L :=
    c.eventually (Iio_mem_nhds (by simpa using hLs))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds ta,
    mem_nhdsWithin_of_mem_nhds tb,mem_nhdsWithin_of_mem_nhds tc] with ε he ha hb hc
  have hε : 0<ε := he
  refine ⟨hε,?_,?_,?_⟩
  · convert mul_lt_mul_of_pos_right ha (pow_pos hε 6) using 1 <;> ring
  · convert mul_le_mul_of_nonneg_right hb.le (show 0≤h*ε^2 by positivity) using 1 <;> ring
  · have eq : ε^3/(h*ε^2)=ε/h := by
      field_simp [ne_of_gt hh,ne_of_gt hε]
    rwa [eq]


theorem positive_power_three_locally :
    Tendsto (fun ε : ℝ => ε^3) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin 0 (Set.Ioi 0)) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have h : ContinuousAt (fun ε : ℝ => ε^3) 0 := by fun_prop
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact pow_pos (show (0:ℝ)<ε from hε) 3

theorem positive_frequency_locally (h : ℝ) :
    Tendsto (fun ε : ℝ => h*ε^2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hc : ContinuousAt (fun ε : ℝ => h*ε^2) 0 := by fun_prop
  simpa using hc.tendsto.mono_left nhdsWithin_le_nhds


theorem finite_clock_time_gap (c : Fin n → ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ i j, c i ≠ c j → d ≤ dist (c i) (c j) := by
  classical
  let v (ij : Fin n × Fin n) := if c ij.1=c ij.2 then 1 else dist (c ij.1) (c ij.2)
  let S := insert (1:ℝ) (Finset.univ.image v)
  have hne : S.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  obtain ⟨d,hd,hmin⟩ := Finset.exists_min_image S id hne
  refine ⟨d,?_,?_⟩
  · rcases Finset.mem_insert.mp hd with hd'|hd'
    · simpa [hd'] 
    · obtain ⟨⟨i,j⟩,_,ha⟩ := Finset.mem_image.mp hd'
      rw [← ha]
      by_cases hij : c i=c j
      · simp [v,hij]
      · simpa [v,hij] using dist_pos.mpr hij
  · intro i j hij
    have hv : v (i,j)∈S := Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨(i,j),Finset.mem_univ _,rfl⟩)
    simpa [v,hij] using hmin _ hv

end
end RKClockHistory
#print axioms RKClockHistory.clock_frequency_and_amplitude_eventual_compatibility
#print axioms RKClockHistory.actual_clock_stage_frequency_tendsto


namespace RKClockHistory
open scoped BigOperators InnerProductSpace ContDiff
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def clockStateBlend {I : Type*} [Fintype I] (φ : I → ℂ → ℝ) (g : I → H → H)
    (z : ClockHilbert H) : H :=
  ∑ i, φ i z.fst • g i z.snd

theorem clockStateBlend_joint_bound {I : Type*} [Fintype I]
    (φ : I → ℂ → ℝ) (g : I → H → H) (L B C : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hφ : ∀ i z, 0 ≤ φ i z ∧ φ i z ≤ 1)
    (hφL : ∀ i x y, |φ i x-φ i y| ≤ C*‖x-y‖)
    (hDis : ∀ i j z, φ i z ≠ 0 → φ j z ≠ 0 → i=j)
    (hG : ∀ i x, ‖g i x‖ ≤ B)
    (hGL : ∀ i x y, ‖g i x-g i y‖ ≤ L*‖x-y‖) :
    ∀ x y, ‖clockStateBlend φ g x-clockStateBlend φ g y‖ ≤
      (L+(Fintype.card I:ℝ)*C*B)*‖x-y‖ := by
  classical
  let v (z : ℂ) (x : H) := clockStateBlend φ g (joinClock z x)
  have hs (z : ℂ) (x y : H) : ‖v z x-v z y‖ ≤ L*‖x-y‖ := by
    by_cases he : ∃ i, φ i z ≠ 0
    · obtain ⟨i,hi⟩ := he
      have hval (w : H) : v z w = φ i z • g i w := by
        unfold v clockStateBlend
        simp only [joinClock_fst,joinClock_snd]
        apply Finset.sum_eq_single i
        · intro j _ hji
          have hj : φ j z = 0 := by by_contra hn; exact hji (hDis j i z hn hi)
          simp [hj]
        · simp
      rw [hval x,hval y,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hφ i z).1]
      exact ((mul_le_mul_of_nonneg_right (hφ i z).2 (norm_nonneg _)).trans (by simpa using hGL i x y))
    · have hz (i : I) : φ i z=0 := by by_contra hi; exact he ⟨i,hi⟩
      simp [v,clockStateBlend,joinClock_fst,joinClock_snd,hz,mul_nonneg hL (norm_nonneg _)]
  have ht (z w : ℂ) (x : H) : ‖v z x-v w x‖ ≤ (Fintype.card I:ℝ)*C*B*‖z-w‖ := by
    simp only [v,clockStateBlend,joinClock_fst,joinClock_snd,← Finset.sum_sub_distrib,← sub_smul]
    calc
      _ ≤ ∑ i, ‖(φ i z-φ i w) • g i x‖ := norm_sum_le _ _
      _ ≤ ∑ _i : I, (C*‖z-w‖)*B := Finset.sum_le_sum fun i _ => by
        rw [norm_smul,Real.norm_eq_abs]
        exact mul_le_mul (hφL i z w) (hG i x) (norm_nonneg _) (by positivity)
      _ = _ := by simp <;> ring
  intro x y
  have hf : ‖x.fst-y.fst‖ ≤ ‖x-y‖ := WithLp.norm_fst_le ℂ (x-y)
  have hb : ‖x.snd-y.snd‖ ≤ ‖x-y‖ := WithLp.norm_snd_le ℂ (x-y)
  change ‖v x.fst x.snd-v y.fst y.snd‖ ≤ _
  calc
    _ ≤ ‖v x.fst x.snd-v x.fst y.snd‖ + ‖v x.fst y.snd-v y.fst y.snd‖ := by
      rw [show v x.fst x.snd-v y.fst y.snd =
        (v x.fst x.snd-v x.fst y.snd)+(v x.fst y.snd-v y.fst y.snd) by abel]
      exact norm_add_le _ _
    _ ≤ L*‖x-y‖+(Fintype.card I:ℝ)*C*B*‖x-y‖ :=
      add_le_add ((hs x.fst x.snd y.snd).trans (mul_le_mul_of_nonneg_left hb hL))
        ((ht x.fst y.fst y.snd).trans (mul_le_mul_of_nonneg_left hf (by positivity)))
    _ = _ := by ring

theorem semibounded_clock_blend {I : Type*} [Fintype I]
    (θ : ClockHilbert H → ℝ) (freq : ℝ) (φ : I → ℂ → ℝ) (g : I → H → H)
    (hφ : ∀ i z, 0 ≤ φ i z) (hg : ∀ i x, ⟪x,g i x⟫_ℝ ≤ 0) :
    ∀ z, ⟪z, joinClock (θ z • rotateClock freq z.fst) (clockStateBlend φ g z)⟫_ℝ ≤ 0 := by
  intro z
  rw [WithLp.prod_inner_apply]
  change ⟪z.fst,θ z • rotateClock freq z.fst⟫_ℝ + ⟪z.snd,clockStateBlend φ g z⟫_ℝ ≤ 0
  rw [real_inner_smul_right,clock_tangent,mul_zero,zero_add]
  unfold clockStateBlend
  rw [inner_sum]
  exact Finset.sum_nonpos fun i _ => by
    rw [real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (hφ i z.fst) (hg i z.snd)

end
end RKClockHistory

#print axioms RKClockHistory.semibounded_clock_blend
namespace RKClockHistory
open Set Metric
open scoped BigOperators InnerProductSpace ContDiff NNReal
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

theorem smooth_join_clock {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {n : ℕ∞} {f : Z → ℂ} {g : Z → H} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun x => joinClock (f x) (g x)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ H).symm.contDiff.comp (hf.prodMk hg)

theorem smooth_clock_first {n : ℕ∞} : ContDiff ℝ n (fun z : ClockHilbert H => z.fst) :=
  contDiff_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ H).contDiff

theorem smooth_clock_second {n : ℕ∞} : ContDiff ℝ n (fun z : ClockHilbert H => z.snd) :=
  contDiff_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ H).contDiff

theorem clockBase_smooth_compact_lipschitz
    (θ : ClockHilbert H → ℝ) (hθ : ContDiff ℝ ∞ θ) (hK : HasCompactSupport θ) :
    ∃ K : ℝ≥0, LipschitzWith K (fun z : ClockHilbert H =>
      θ z • joinClock (Complex.I*z.fst) (0:H)) := by
  let b (z : ClockHilbert H) := θ z • joinClock (Complex.I*z.fst) (0:H)
  have bs : ContDiff ℝ ∞ b :=
    hθ.smul (smooth_join_clock (contDiff_const.mul smooth_clock_first) contDiff_const)
  have bc : HasCompactSupport b :=
    HasCompactSupport.of_support_subset_isCompact hK
      (fun z hz => subset_tsupport θ (show θ z ≠ 0 by
        intro h
        exact hz (by simp [b,h])))
  exact RKClockHistoryExt.compact_contDiff_lipschitz b bs bc

theorem autonomous_clock_lift_with_quantified_budget {I : Type*} [Fintype I]
    (θ : ClockHilbert H → ℝ) (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ) (K₀ : ℝ≥0)
    (hθL : LipschitzWith K₀ (fun z : ClockHilbert H => θ z • joinClock (Complex.I*z.fst) (0:H)))
    (freq L B C Rx Rz : ℝ) (hfreq : 0 ≤ freq) (hL : 0 ≤ L) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (u : H) (φ : I → ℂ → ℝ) (g : I → H → H)
    (hφs : ∀ i, ContDiff ℝ ∞ (φ i)) (hgs : ∀ i, ContDiff ℝ ∞ (g i))
    (hφ : ∀ i z, 0 ≤ φ i z ∧ φ i z ≤ 1)
    (hφsup : ∀ i z, Rz < dist z (1:ℂ) → φ i z=0)
    (hGsup : ∀ i x, Rx < dist x u → g i x=0)
    (hφL : ∀ i x y, |φ i x-φ i y| ≤ C*‖x-y‖)
    (hDis : ∀ i j z, φ i z≠0 → φ j z≠0 → i=j)
    (hG : ∀ i x, ‖g i x‖ ≤ B)
    (hGL : ∀ i x y, ‖g i x-g i y‖ ≤ L*‖x-y‖)
    (hgsb : ∀ i x, ⟪x,g i x⟫_ℝ ≤ 0) :
    ∃ f : ClockHilbert H → ClockHilbert H,
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ (∀ z, ⟪z,f z⟫_ℝ ≤ 0) ∧
      (∀ z w, ‖f z-f w‖ ≤ (freq*(K₀:ℝ)+L+(Fintype.card I:ℝ)*C*B)*‖z-w‖) ∧
      ∀ z, f z=joinClock (θ z • rotateClock freq z.fst) (clockStateBlend φ g z) := by
  classical
  let b (z : ClockHilbert H) := θ z • joinClock (Complex.I*z.fst) (0:H)
  let w (z : ClockHilbert H) : ClockHilbert H := joinClock 0 (clockStateBlend φ g z)
  let f (z : ClockHilbert H) := freq • b z+w z
  have hf (z : ClockHilbert H) :
      f z=joinClock (θ z • rotateClock freq z.fst) (clockStateBlend φ g z) := by
    dsimp [f,b,w]
    rw [← joinClock_smul,← joinClock_smul,← joinClock_add]
    simp [rotateClock,Complex.real_smul,mul_comm,mul_left_comm,mul_assoc]
  have bs : ContDiff ℝ ∞ b :=
    hθ.smul (smooth_join_clock (contDiff_const.mul smooth_clock_first) contDiff_const)
  have bc : HasCompactSupport b :=
    HasCompactSupport.of_support_subset_isCompact hθc
      (fun z hz => subset_tsupport θ (show θ z ≠ 0 by
        intro h
        exact hz (by simp [b,h])))
  have ws : ContDiff ℝ ∞ w := by
    apply smooth_join_clock contDiff_const
    exact ContDiff.sum (fun i (_ : i ∈ Finset.univ) =>
      ((hφs i).comp smooth_clock_first).smul ((hgs i).comp smooth_clock_second))
  have wc : HasCompactSupport w := by
    let D := closedBall (1:ℂ) Rz ×ˢ closedBall u Rx
    have hD : IsCompact D := IsCompact.prod (isCompact_closedBall _ _) (isCompact_closedBall _ _)
    let e := (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ H).symm
    apply HasCompactSupport.of_support_subset_isCompact (hD.image e.continuous)
    intro z hz
    by_contra h
    have hn : (z.fst,z.snd) ∉ D := fun hm => h ⟨(z.fst,z.snd),hm,rfl⟩
    apply hz
    have hz0 : clockStateBlend φ g z=0 := by
      unfold clockStateBlend
      apply Finset.sum_eq_zero
      intro i _
      by_cases ht : dist z.fst (1:ℂ) ≤ Rz
      · have hx : Rx < dist z.snd u := lt_of_not_ge fun hh => hn ⟨ht,hh⟩
        simp [hGsup i z.snd hx]
      · simp [hφsup i z.fst (lt_of_not_ge ht)]
    change joinClock 0 (clockStateBlend φ g z)=0
    rw [hz0]
    rfl
  refine ⟨f,(bs.const_smul freq).add ws,(bc.smul_left (f := fun _ => freq)).add wc,?_,?_,hf⟩
  · intro z
    rw [hf]
    exact semibounded_clock_blend θ freq φ g (fun i x => (hφ i x).1) hgsb z
  · intro z y
    have h1 : ‖b z-b y‖ ≤ (K₀:ℝ)*‖z-y‖ := by
      simpa [dist_eq_norm] using hθL.dist_le_mul z y
    have h2 : ‖w z-w y‖ ≤ (L+(Fintype.card I:ℝ)*C*B)*‖z-y‖ := by
      have he : w z-w y = joinClock 0 (clockStateBlend φ g z-clockStateBlend φ g y) := by
        dsimp [w,joinClock]
        rw [← WithLp.toLp_sub, Prod.mk_sub_mk,sub_zero]
      rw [he,joinClock,WithLp.norm_toLp_snd]
      exact clockStateBlend_joint_bound φ g L B C hL hB hC hφ hφL hDis hG hGL z y
    rw [show f z-f y = freq • (b z-b y)+(w z-w y) by dsimp [f]; simp [smul_sub] <;> abel]
    have he : ‖freq • (b z-b y)‖ ≤ freq*((K₀:ℝ)*‖z-y‖) := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hfreq]
      exact mul_le_mul_of_nonneg_left h1 hfreq
    refine (norm_add_le _ _).trans ((add_le_add he h2).trans_eq ?_)
    ring

end
end RKClockHistory

namespace RKClockHistory
open scoped BigOperators InnerProductSpace ContDiff NNReal Topology Classical
noncomputable section
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem autonomous_violation_from_clocked_actual_samples
    [FiniteDimensional ℝ H]
    (A : Tableau n) (h freq L Ls B C Rx Rz : ℝ)
    (hfreq : 0≤freq) (hLs : 0≤Ls) (hB : 0≤B) (hC : 0≤C)
    (u : H) (x k : Fin n → H)
    (hx : ∀ i, x i=u+h • ∑ j,A.a i j • k j)
    (θ : ClockHilbert H → ℝ) (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ)
    (K₀ : ℝ≥0)
    (hθL : LipschitzWith K₀ (fun z : ClockHilbert H => θ z • joinClock (Complex.I*z.fst) (0:H)))
    (φ : Set.range A.c → ℂ → ℝ) (g : Set.range A.c → H → H)
    (hφs : ∀ i, ContDiff ℝ ∞ (φ i)) (hgs : ∀ i, ContDiff ℝ ∞ (g i))
    (hφ : ∀ i z, 0≤φ i z ∧ φ i z≤1)
    (hφsup : ∀ i z, Rz < dist z (1:ℂ) → φ i z=0)
    (hGsup : ∀ i y, Rx < dist y u → g i y=0)
    (hφL : ∀ i z w, |φ i z-φ i w| ≤ C*‖z-w‖)
    (hDis : ∀ i j z, φ i z≠0 → φ j z≠0 → i=j)
    (hG : ∀ i y, ‖g i y‖ ≤ B)
    (hGL : ∀ i y z, ‖g i y-g i z‖ ≤ Ls*‖y-z‖)
    (hgsb : ∀ i y, ⟪y,g i y⟫_ℝ ≤ 0)
    (hBudget : freq*(K₀:ℝ)+Ls+(Fintype.card (Set.range A.c):ℝ)*C*B ≤ L)
    (hθone : ∀ i,
      θ (joinClock (stage A 0 h (1:ℂ) (fun _ z => rotateClock freq z) i) (x i))=1)
    (hφone : ∀ i,
      φ ⟨A.c i,Set.mem_range_self i⟩ (stage A 0 h (1:ℂ) (fun _ z => rotateClock freq z) i)=1)
    (hExact : ∀ i, g ⟨A.c i,Set.mem_range_self i⟩ (x i)=k i)
    (hMargin : |‖step A 0 h (1:ℂ) (fun _ z => rotateClock freq z)‖^2-1| <
      ‖u+h • ∑ i,A.b i • k i‖^2-‖u‖^2) :
    ∃ f : ClockHilbert H → ClockHilbert H,
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ (∀ z, ⟪z,f z⟫_ℝ≤0) ∧
      (∀ z w, ‖f z-f w‖ ≤ L*‖z-w‖) ∧
      ‖joinClock 1 u‖ < ‖step A 0 h (joinClock 1 u) (fun _ z => f z)‖ := by
  classical
  obtain ⟨f,hfs,hfc,hfb,hfL,hfeq⟩ :=
    autonomous_clock_lift_with_quantified_budget θ hθ hθc K₀ hθL freq Ls B C Rx Rz
      hfreq hLs hB hC u φ g hφs hgs hφ hφsup hGsup hφL hDis hG hGL hgsb
  refine ⟨f,hfs,hfc,hfb,fun z w => (hfL z w).trans
    (mul_le_mul_of_nonneg_right hBudget (norm_nonneg _)),?_⟩
  have hAt (i : Fin n) :
      f (joinClock (stage A 0 h (1:ℂ) (fun _ z => rotateClock freq z) i) (x i)) =
        joinClock (rotateClock freq (stage A 0 h (1:ℂ) (fun _ z => rotateClock freq z) i)) (k i) := by
    rw [hfeq,hθone,one_smul,joinClock_fst]
    congr 1
    unfold clockStateBlend
    simp only [joinClock_fst,joinClock_snd]
    let j : Set.range A.c := ⟨A.c i,Set.mem_range_self i⟩
    rw [Finset.sum_eq_single j]
    · rw [hφone,hExact,one_smul]
    · intro t _ hne
      have hzero : φ t (stage A 0 h (1:ℂ) (fun _ z => rotateClock freq z) i)=0 := by
        by_contra hh
        exact hne (hDis t j _ hh (by simpa only [j,hφone] using (one_ne_zero : (1:ℝ) ≠ 0)))
      simp [hzero]
    · simp
  have henergy := exact_autonomous_clock_energy_increment A h freq u x k f hx hAt
  have hPos := neg_abs_le (‖step A 0 h (1:ℂ) (fun _ z => rotateClock freq z)‖^2-1)
  have hsquares :
      ‖joinClock 1 u‖^2 < ‖step A 0 h (joinClock 1 u) (fun _ z => f z)‖^2 := by linarith
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsquares

end
end RKClockHistory
#print axioms RKClockHistory.autonomous_clock_lift_with_quantified_budget
#print axioms RKClockHistory.autonomous_violation_from_clocked_actual_samples



namespace RKClockHistory
open RKClockHistoryExt
open Set Metric
open scoped BigOperators ContDiff NNReal
noncomputable section
variable {n : ℕ}

def clockCenter (s c : ℝ) : ℂ := 1+Complex.I*(c:ℂ)*(s:ℂ)

theorem clockCenter_dist (s a b : ℝ) (hs : 0 ≤ s) :
    dist (clockCenter s a) (clockCenter s b) = s*dist a b := by
  rw [dist_eq_norm,Real.dist_eq]
  have hd : clockCenter s a-clockCenter s b =
      Complex.I*((a-b:ℝ):ℂ)*(s:ℂ) := by
    dsimp [clockCenter]
    push_cast
    ring
  rw [hd,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hs,mul_comm]

theorem interpolate_clock_masks (c : Fin n → ℝ) (ξ : Fin n → ℂ) (s d : ℝ)
    (hs : 0 < s) (hd : 0 < d)
    (hsep : ∀ i j, c i ≠ c j → d ≤ dist (c i) (c j))
    (hnear : ∀ i, dist (ξ i) (clockCenter s (c i)) ≤ d*s/8)
    (ψ : ContDiffBump (0:ℂ)) (hIn : ψ.rIn=1/2) (hOut : ψ.rOut=1)
    (K : ℝ≥0) (hK : LipschitzWith K ψ) :
    ∃ φ : Set.range c → ℂ → ℝ,
      (∀ t, ContDiff ℝ ∞ (φ t)) ∧ (∀ t z, 0≤φ t z ∧ φ t z≤1) ∧
      (∀ (t : Set.range c) z, d*s/4 ≤ dist z (clockCenter s (t:ℝ)) → φ t z=0) ∧
      (∀ t x y, |φ t x-φ t y| ≤ ((K:ℝ)/(d*s/4))*‖x-y‖) ∧
      (∀ t w z, φ t z ≠ 0 → φ w z ≠ 0 → t=w) ∧
      ∀ i, φ ⟨c i,Set.mem_range_self i⟩ (ξ i)=1 := by
  classical
  have hh (t : Set.range c) := radial_window_scaled ψ hIn hOut K hK (clockCenter s (t:ℝ))
    (d*s/4) (by positivity)
  choose φ hφ hφ01 hφ1 hφ0 hφL using hh
  have hD (t w : Set.range c) (htw : t ≠ w) :
      d*s ≤ dist (clockCenter s (t:ℝ)) (clockCenter s (w:ℝ)) := by
    rw [clockCenter_dist s _ _ hs.le,mul_comm d s]
    apply mul_le_mul_of_nonneg_left _ hs.le
    obtain ⟨i,hi⟩ := t.property
    obtain ⟨j,hj⟩ := w.property
    rw [← hi,← hj]
    exact hsep i j (fun h => htw (Subtype.ext (hi.symm.trans (h.trans hj))))
  refine ⟨φ,hφ,hφ01,?_,hφL,?_,?_⟩
  · intro t z hz
    exact hφ0 t z (by simpa only [dist_eq_norm] using hz)
  · intro t w z htz hwz
    by_contra hn
    have ht : dist z (clockCenter s (t:ℝ)) < d*s/4 := by
      by_contra! h
      exact htz (hφ0 t z (by simpa only [dist_eq_norm] using h))
    have hw : dist z (clockCenter s (w:ℝ)) < d*s/4 := by
      by_contra! h
      exact hwz (hφ0 w z (by simpa only [dist_eq_norm] using h))
    have htri := dist_triangle (clockCenter s (t:ℝ)) z (clockCenter s (w:ℝ))
    rw [dist_comm (clockCenter s (t:ℝ)) z] at htri
    have hprod : 0 < d*s := mul_pos hd hs
    linarith [hD t w hn]
  · intro i
    apply hφ1
    have := hnear i
    rw [dist_eq_norm] at this
    linarith

end
end RKClockHistory


namespace RKClockHistory
open Set Metric Filter MeasureTheory ContDiff RKClockHistoryDual RKClockHistoryExt
open scoped BigOperators InnerProductSpace Topology Matrix NNReal Classical
noncomputable section
variable {n : ℕ}

theorem strict_unanchored_obstruction_data (A : Tableau n) (hred : ReducedKeys A)
    (ρ : ℝ) (hρ : 0 < ρ)
    (hNoCert : ¬ ((∀ i, 0 ≤ A.b i) ∧
      ∃ γ : Edges A → ℝ, (∀ e, 0 ≤ γ e) ∧ (certificate A ρ γ).PosSemidef)) :
    ∃ G : Matrix (Fin n) (Fin n) ℝ, G.PosSemidef ∧
      (∀ e, 0 < frobenius (q A ρ e) G) ∧
      ∃ r : Fin n → ℝ, (∀ i, r i≤0) ∧ 0 < 2*(∑ i,A.b i*r i)-frobenius (uniformM A) G := by
  classical
  obtain ⟨G₀,hG₀,hStrict⟩ := strict_gram_exists_for_reduced A hred ρ hρ
  by_contra! hNo
  have hb (i : Fin n) : 0 ≤ A.b i := by
    by_contra! hbi
    let s : ℝ := (|frobenius (uniformM A) G₀|+1)/A.b i
    have hn : s ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by positivity) hbi.le
    let r (j : Fin n) := if j=i then s else 0
    have hr (j) : r j≤0 := by dsimp [r]; split_ifs <;> simp [hn]
    have he : (∑ j,A.b j*r j) = A.b i*s := by simp [r,mul_ite]
    have hmul : A.b i*s=|frobenius (uniformM A) G₀|+1 := by
      dsimp [s]; field_simp [ne_of_lt hbi]
    have hh := hNo G₀ hG₀ hStrict r hr
    rw [he,hmul] at hh
    linarith [le_abs_self (frobenius (uniformM A) G₀),abs_nonneg (frobenius (uniformM A) G₀)]
  apply hNoCert
  refine ⟨hb,certificate_from_nonnegative_gram A ρ G₀ hG₀ hStrict ?_⟩
  intro G hG hq
  by_contra! hneg
  have hlin : Continuous (fun δ : ℝ => frobenius (uniformM A) G +
    δ*frobenius (uniformM A) G₀) := by fun_prop
  have h0 : frobenius (uniformM A) G + 0*frobenius (uniformM A) G₀ < 0 := by simpa
  have ht : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0),
    frobenius (uniformM A) G+δ*frobenius (uniformM A) G₀<0 :=
    mem_nhdsWithin_of_mem_nhds (hlin.continuousAt.eventually (Iio_mem_nhds h0))
  have hb' : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), 0<δ ∧
    frobenius (uniformM A) G+δ*frobenius (uniformM A) G₀<0 := by
    filter_upwards [self_mem_nhdsWithin,ht] with δ hd ht; exact ⟨hd,ht⟩
  obtain ⟨δ,hδ,hneg'⟩ := hb'.exists
  let G' := G + δ • G₀
  have hfrob (M : Matrix (Fin n) (Fin n) ℝ) :
      frobenius M G' = frobenius M G + δ*frobenius M G₀ := by
    unfold RKClockHistoryDual.frobenius G'
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib]
    congr 1
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  have hG' : G'.PosSemidef := hG.add (hG₀.smul hδ.le)
  have hStr (e) : 0 < frobenius (q A ρ e) G' := by
    rw [hfrob]
    exact add_pos_of_nonneg_of_pos (hq e) (mul_pos hδ (hStrict e))
  have hcontr := hNo G' hG' hStr (fun _ => 0) (fun _ => le_rfl)
  simp [hfrob] at hcontr
  linarith


theorem unanchored_bad_certificate_layout
    (A : Tableau n) (hred : ReducedKeys A) (h Λ : ℝ) (hh : 0 < h) (hΛ : 0 < Λ)
    (hNoCert : ¬ ((∀ i, 0 ≤ A.b i) ∧
      ∃ γ : Edges A → ℝ, (∀ e, 0 ≤ γ e) ∧ (certificate A (Λ*h) γ).PosSemidef)) :
    ∃ (p : Fin n → EuclideanSpace ℝ (Option (Fin n))) (r : Fin n → ℝ),
      ∃ Λ₀ : ℝ, 0 < Λ₀ ∧ Λ₀ < Λ ∧
      ‖canonicalGroundUnit (Fin n)‖=1 ∧
      (∀ i, ⟪canonicalGroundUnit (Fin n),p i⟫_ℝ=0) ∧ (∀ i, r i≤0) ∧
      (∀ i j, i ≠ j → A.c i=A.c j →
        ‖p i-p j‖ < Λ₀*‖h • (rayStageVec A p i-rayStageVec A p j)‖) ∧
      0 < 2*h*(∑ i,A.b i*r i) - h^2*pairing (fun i j => m A.a A.b i j) p := by
  let ρ := Λ*h
  obtain ⟨G,hG,hStrict,r,hr,hBad⟩ :=
    strict_unanchored_obstruction_data A hred ρ (mul_pos hΛ hh) hNoCert
  have hcontinuous (e : Edges A) :
      Continuous (fun l : ℝ => frobenius (q A (l*h) e) G) := by
    unfold RKClockHistoryDual.frobenius q
    fun_prop
  have hnear : ∀ᶠ l : ℝ in nhds Λ, ∀ e, 0 < frobenius (q A (l*h) e) G := by
    apply Filter.eventually_all.mpr
    intro e
    exact (hcontinuous e).continuousAt.eventually (Ioi_mem_nhds (hStrict e))
  have hleft : ∀ᶠ l : ℝ in nhdsWithin Λ (Set.Iio Λ), 0 < l ∧ l < Λ ∧
      ∀ e, 0 < frobenius (q A (l*h) e) G := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hΛ),self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds hnear] with l hl hl' hw
    exact ⟨hl,hl',hw⟩
  obtain ⟨Λ₀,hΛ₀,hlt,hStrict₀⟩ := hleft.exists
  let ρ₀ := Λ₀*h
  obtain ⟨p,hu,huo,hGram⟩ := gram_with_canonical_unit_of_psd G hG
  let z : Fin n → ℝ := fun i => h*r i
  have hneg (i : Fin n) : z i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hh.le (hr i)
  have he (e : Edges A) :
      ‖p e.val.1-p e.val.2‖ < Λ₀*‖h • (rayStageVec A p e.val.1-rayStageVec A p e.val.2)‖ := by
    have hd : 0 < frobenius (q A ρ₀ e) (gram p) := by simpa only [hGram] using hStrict₀ e
    rw [q_on_actual_gram] at hd
    have ht := (sq_lt_sq₀ (norm_nonneg _) (by positivity : 0 ≤ ρ₀*‖rayStageVec A p e.val.1-rayStageVec A p e.val.2‖)).mp (sub_pos.mp hd)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hh,← mul_assoc]
    exact ht
  have hpw : pairing (fun i j => m A.a A.b i j) p = frobenius (uniformM A) G := by
    rw [← hGram,frobenius_gram_pairing]
    rfl
  have hmass : (∑ i, A.b i*z i)=h*∑ i,A.b i*r i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [z]
    ring
  refine ⟨p,z,Λ₀,hΛ₀,hlt,hu,huo,hneg,?_,?_⟩
  · intro i j hij htime
    rcases lt_or_gt_of_ne hij with l|l
    · exact he ⟨(i,j),l,htime⟩
    · have hh' := he ⟨(j,i),l,htime.symm⟩
      change ‖p j-p i‖ < Λ₀*‖h • (rayStageVec A p j-rayStageVec A p i)‖ at hh'
      rw [norm_sub_rev (p j) (p i),norm_smul,norm_sub_rev (rayStageVec A p j) (rayStageVec A p i)] at hh'
      rw [norm_smul]
      exact hh'
  · rw [hmass,hpw]
    convert mul_pos (sq_pos_of_pos hh) hBad using 1 <;> ring



def RowSumNodes (A : Tableau n) : Prop := ∀ i, A.c i=∑ j,A.a i j

theorem mergeOne_preserves_row_sum_nodes (A : Tableau (n+1))
    (p : Fin (n+1)) (r : Fin n) (hr : p.succAbove r < p) (hrow : RowSumNodes A) :
    RowSumNodes (mergeOne A p r hr) := by
  intro i
  change A.c (p.succAbove i) =
    ∑ j, (A.a (p.succAbove i) (p.succAbove j) + if j = r then A.a (p.succAbove i) p else 0)
  rw [hrow]
  symm
  simpa [smul_eq_mul] using merge_sum (E:=ℝ) p r (A.a (p.succAbove i)) (fun _ => (1:ℝ)) rfl

theorem exists_reduced_row_sums_same_step (A : Tableau n) (hrow : RowSumNodes A) :
    ∃ (m : ℕ) (_ : m ≤ n) (B : Tableau m),
      ReducedKeys B ∧ RowSumNodes B ∧
      (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        (t h : ℝ) (u : E) (f : ℝ → E → E), step B t h u f = step A t h u f) := by
  classical
  induction n with
  | zero =>
    exact ⟨0, le_rfl, A, fun i => Fin.elim0 i, hrow, fun _ _ _ _ _ _ _ => rfl⟩
  | succ n ih =>
    by_cases hA : ∀ i j, i < j → A.c i=A.c j → A.a i ≠ A.a j
    · refine ⟨n+1,le_rfl,A,?_,hrow,fun _ _ _ _ _ _ _ => rfl⟩
      intro i j hij hci hai
      rcases lt_or_gt_of_ne hij with h | h
      · exact hA i j h hci hai
      · exact hA j i h hci.symm hai.symm
    · push_neg at hA
      obtain ⟨i,j,hij,hc,ha⟩ := hA
      obtain ⟨r,hr⟩ := Fin.exists_succAbove_eq (ne_of_lt hij)
      have hlt : j.succAbove r < j := hr ▸ hij
      rw [← hr] at hc ha
      obtain ⟨m,hm,B,hred,hrow',hstep⟩ := ih (mergeOne A j r hlt)
        (mergeOne_preserves_row_sum_nodes A j r hlt hrow)
      refine ⟨m,Nat.le_succ_of_le hm,B,hred,hrow',?_⟩
      intro H _ _ t h u f
      rw [hstep H t h u f,mergeOne_step A j r hlt hc.symm ha.symm]

theorem actual_constant_step (A : Tableau n) (h : ℝ) :
    step A 0 h (0:ℝ) (fun _ _ => 1) = h*∑ j,A.b j := by
  simp [step,slope,smul_eq_mul]

theorem actual_time_step (A : Tableau n) (h : ℝ) :
    step A 0 h (0:ℝ) (fun t _ => t) = h^2*∑ j,A.b j*A.c j := by
  simp only [step,slope,zero_add,smul_eq_mul]
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

def ClassicalOrderTwoScalar (A : Tableau n) : Prop :=
  ∀ (f : ℝ × ℝ → ℝ) (u : ℝ → ℝ), ContDiff ℝ ⊤ f →
    (∀ᶠ t in 𝓝 0, HasDerivAt u (f (t,u t)) t) →
    ∃ B ε : ℝ, 0 < B ∧ 0 < ε ∧ ∀ h : ℝ, 0<h → h<ε →
      |step A 0 h (u 0) (fun t x => f (t,x))-u h| ≤ B*h^3

theorem local_order_two_forces_clock_moments (A : Tableau n) (ho : ClassicalOrderTwoScalar A) :
    (∑ i,A.b i)=1 ∧ (∑ i,A.b i*A.c i)=1/2 := by
  have small_test (d B ε : ℝ) (hB : 0<B) (hε : 0<ε) (p : ℕ) (hp : p<3)
      (hv : ∀ h : ℝ, 0<h → h<ε → |h^p*d| ≤ B*h^3) : d=0 := by
    by_contra h
    have hd : 0 < |d| := abs_pos.mpr h
    let τ := min (ε/2) (min 1 (|d|/(2*B)))
    have ht : 0<τ := lt_min (half_pos hε) (lt_min zero_lt_one (div_pos hd (by positivity)))
    have hte : τ<ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    have ht1 : τ≤1 := (min_le_right _ _).trans (min_le_left _ _)
    have htd : τ≤|d|/(2*B) := (min_le_right _ _).trans (min_le_right _ _)
    have hw := hv τ ht hte
    rw [abs_mul,abs_of_pos (pow_pos ht _)] at hw
    have hpow : τ^3 ≤ τ^p*τ := by
      rw [← pow_succ]
      exact pow_le_pow_of_le_one ht.le ht1 (by omega)
    have htd' : B*τ ≤ |d|/2 := by
      have hu := (le_div_iff₀ (by positivity : 0 < 2*B)).mp htd
      nlinarith
    have h2 := calc
      τ^p*|d| ≤ B*τ^3 := hw
      _ ≤ B*(τ^p*τ) := mul_le_mul_of_nonneg_left hpow hB.le
      _ = τ^p*(B*τ) := by ring
      _ ≤ τ^p*(|d|/2) := mul_le_mul_of_nonneg_left htd' (pow_nonneg ht.le _)
    exact (not_le_of_gt (mul_lt_mul_of_pos_left (by linarith) (pow_pos ht p))) h2
  constructor
  · obtain ⟨B,ε,hB,hε,h⟩ := ho (fun _ => 1) id contDiff_const
      (Filter.Eventually.of_forall fun t => hasDerivAt_id t)
    apply sub_eq_zero.mp
    refine small_test _ B ε hB hε 1 (by decide) (fun t ht hte => ?_)
    have hv := h t ht hte
    change |step A 0 t 0 (fun _ _ => 1)-t| ≤ _ at hv
    rw [actual_constant_step] at hv
    simpa only [pow_one,mul_sub,mul_one] using hv
  · obtain ⟨B,ε,hB,hε,h⟩ := ho Prod.fst (fun t => t^2/2) contDiff_fst
      (Filter.Eventually.of_forall fun t => by
        convert (hasDerivAt_pow 2 t).div_const 2 using 1 <;> ring)
    apply sub_eq_zero.mp
    refine small_test _ B ε hB hε 2 (by decide) (fun t ht hte => ?_)
    have hv := h t ht hte
    change |step A 0 t (0^2/2) (fun t _ => t)-t^2/2| ≤ _ at hv
    norm_num only [zero_pow (by decide : (2:ℕ)≠0),zero_div] at hv
    rw [actual_time_step] at hv
    simpa only [mul_sub,mul_one_div,mul_one] using hv

theorem two_clock_moments_preserved_by_actual_step (A : Tableau n) {m : ℕ} (B : Tableau m)
    (he : ∀ (t h u : ℝ) (f : ℝ → ℝ → ℝ), step B t h u f=step A t h u f) :
    (∑ i,B.b i) = (∑ i,A.b i) ∧ (∑ i,B.b i*B.c i) = (∑ i,A.b i*A.c i) := by
  constructor
  · simpa [actual_constant_step] using he 0 1 0 (fun _ _ => 1)
  · simpa [actual_time_step] using he 0 1 0 (fun t _ => t)

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]
theorem normalizedGrowth_uniform_quadratic_margin (A : Tableau n) (h : ℝ) (u : H)
    (p : Fin n → H) (r : Fin n → ℝ) (hu : ‖u‖=1) (hp : ∀ i, ⟪u,p i⟫_ℝ=0)
    (hG : 0 < 2*h*(∑ i,A.b i*r i)-h^2*pairing (fun i j => m A.a A.b i j) p) :
    ∃ d : ℝ, 0 < d ∧
      ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0),
        d*δ^2 ≤ ‖u+h • ∑ i,A.b i • witnessSlope A h u p r δ i‖^2-‖u‖^2 := by
  let D (δ : ℝ) (i : Fin n) := 1+h*δ^2*∑ j,A.a i j*radialAmplitude A h (dissNumerator A h p r) δ j
  have hcD (i : Fin n) : ContinuousAt (fun δ => D δ i) 0 := by
    apply continuousAt_const.add ((by fun_prop : ContinuousAt (fun δ : ℝ => h*δ^2) 0).mul _)
    apply ca_finite_sum
    intro j
    exact continuousAt_const.mul (radialAmplitude_cont A h _ j)
  have hDi (i : Fin n) : ∀ᶠ δ in nhds (0:ℝ), D δ i ≠ 0 :=
    (hcD i).eventually (isOpen_ne.mem_nhds (by simp [D] : D 0 i ≠ 0))
  have hDs : ∀ᶠ δ in nhds (0:ℝ), ∀ i, D δ i ≠ 0 := Filter.eventually_all.mpr hDi
  let v (δ : ℝ) (i : Fin n) := normalizedSlope A h u p r δ i
  let F δ := 2*h*(∑ i,A.b i*r i)-h^2*pairing (fun i j => m A.a A.b i j) (v δ)
  have hF : ContinuousAt F 0 := by
    apply continuousAt_const.sub (continuousAt_const.mul _)
    unfold pairing
    apply ca_finite_sum
    intro i
    apply ca_finite_sum
    intro j
    apply continuousAt_const.mul
    exact (normalizedSlope_cont A h u p r i).inner (normalizedSlope_cont A h u p r j)
  have hF0 : 0 < F 0 := by simpa [F,v] using hG
  let d := F 0 / 2
  have hd : 0 < d := half_pos hF0
  have hFp : ∀ᶠ δ in nhds 0, d < F δ :=
    hF.eventually (Ioi_mem_nhds (half_lt_self hF0))
  refine ⟨d,hd,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds hDs,mem_nhdsWithin_of_mem_nhds hFp] with δ hn hpos
  have hh := norm_growth_normalize A h u p r hu hp δ hn
  change _ = δ^2*F δ at hh
  rw [hh]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hpos.le (sq_nonneg δ)


theorem near_unit_exact_samples_radial_budget {I : Type*} [Fintype I]
    (u : H) (hu : ‖u‖=1) (x k : I → H) (r : I → ℝ) (δ : ℝ)
    (hnear : ∀ i, dist (x i) u ≤ 1/4) (hNeg : ∀ i,r i≤0)
    (hExact : ∀ i, ⟪x i,k i⟫_ℝ = δ^2*r i) :
    0 ≤ ∑ i,-⟪x i,k i⟫_ℝ/‖x i‖^2 ∧
      (∑ i,-⟪x i,k i⟫_ℝ/‖x i‖^2) ≤
        δ^2*((16/9)*∑ i,-r i) := by
  have hb (i : I) : 3/4≤‖x i‖ := by
    have h := norm_add_le (u-x i) (x i)
    rw [sub_add_cancel,hu,norm_sub_rev] at h
    have hn := hnear i
    rw [dist_eq_norm] at hn
    linarith
  have hs (i : I) : 9/16≤‖x i‖^2 := by
    have hh := (sq_le_sq₀ (by norm_num : (0:ℝ)≤3/4) (norm_nonneg (x i))).mpr (hb i)
    norm_num at hh ⊢
    exact hh
  constructor
  · apply Finset.sum_nonneg
    intro i _
    rw [hExact,← mul_neg]
    exact div_nonneg (mul_nonneg (sq_nonneg δ) (neg_nonneg.mpr (hNeg i)))
      (sq_nonneg _)
  · rw [← mul_assoc,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [hExact]
    have hn : 0≤δ^2*(-r i) := mul_nonneg (sq_nonneg _) (neg_nonneg.mpr (hNeg i))
    have hpos : 0<‖x i‖^2 := lt_of_lt_of_le (by norm_num) (hs i)
    apply (div_le_iff₀ hpos).2
    have hmult := mul_le_mul_of_nonneg_left (hs i) (show 0≤(16/9)*δ^2*(-r i) from mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (neg_nonneg.mpr (hNeg i)))
    linarith


theorem exact_slice_budget_eventually
    (C K L B R U q Ls : ℝ) (hR : 0<R) (hL : 0≤L)
    (hB : 0≤B) (hK : 0≤K) (hC : 0≤C) (hU : 0≤U) (hq : 0≤q)
    (hslack : L<Ls) :
    let M := 2*B+2*q*L+2*U+1
    let Lm := (L+Ls)/2
    ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), 0<δ ∧ δ≤1 ∧
      (∀ D : ℝ, 0≤D → D≤δ^2*U →
        L+q*(2*L*δ^2)*(K/(R*δ))+
          C*(2*(δ*B)+q*(2*L*δ^2))+
          D*(1+2*K/(R*δ)) ≤ Lm ∧
        2*(δ*B)+q*(2*L*δ^2)+2*D ≤ δ*M) ∧
      Lm+2*K*(δ*M)≤Ls := by
  dsimp only
  let M := 2*B+2*q*L+2*U+1
  let Lm := (L+Ls)/2
  have hLm : L<Lm ∧ Lm<Ls := by dsimp [Lm]; constructor <;> linarith
  let P (δ : ℝ) := L + q*2*L*δ*K/R + C*(2*(δ*B)+q*(2*L*δ^2)) +
    δ^2*U + 2*δ*U*K/R
  have hP : ContinuousAt P 0 := by dsimp only [P]; fun_prop
  have hp0 : P 0 < Lm := by simpa [P] using hLm.1
  have tP : ∀ᶠ δ : ℝ in nhds (0:ℝ), P δ<Lm := hP.eventually (Iio_mem_nhds hp0)
  have hRema : ContinuousAt (fun δ : ℝ => Lm+2*K*(δ*M)) 0 := by fun_prop
  have tL : ∀ᶠ δ : ℝ in nhds (0:ℝ), Lm+2*K*(δ*M)<Ls :=
    hRema.eventually (Iio_mem_nhds (by simpa using hLm.2))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num)),
    mem_nhdsWithin_of_mem_nhds tP,mem_nhdsWithin_of_mem_nhds tL] with δ hd hd1 hp hl
  have hδ : 0<δ := hd
  have hδ1 : δ≤1 := le_of_lt hd1
  refine ⟨hδ,hδ1,?_,hl.le⟩
  intro D hD hDU
  constructor
  · have hmul : 0≤1+2*K/(R*δ) := by positivity
    have ha := mul_le_mul_of_nonneg_right hDU hmul
    have heq : L+q*(2*L*δ^2)*(K/(R*δ))+C*(2*(δ*B)+q*(2*L*δ^2))+
        δ^2*U*(1+2*K/(R*δ))=P δ := by
      dsimp [P]
      field_simp [ne_of_gt hR,ne_of_gt hδ]
      <;> ring
    exact (add_le_add_left ha _).trans (heq.trans_le hp.le)
  · have hd2 : δ^2≤δ := by nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδ1)]
    have ha := mul_le_mul_of_nonneg_left hd2 (show 0≤2*q*L by positivity)
    have hb : D≤δ*U := hDU.trans (mul_le_mul_of_nonneg_right hd2 hU)
    dsimp [M] at *
    nlinarith


theorem strict_layout_produces_clock_slices
    (A : Tableau n) (h L : ℝ) (hh : 0<h) (hL : 0<L)
    (u : H) (p : Fin n → H) (r : Fin n → ℝ)
    (hu : ‖u‖=1) (horth : ∀ i, ⟪u,p i⟫_ℝ=0) (hr : ∀ i, r i≤0)
    (hstrict : ∀ i j, i≠j → A.c i=A.c j →
      ‖p i-p j‖ < L*‖h • (rayStageVec A p i-rayStageVec A p j)‖)
    (hbad : 0 < 2*h*(∑ i,A.b i*r i)-h^2*pairing (fun i j => m A.a A.b i j) p) :
    ∃ Ls M d : ℝ, 0≤Ls ∧ Ls<L ∧ 0<M ∧ 0<d ∧
      ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), 0<δ ∧
        (∀ i, dist (witnessState A h u p r δ i) u≤1/4) ∧
        d*δ^2 ≤ ‖u+h • ∑ i,A.b i • witnessSlope A h u p r δ i‖^2-‖u‖^2 ∧
        ∃ g : Set.range A.c → H → H,
          (∀ t, ContDiff ℝ ∞ (g t)) ∧ (∀ t x, ⟪x,g t x⟫_ℝ ≤ 0) ∧
          (∀ i, g ⟨A.c i,Set.mem_range_self i⟩ (witnessState A h u p r δ i) =
            witnessSlope A h u p r δ i) ∧
          (∀ t x, 1/2 ≤ ‖x-u‖ → g t x=0) ∧
          (∀ t x, ‖g t x‖≤M*δ) ∧
          ∀ t x y, ‖g t x-g t y‖≤Ls*‖x-y‖ := by
  classical
  obtain ⟨L₀,R,B,hLL,hR,hB,hEnd⟩ := every_small_amplitude_has_actual_instability_samples A 0 h L hh hL
    u p r hu horth hr hstrict hbad
  obtain ⟨d,hd,hEnergy⟩ := normalizedGrowth_uniform_quadratic_margin A h u p r hu horth hbad
  let Ls := ((L₀:ℝ)+L)/2
  have hLs0 : 0≤Ls := by dsimp [Ls]; positivity
  have hLs : Ls<L := by dsimp [Ls]; linarith
  have hLs' : (L₀:ℝ)<Ls := by dsimp [Ls]; linarith
  let U := (16/9:ℝ)*∑ i,-r i
  have hU : 0≤U := mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => neg_nonneg.mpr (hr i))
  let M := 2*B+2*(Fintype.card (Fin n):ℝ)*(L₀:ℝ)+2*U+1
  have hM : 0<M := by dsimp [M]; positivity
  let ψ : ContDiffBump (0:H) := ⟨1/2,1,by norm_num,by norm_num⟩
  obtain ⟨K,hψ⟩ := compact_contDiff_lipschitz (ψ : H → ℝ) ψ.contDiff ψ.hasCompactSupport
  obtain ⟨CT,hC⟩ := compact_contDiff_lipschitz (sampleProjection u)
    (sampleProjection_structure u hu).1 (sampleProjection_structure u hu).2.1
  have hsR : ∀ᶠ δ : ℝ in nhds (0:ℝ), R*δ < 3/4 := by
    have hc : ContinuousAt (fun δ : ℝ => R*δ) 0 := by fun_prop
    exact hc.eventually (Iio_mem_nhds (by norm_num : R*0 < 3/4))
  have hBud := exact_slice_budget_eventually CT K L₀ B R U (Fintype.card (Fin n)) Ls
    hR L₀.2 hB.le K.2 CT.2 hU (by positivity) hLs'
  refine ⟨Ls,M,d,hLs0,hLs,hM,hd,?_⟩
  filter_upwards [hEnd,hEnergy,hBud,mem_nhdsWithin_of_mem_nhds hsR] with δ hEnd' hEng hB' hSmall
  rcases hEnd' with ⟨hδ,hKn,hX,hD,hsep,hpair,_⟩
  obtain ⟨_,_,hBand,hCut⟩ := hB'
  let x := witnessState A h u p r δ
  let k := witnessSlope A h u p r δ
  have hNear (i) : dist (x i) u≤1/4 := (hX i).le
  obtain ⟨hD0,hDU⟩ := near_unit_exact_samples_radial_budget u hu x k r δ hNear hr hD
  obtain ⟨hΛ,hMag⟩ := hBand _ hD0 hDU
  have hBall (i) : ‖x i‖+R*δ≤2 := by
    have hn := norm_add_le (x i-u) u
    rw [sub_add_cancel,hu] at hn
    have hi := hNear i
    rw [dist_eq_norm] at hi
    linarith
  obtain ⟨g,hgS,hgSem,hgAt,hgSupp,hgBound,hgLip⟩ :=
    exact_compact_clock_slice_family MeasureTheory.volume u hu CT hC A.c x k L₀
      (δ*B) (R*δ) 2 (δ^2) (((L₀:ℝ)+Ls)/2) (δ*M)
      (by positivity) (by positivity) (by norm_num) (by positivity)
      hNear hBall
      (fun i j ht hij => by
        simpa [mul_comm] using hsep i j hij (by rw [ht]))
      hKn
      (fun i => by rw [hD]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg δ) (hr i))
      (fun i j ht => hpair i j (by rw [ht]))
      ψ rfl rfl K hψ
      (by simpa [div_eq_mul_inv,mul_comm] using hΛ)
      (by simpa [M] using hMag)
  refine ⟨hδ,hNear,hEng,g,hgS,hgSem,hgAt,hgSupp,?_,?_⟩
  · intro t y
    simpa [mul_comm] using hgBound t y
  · intro t y z
    exact (hgLip t y z).trans (mul_le_mul_of_nonneg_right (by simpa [M] using hCut) (norm_nonneg _))

end

theorem clock_masks_supported_in_common_ball
    (c : Fin n → ℝ) (s d : ℝ) (hs : 0≤s)
    (φ : Set.range c → ℂ → ℝ)
    (hφsup : ∀ (t : Set.range c) z, d*s/4≤dist z (clockCenter s (t:ℝ)) → φ t z=0) :
    ∀ t z, d*s/4+s*(∑ i,|c i|) < dist z (1:ℂ) → φ t z=0 := by
  classical
  intro t z hz
  obtain ⟨i,hi⟩ := t.property
  have hcen : dist (clockCenter s (t:ℝ)) (1:ℂ) ≤ s*(∑ i,|c i|) := by
    have h1 : clockCenter s 0=1 := by simp [clockCenter]
    rw [← h1,clockCenter_dist _ _ _ hs,Real.dist_eq,sub_zero,← hi]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (fun j (_ : j ∈ Finset.univ) => abs_nonneg (c j)) (Finset.mem_univ i)) hs
  exact hφsup t z (by linarith [dist_triangle z (clockCenter s (t:ℝ)) (1:ℂ)])


theorem exact_smooth_autonomous_growth_of_failed_certificate
    (A : Tableau n) (hred : ReducedKeys A) (hrow : RowSumNodes A)
    (hb : (∑ j,A.b j)=1) (hb2 : (∑ j,A.b j*A.c j)=1/2)
    (h L : ℝ) (hh : 0<h) (hL : 0<L)
    (hNoCert : ¬ ((∀ i, 0≤A.b i) ∧
      ∃ γ : Edges A → ℝ, (∀ e, 0≤γ e) ∧ (certificate A (h*L) γ).PosSemidef)) :
    let H := EuclideanSpace ℝ (Option (Fin n))
    ∃ f : ClockHilbert H → ClockHilbert H,
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ (∀ z, ⟪z,f z⟫_ℝ≤0) ∧
      (∀ z w, ‖f z-f w‖≤L*‖z-w‖) ∧
      ‖joinClock 1 (canonicalGroundUnit (Fin n))‖ <
        ‖step A 0 h (joinClock 1 (canonicalGroundUnit (Fin n))) (fun _ z => f z)‖ := by
  classical
  dsimp only
  let H := EuclideanSpace ℝ (Option (Fin n))
  let u : H := canonicalGroundUnit (Fin n)
  obtain ⟨p,r,L₀,hL₀,hL₀L,hu,hOrth,hr,hPair,hBad⟩ :=
    unanchored_bad_certificate_layout A hred h L hh hL (by simpa [mul_comm] using hNoCert)
  obtain ⟨Ls,M,d,hLs,hLsL,hM,hd,hSlices⟩ :=
    strict_layout_produces_clock_slices A h L₀ hh hL₀ u p r hu hOrth hr hPair hBad
  obtain ⟨Cp,hCp,hPert⟩ := actualClock_stage_second_order_bound A hrow
  obtain ⟨Cq,hCq,hClockEnergy⟩ := actualClock_squared_norm_error_order_four A hrow hb hb2
  obtain ⟨D,hD,hSep⟩ := finite_clock_time_gap A.c
  let ψ : ContDiffBump (0:ℂ) := ⟨1/2,1,by norm_num,by norm_num⟩
  obtain ⟨K,hK⟩ := compact_contDiff_lipschitz (ψ : ℂ → ℝ) ψ.contDiff ψ.hasCompactSupport
  let base : ClockHilbert H := joinClock 1 u
  let θ : ContDiffBump base := ⟨1/2,1,by norm_num,by norm_num⟩
  obtain ⟨K₀,hK₀⟩ := clockBase_smooth_compact_lipschitz (θ : ClockHilbert H → ℝ)
    θ.contDiff θ.hasCompactSupport
  let N : ℝ := Fintype.card (Set.range A.c)
  let Z := 4*N*(K:ℝ)*M/D
  have hChoice := clock_frequency_and_amplitude_eventual_compatibility h d Cq Cp Z K₀ Ls L D
    hh hd (hLsL.trans hL₀L) hD
  have hProx (i : Fin n) : ∀ᶠ ε : ℝ in nhds 0,
      ‖stage A 0 h (1:ℂ) (fun _ z => rotateClock (ε^2) z) i-1‖<1/4 := by
    exact (actual_clock_stage_frequency_tendsto A h i).eventually
      (Metric.ball_mem_nhds 1 (by norm_num : (0:ℝ)<1/4))
  have hProxAll := Filter.eventually_all.mpr hProx
  have hAll := (hChoice.and ((positive_power_three_locally.eventually hSlices).and
    ((positive_frequency_locally h).eventually hPert))).and
    (((positive_frequency_locally h).eventually hClockEnergy).and
      (mem_nhdsWithin_of_mem_nhds hProxAll))
  obtain ⟨ε,⟨⟨hε,hDominates,hFit,hBudget⟩,⟨hδ,hNear,hGrowth,g,hgs,hSem,hAt,hSupp,hMag,hLip⟩,hPert'⟩,
    hClockEnergy',hProx'⟩ := hAll.exists
  let freq := ε^2
  let s := h*freq
  let δ := ε^3
  let ξ (i : Fin n) := stage A 0 h (1:ℂ) (fun _ z => rotateClock freq z) i
  let x := witnessState A h u p r δ
  let k := witnessSlope A h u p r δ
  have hs : 0<s := by dsimp [s,freq]; positivity
  have hMaskFit (i) : dist (ξ i) (clockCenter s (A.c i))≤D*s/8 := by
    rw [dist_eq_norm]
    dsimp only [ξ,clockCenter]
    rw [actual_clock_stage_rescale]
    exact (hPert' i).trans hFit
  obtain ⟨φ,hφS,hφ01,hφsupp,hφLip,hDis,hφone⟩ :=
    interpolate_clock_masks A.c ξ s D hs hD hSep hMaskFit ψ rfl rfl K hK
  let C := (K:ℝ)/(D*s/4)
  let Rz := D*s/4+s*(∑ i,|A.c i|)
  have hBudget' : freq*(K₀:ℝ)+Ls+N*C*(M*δ)≤L := by
    have e : N*C*(M*δ)=Z*(ε^3/(h*ε^2)) := by
      dsimp [Z,C,s,freq,δ]
      field_simp [ne_of_gt hD,ne_of_gt hh,ne_of_gt hε]
      <;> ring
    rw [e]
    exact hBudget.le
  have hTheta (i : Fin n) : θ (joinClock (ξ i) (x i))=1 := by
    apply θ.one_of_mem_closedBall
    rw [Metric.mem_closedBall,dist_eq_norm]
    have e : joinClock (ξ i) (x i)-base = joinClock (ξ i-1) (x i-u) := by
      rfl
    rw [e]
    have hU := joinClock_energy (ξ i-1) (x i-u)
    have hOne : ‖ξ i-1‖≤1/4 := (hProx' i).le
    have hTwo := hNear i
    rw [dist_eq_norm] at hTwo
    have hS1 := (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1/4)).mpr hOne
    have hS2 := (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1/4)).mpr hTwo
    change ‖joinClock (ξ i-1) (x i-u)‖≤1/2
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    nlinarith
  have hEnergy : |‖step A 0 h (1:ℂ) (fun _ z => rotateClock freq z)‖^2-1| <
      ‖u+h • ∑ i,A.b i • k i‖^2-‖u‖^2 := by
    rw [actual_clock_step_rescale]
    exact (hClockEnergy'.trans_lt hDominates).trans_le hGrowth
  have hx (i : Fin n) : x i=u+h • ∑ j,A.a i j • k j := rfl
  exact autonomous_violation_from_clocked_actual_samples A h freq L Ls (M*δ) C (1/2) Rz
    (sq_nonneg _) hLs (by positivity) (by dsimp [C]; positivity)
    u x k hx θ θ.contDiff θ.hasCompactSupport K₀ hK₀ φ g hφS hgs hφ01
    (clock_masks_supported_in_common_ball A.c s D hs.le φ hφsupp)
    (fun i y hy => hSupp i y (by simpa [dist_eq_norm] using hy.le))
    hφLip hDis hMag hLip hSem hBudget' hTheta hφone hAt hEnergy


def FixedStepAutonomousStable (A : Tableau n) (h L : ℝ) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (u : E) (f : E → E),
    (∀ x, ⟪x,f x⟫_ℝ ≤ 0) →
    (∀ x y, ‖f x-f y‖≤L*‖x-y‖) →
    ‖step A 0 h u (fun _ x => f x)‖≤‖u‖

def FixedStepNonautonomousStable (A : Tableau n) (h L : ℝ) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (t : ℝ) (u : E) (f : ℝ → E → E),
    (∀ s x, ⟪x,f s x⟫_ℝ ≤ 0) →
    (∀ s x y, ‖f s x-f s y‖≤L*‖x-y‖) →
    ‖step A t h u f‖≤‖u‖

theorem autonomous_nonauto_equivalence_reduced
    (A : Tableau n) (hred : ReducedKeys A)
    (hrow : RowSumNodes A) (hb : (∑ j,A.b j)=1) (hb2 : (∑ j,A.b j*A.c j)=1/2)
    (h L : ℝ) (hh : 0<h) (hL : 0<L) :
    FixedStepAutonomousStable A h L ↔ FixedStepNonautonomousStable A h L := by
  classical
  constructor
  · intro hAuto
    have hc : (∀ i, 0≤A.b i) ∧
        ∃ γ : Edges A → ℝ, (∀ e, 0≤γ e) ∧ (certificate A (h*L) γ).PosSemidef := by
      by_contra hn
      obtain ⟨f,_,_,hSem,hLip,hGrow⟩ :=
        exact_smooth_autonomous_growth_of_failed_certificate A hred hrow hb hb2 h L hh hL hn
      have hBound := hAuto _ (joinClock 1 (canonicalGroundUnit (Fin n))) f hSem hLip
      exact not_lt_of_ge hBound hGrow
    have hUnif := (exact_uniform_criterion_for_reduced A hred (h*L) (mul_pos hh hL)).mpr hc
    intro E _ _ _ t u f hf hLip
    exact hUnif E t h L u f hh.le hL.le le_rfl hf hLip
  · intro hNon E _ _ _ u f hf hLip
    exact hNon E 0 u (fun _ x => f x) (fun _ => hf) (fun _ => hLip)


theorem rk_fixed_step_autonomous_iff_nonautonomous
    (A : Tableau n) (hrow : RowSumNodes A) (hOrder : ClassicalOrderTwoScalar A)
    (h L : ℝ) (hh : 0<h) (hL : 0<L) :
    FixedStepAutonomousStable A h L ↔ FixedStepNonautonomousStable A h L := by
  obtain ⟨m,_,B,hred,hBrow,hstep⟩ := exists_reduced_row_sums_same_step A hrow
  obtain ⟨h₁,h₂⟩ := local_order_two_forces_clock_moments A hOrder
  obtain ⟨he₁,he₂⟩ := two_clock_moments_preserved_by_actual_step A B (hstep ℝ)
  have hB := autonomous_nonauto_equivalence_reduced B hred hBrow
    (he₁.trans h₁) (he₂.trans h₂) h L hh hL
  constructor
  · intro hA
    have hAutoB : FixedStepAutonomousStable B h L := by
      intro E _ _ _ u f hSem hLip
      rw [hstep E]
      exact hA E u f hSem hLip
    intro E _ _ _ t u f hSem hLip
    rw [← hstep E]
    exact hB.mp hAutoB E t u f hSem hLip
  · intro hNon E _ _ _ u f hSem hLip
    exact hNon E 0 u (fun _ x => f x) (fun _ => hSem) (fun _ => hLip)

end
end RKClockHistory
#print axioms RKClockHistory.rk_fixed_step_autonomous_iff_nonautonomous
