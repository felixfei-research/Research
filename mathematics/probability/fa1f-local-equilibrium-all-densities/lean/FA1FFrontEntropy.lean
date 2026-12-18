import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
set_option linter.unusedSectionVars false
open scoped BigOperators
namespace FA1F
noncomputable section
variable {U S : Type*} [Fintype U] [Fintype S] [Nonempty S]
def mass (R : U → S → ℝ) (u : U) := ∑ s, R u s
def cond (R : U → S → ℝ) (u : U) (s : S) := R u s / mass R u
def KL (a μ : S → ℝ) := ∑ s, a s * Real.log (a s / μ s)
def A (q : ℝ) (R : U → S → ℝ) := fun u s => q * R u s
def D (p : ℝ) (T : U → S → ℝ) := fun u s => p * T u s
def theta (p : ℝ) := -Real.log p
def source (R : U → S → ℝ) (ν : U → ℝ) (μ : S → ℝ) (u : U) (s : S) :=
  R u s / (ν u * μ s)
def target (T : U → S → ℝ) (q : ℝ) (ν : U → ℝ) (u : U) :=
  mass T u / (q * ν u)

theorem mass_pos (R : U → S → ℝ) (h : ∀ u s, 0 < R u s) (u : U) :
    0 < mass R u :=
  Finset.sum_pos (fun s _ => h u s) Finset.univ_nonempty

theorem cond_sum (R : U → S → ℝ) (h : ∀ u s, 0 < R u s) (u : U) :
    ∑ s, cond R u s = 1 := by
  simp only [cond, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (ne_of_gt (mass_pos R h u))

theorem mass_scale (k : ℝ) (R : U → S → ℝ) (u : U) :
    mass (fun i j => k*R i j) u = k * mass R u := by
  simp [mass,Finset.mul_sum]

theorem cond_scale (k : ℝ) (hk : k ≠ 0) (R : U → S → ℝ) (u : U) (s : S) :
    cond (fun i j => k*R i j) u s = cond R u s := by
  simp only [cond,mass_scale]
  by_cases hm : mass R u = 0
  · simp [hm]
  · field_simp

theorem point_log (R T : U → S → ℝ) (p q : ℝ) (ν : U → ℝ) (μ : S → ℝ)
    (hR : ∀ u s, 0 < R u s) (hT : ∀ u s, 0 < T u s) (hp : 0 < p) (hq : 0 < q)
    (hν : ∀ u, 0 < ν u) (hμ : ∀ s, 0 < μ s) (u : U) (s : S) :
    Real.log (target T q ν u) - Real.log (source R ν μ u s) =
      Real.log (mass (D p T) u / mass (A q R) u) + theta p -
      Real.log (cond R u s / μ s) := by
  have hRu := mass_pos R hR u
  have hTu := mass_pos T hT u
  unfold target source theta A D cond
  rw [mass_scale, mass_scale]
  rw [Real.log_div (ne_of_gt hTu) (mul_ne_zero (ne_of_gt hq) (ne_of_gt (hν u))),
    Real.log_div (ne_of_gt (hR u s)) (mul_ne_zero (ne_of_gt (hν u)) (ne_of_gt (hμ s))),
    Real.log_div (mul_ne_zero (ne_of_gt hp) (ne_of_gt hTu)) (mul_ne_zero (ne_of_gt hq) (ne_of_gt hRu)),
    Real.log_div (div_ne_zero (ne_of_gt (hR u s)) (ne_of_gt hRu)) (ne_of_gt (hμ s)),
    Real.log_div (ne_of_gt (hR u s)) (ne_of_gt hRu),
    Real.log_mul (ne_of_gt hq) (ne_of_gt (hν u)),
    Real.log_mul (ne_of_gt (hν u)) (ne_of_gt (hμ s)),
    Real.log_mul (ne_of_gt hp) (ne_of_gt hTu),
    Real.log_mul (ne_of_gt hq) (ne_of_gt hRu)]
  ring

theorem cross_log (a d μ : S → ℝ) (ha : ∀ s, 0 < a s)
    (hd : ∀ s, 0 < d s) (hμ : ∀ s, 0 < μ s) :
    (∑ s, d s * Real.log (a s / μ s)) = KL d μ - KL d a := by
  unfold KL
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rw [Real.log_div (ne_of_gt (ha s)) (ne_of_gt (hμ s)),
      Real.log_div (ne_of_gt (hd s)) (ne_of_gt (hμ s)),
      Real.log_div (ne_of_gt (hd s)) (ne_of_gt (ha s))]
  ring

theorem sum_weight (R : U → S → ℝ) (h : ∀ u s, 0 < R u s) (u : U) (g : S → ℝ) :
    (∑ s, R u s * g s) = mass R u * (∑ s, cond R u s * g s) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  unfold cond
  have hn := ne_of_gt (mass_pos R h u)
  field_simp

theorem push_pop_at (R T : U → S → ℝ) (p q : ℝ) (ν : U → ℝ) (μ : S → ℝ)
    (hR : ∀ u s, 0 < R u s) (hT : ∀ u s, 0 < T u s) (hp : 0 < p) (hq : 0 < q)
    (hν : ∀ u, 0 < ν u) (hμ : ∀ s, 0 < μ s) (u : U) :
    (∑ s, (A q R u s-D p T u s) *
      (Real.log (target T q ν u) - Real.log (source R ν μ u s))) =
    theta p * (mass (A q R) u-mass (D p T) u) -
    (mass (A q R) u-mass (D p T) u) * Real.log (mass (A q R) u / mass (D p T) u) -
    mass (A q R) u * KL (cond R u) μ + mass (D p T) u * KL (cond T u) μ -
    mass (D p T) u * KL (cond T u) (cond R u) := by
  have hAS : ∀ i j, 0 < A q R i j := fun i j => mul_pos hq (hR i j)
  have hDS : ∀ i j, 0 < D p T i j := fun i j => mul_pos hp (hT i j)
  have hAr := mass_pos (A q R) hAS u
  have hDr := mass_pos (D p T) hDS u
  simp_rw [point_log R T p q ν μ hR hT hp hq hν hμ u]
  simp_rw [mul_sub, sub_mul]
  simp only [Finset.sum_sub_distrib,← Finset.sum_mul]
  change mass (A q R) u * _ - mass (D p T) u * _ -
    ((∑ s, A q R u s * Real.log (cond R u s / μ s)) -
     (∑ s, D p T u s * Real.log (cond R u s / μ s))) = _
  rw [sum_weight (A q R) hAS, sum_weight (D p T) hDS]
  simp_rw [show cond (A q R) u = cond R u by
      funext s; exact cond_scale q (ne_of_gt hq) R u s,
    show cond (D p T) u = cond T u by
      funext s; exact cond_scale p (ne_of_gt hp) T u s]
  rw [cross_log (cond R u) (cond T u) μ (fun s => div_pos (hR u s) (mass_pos R hR u))
    (fun s => div_pos (hT u s) (mass_pos T hT u)) hμ]
  unfold KL
  rw [Real.log_div (ne_of_gt hAr) (ne_of_gt hDr), Real.log_div (ne_of_gt hDr) (ne_of_gt hAr)]
  ring

def v (R T : U → S → ℝ) (p q : ℝ) := ∑ u, (mass (A q R) u - mass (D p T) u)
def J (R T : U → S → ℝ) (p q : ℝ) :=
  ∑ u, (mass (A q R) u-mass (D p T) u) * Real.log (mass (A q R) u / mass (D p T) u)
def entropyIncrement (R : U → S → ℝ) (μ : S → ℝ) := ∑ u, mass R u * KL (cond R u) μ
def crossIncrement (R T : U → S → ℝ) (p : ℝ) :=
  ∑ u, mass (D p T) u * KL (cond T u) (cond R u)
def shiftTotal (R T : U → S → ℝ) (p q : ℝ) (ν : U → ℝ) (μ : S → ℝ) :=
  ∑ u, ∑ s, (A q R u s-D p T u s) *
      (Real.log (target T q ν u) - Real.log (source R ν μ u s))

theorem shift_identity (R T : U → S → ℝ) (p q : ℝ) (ν : U → ℝ) (μ : S → ℝ)
    (hR : ∀ u s, 0 < R u s) (hT : ∀ u s, 0 < T u s) (hp : 0 < p) (hq : 0 < q)
    (hν : ∀ u, 0 < ν u) (hμ : ∀ s, 0 < μ s) :
    shiftTotal R T p q ν μ =
    theta p * v R T p q - J R T p q - q*entropyIncrement R μ +
    p*entropyIncrement T μ - crossIncrement R T p := by
  unfold shiftTotal
  simp_rw [push_pop_at R T p q ν μ hR hT hp hq hν hμ]
  unfold v J entropyIncrement crossIncrement
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib, Finset.mul_sum]
  unfold A D
  simp_rw [mass_scale, mul_assoc]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]

theorem normalized_front_mass (R T : U → S → ℝ) (p q : ℝ)
    (hR : (∑ u, mass R u) = 1) :
    v R T p q = q - p * (∑ u, mass T u) := by
  unfold v A D
  simp only [Finset.sum_sub_distrib,mass_scale,← Finset.mul_sum,hR,mul_one]

#print axioms shift_identity

#print axioms push_pop_at
end
end FA1F
