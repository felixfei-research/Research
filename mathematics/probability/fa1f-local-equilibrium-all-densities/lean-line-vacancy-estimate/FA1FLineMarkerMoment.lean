import FA1FLineFollowingVacancy
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Algebra.InfiniteSum.Real
open scoped BigOperators
noncomputable section
namespace FA1FLine

variable {A : Type*} [Fintype A]

def lineWeight (q : ℝ) (a : A × Bool) : ℝ :=
  (if a.2 then q else 1-q)/(Fintype.card A:ℝ)

def eventOf (site : A→ℤ) (a : A × Bool) : Ring := (site a.1,a.2)

lemma lineWeight_nonneg {q : ℝ} (hq : 0≤q) (hQ : q≤1) (a : A × Bool) : 0≤lineWeight q a := by
  unfold lineWeight
  split
  · positivity
  · have h := sub_nonneg.mpr hQ
    positivity

lemma finiteMarkedRingMoment (site : A↪ℤ) [Nonempty A] {q θ : ℝ}
    (hQ : q≤1) (hθ : 0≤θ) (y : Tracked) :
    (∑ a : A × Bool, lineWeight q a * Real.exp (θ*(increment (eventOf site a) y:ℝ))) ≤
      1+(1-q)*(Real.exp θ-1)/(Fintype.card A:ℝ) := by
  classical
  let m : ℝ := Fintype.card A
  have hm : 0<m := by unfold m; exact_mod_cast Fintype.card_pos (α:=A)
  have he : 0≤Real.exp θ-1 := sub_nonneg.mpr (by simpa using Real.exp_le_exp.mpr hθ)
  let C : ℝ := (1-q)*(Real.exp θ-1)/m
  have hC : 0≤C := div_nonneg (mul_nonneg (sub_nonneg.mpr hQ) he) hm.le
  have H (a : A) : (∑ b : Bool, lineWeight q (a,b) *
        Real.exp (θ*(increment (eventOf site (a,b)) y:ℝ))) ≤
        m⁻¹ + (if site a=y.2 then C else 0) := by
    simp only [Fintype.sum_bool]
    have E1 : increment (eventOf site (a,true)) y=0 := by
      simp [increment,eventOf,healsTrack]
    have E2 : increment (eventOf site (a,false)) y=0 ∨
        (site a=y.2 ∧ increment (eventOf site (a,false)) y=1) := by
      unfold increment
      split
      · rename_i hb
        exact Or.inr ⟨((healsTrack_spec _ _).mp hb).1,rfl⟩
      · exact Or.inl rfl
    simp only [E1,Nat.cast_zero,mul_zero,Real.exp_zero,mul_one,lineWeight,if_true,
      Bool.false_eq_true,if_false]
    rcases E2 with E|⟨E,HE⟩
    · simp only [E,Nat.cast_zero,mul_zero,Real.exp_zero,mul_one]
      have EE : q/(Fintype.card A:ℝ)+(1-q)/(Fintype.card A:ℝ)=m⁻¹ := by
        change q/m+(1-q)/m=m⁻¹; field_simp; ring
      rw [EE]
      exact le_add_of_nonneg_right (by split <;> positivity)
    · simp only [HE,Nat.cast_one,mul_one,E,if_true]
      dsimp [C]
      apply le_of_eq
      field_simp
      ring
  rw [Fintype.sum_prod_type]
  apply (Finset.sum_le_sum (fun a _=>H a)).trans
  rw [Finset.sum_add_distrib]
  have HC : (∑ a : A, if site a = y.2 then C else 0) ≤ C := by
    by_cases hx : ∃ a : A, site a=y.2
    · obtain ⟨b,hb⟩ := hx
      have E (a : A) : (if site a=y.2 then C else 0) = if a=b then C else 0 := by
        rw [← hb]; simp [site.injective.eq_iff]
      simp [E]
    · have E (a : A) : ¬site a=y.2 := fun h=>hx ⟨a,h⟩
      simp [E,hC]
  have Hm : (∑ _ : A, m⁻¹)=1 := by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ hm.ne'
  rw [Hm]
  exact add_le_add_left HC _

def countMoment (site : A→ℤ) (q θ : ℝ) : ℕ→Tracked→ℝ
  | 0, _ => 1
  | k+1, y => ∑ a : A × Bool, lineWeight q a *
      Real.exp (θ*(increment (eventOf site a) y:ℝ)) *
        countMoment site q θ k (markedRefresh (eventOf site a) y)

theorem countMoment_adapted_bound (site : A↪ℤ) [Nonempty A] {q θ : ℝ}
    (hq : 0≤q) (hQ : q≤1) (hθ : 0≤θ) (k : ℕ) (y : Tracked) :
    countMoment site q θ k y ≤ (1+(1-q)*(Real.exp θ-1)/(Fintype.card A:ℝ))^k := by
  let C : ℝ := 1+(1-q)*(Real.exp θ-1)/(Fintype.card A:ℝ)
  have hC : 0≤C := by
    have h : 0≤Real.exp θ-1 := sub_nonneg.mpr (by simpa using Real.exp_le_exp.mpr hθ)
    have h' := sub_nonneg.mpr hQ
    unfold C
    positivity
  induction k generalizing y with
  | zero => simp [countMoment]
  | succ k ih =>
    change (∑ a : A × Bool, lineWeight q a * Real.exp (θ*(increment (eventOf site a) y:ℝ)) *
      countMoment site q θ k (markedRefresh (eventOf site a) y)) ≤ C^(k+1)
    calc
      _ ≤ ∑ a : A × Bool, lineWeight q a * Real.exp (θ*(increment (eventOf site a) y:ℝ)) * C^k :=
        Finset.sum_le_sum (fun a _=>mul_le_mul_of_nonneg_left (ih _) <|
          mul_nonneg (lineWeight_nonneg hq hQ a) (Real.exp_nonneg _))
      _ = (∑ a : A × Bool, lineWeight q a * Real.exp (θ*(increment (eventOf site a) y:ℝ))) * C^k :=
        (Finset.sum_mul ..).symm
      _ ≤ C*C^k := mul_le_mul_of_nonneg_right (finiteMarkedRingMoment site hQ hθ y) (pow_nonneg hC _)
      _ = C^(k+1) := (pow_succ' ..).symm

theorem countMoment_nonnegative (site : A→ℤ) {q θ : ℝ} (hq : 0≤q) (hQ : q≤1) (k : ℕ)
    (y : Tracked) : 0≤countMoment site q θ k y := by
  induction k generalizing y with
  | zero => exact zero_le_one
  | succ k ih =>
    exact Finset.sum_nonneg fun a _=>mul_nonneg
      (mul_nonneg (lineWeight_nonneg hq hQ a) (Real.exp_nonneg _)) (ih _)

def continuousCountMoment (site : A→ℤ) (q θ t : ℝ) (y : Tracked) : ℝ :=
  Real.exp (-((Fintype.card A:ℝ)*t)) * ∑' k : ℕ, ((Fintype.card A:ℝ)*t)^k/(k.factorial:ℝ) *
    countMoment site q θ k y

/-- Poissonized exponential bound for the exact predictable marked steps:
it has rate p=1-q independent of the number of active sites. -/
theorem continuousCountMoment_poisson_domination (site : A↪ℤ) [Nonempty A] {q θ t : ℝ}
    (hq : 0≤q) (hQ : q≤1) (hθ : 0≤θ) (ht : 0≤t) (y : Tracked) :
    continuousCountMoment site q θ t y ≤ Real.exp ((1-q)*t*(Real.exp θ-1)) := by
  let m := (Fintype.card A:ℝ)
  have hm : m≠0 := by
    unfold m
    have H := Fintype.card_pos (α:=A)
    exact_mod_cast H.ne'
  let c := 1+(1-q)*(Real.exp θ-1)/m
  let C := m*t*c
  let a (k : ℕ) := (m*t)^k/(k.factorial:ℝ)*countMoment site q θ k y
  let b (k : ℕ) := C^k/(k.factorial:ℝ)
  have hA (k : ℕ) : 0≤a k := by
    exact mul_nonneg (by unfold m; positivity) (countMoment_nonnegative site hq hQ k y)
  have H (k : ℕ) : a k≤b k := by
    apply (mul_le_mul_of_nonneg_left (countMoment_adapted_bound site hq hQ hθ k y)
      (show 0≤(m*t)^k/(k.factorial:ℝ) by unfold m; positivity)).trans_eq
    change (m*t)^k/(k.factorial:ℝ)*c^k = (m*t*c)^k/(k.factorial:ℝ)
    rw [mul_pow]; ring
  have hB : Summable b := by
    have H' := NormedSpace.expSeries_summable' (𝕂:=ℝ) C
    change Summable (fun k : ℕ=>(k.factorial:ℝ)⁻¹ • C^k) at H'
    simpa only [b,smul_eq_mul,inv_mul_eq_div] using H'
  have hS := Summable.tsum_le_tsum H (Summable.of_nonneg_of_le hA H hB) hB
  change Real.exp (-(m*t))*(∑' k,a k)≤_
  refine (mul_le_mul_of_nonneg_left hS (Real.exp_nonneg _)).trans_eq ?_
  change Real.exp (-(m*t))*(∑' k : ℕ,C^k/(k.factorial:ℝ))=_
  rw [← congrFun (NormedSpace.exp_eq_tsum_div (𝕂:=ℝ) (𝔸:=ℝ)) C,← Real.exp_eq_exp_ℝ,← Real.exp_add]
  congr 1
  unfold C c
  field_simp
  ring

#print axioms continuousCountMoment_poisson_domination
end FA1FLine
