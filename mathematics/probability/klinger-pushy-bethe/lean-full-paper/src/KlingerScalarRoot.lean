import Mathlib.Tactic
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
open Set Filter
open scoped BigOperators
namespace PushyBethe

def vacancyGeom (D : ℕ) (u : ℝ) : ℝ := ∑ j ∈ Finset.range D, u^j

theorem vacancy_geom_identity (D : ℕ) (u : ℝ) :
    (1-u) * vacancyGeom D u = 1-u^D := by
  induction D with
  | zero => simp [vacancyGeom]
  | succ D ih =>
    rw [vacancyGeom, Finset.sum_range_succ]
    change (1-u)*(vacancyGeom D u+u^D)=1-u^(D+1)
    rw [pow_succ]
    nlinarith only [ih]

theorem vacancy_geom_zero {D : ℕ} (hD : 0<D) : vacancyGeom D 0 = 1 := by
  cases D with
  | zero => omega
  | succ D =>
    induction D with
    | zero => simp [vacancyGeom]
    | succ D ih =>
      rw [vacancyGeom, Finset.sum_range_succ]
      change vacancyGeom (D+1) 0+0^(D+1)=1
      rw [ih (by omega), zero_pow (by omega : D+1≠0)]
      norm_num

theorem vacancy_geom_one (D : ℕ) : vacancyGeom D 1 = D := by
  simp [vacancyGeom]

theorem vacancy_geom_strict {D : ℕ} (hD : 2≤D) {u v : ℝ}
    (hu : 0≤u) (huv : u<v) : vacancyGeom D u < vacancyGeom D v := by
  unfold vacancyGeom
  apply Finset.sum_lt_sum
  · intro j hj
    exact pow_le_pow_left₀ hu huv.le j
  · exact ⟨1, Finset.mem_range.mpr (by omega), by simpa⟩

theorem vacancy_geom_continuous (D : ℕ) : Continuous (vacancyGeom D) := by
  unfold vacancyGeom
  fun_prop

def vacancyRootSet (D : ℕ) (p : ℝ) : Set ℝ :=
  {u | u∈Icc 0 1 ∧ u=1-p+p*u^D}

def leastVacancyRoot (D : ℕ) (p : ℝ) : ℝ := sInf (vacancyRootSet D p)

theorem vacancy_root_below_one_iff {D : ℕ} {p u : ℝ} (hu : u<1) :
    u=1-p+p*u^D ↔ p*vacancyGeom D u=1 := by
  have h := vacancy_geom_identity D u
  constructor
  · intro hu'
    have hz : (1-u)*(p*vacancyGeom D u-1)=0 := by
      calc
        (1-u)*(p*vacancyGeom D u-1) =
            p*((1-u)*vacancyGeom D u)-(1-u) := by ring
        _ = p*(1-u^D)-(1-u) := by rw [h]
        _ = 0 := by linarith
    rcases mul_eq_zero.mp hz with he|he
    · linarith
    · linarith
  · intro h'
    have : (1-u)*(p*vacancyGeom D u)=1-u := by rw [h',mul_one]
    calc
      u = 1-(1-u) := by ring
      _ = 1-(1-u)*(p*vacancyGeom D u) := by rw [this]
      _ = 1-p*((1-u)*vacancyGeom D u) := by ring
      _ = 1-p+p*u^D := by rw [h]; ring

theorem vacancy_root_unique_below_one {D : ℕ} (hD : 2≤D) {p u v : ℝ}
    (hp : 0<p) (hu : u∈Ico 0 1) (hv : v∈Ico 0 1)
    (hru : u=1-p+p*u^D) (hrv : v=1-p+p*v^D) : u=v := by
  have hu' := (vacancy_root_below_one_iff hu.2).mp hru
  have hv' := (vacancy_root_below_one_iff hv.2).mp hrv
  rcases lt_trichotomy u v with h|h|h
  · have hh := mul_lt_mul_of_pos_left (vacancy_geom_strict hD hu.1 h) hp
    linarith
  · exact h
  · have hh := mul_lt_mul_of_pos_left (vacancy_geom_strict hD hv.1 h) hp
    linarith

theorem vacancy_root_exists_below_one_iff {D : ℕ} (hD : 2≤D) {p : ℝ}
    (hp : p∈Icc 0 1) :
    (∃ u∈Ico (0:ℝ) 1, u=1-p+p*u^D) ↔ 1<(D:ℝ)*p := by
  constructor
  · rintro ⟨u,hu,he⟩
    have h := (vacancy_root_below_one_iff hu.2).mp he
    have hp' : 0<p := by by_contra hn; have : p=0 := le_antisymm (le_of_not_gt hn) hp.1; simp [this] at h
    have hh := mul_lt_mul_of_pos_left (vacancy_geom_strict hD hu.1 hu.2) hp'
    rw [vacancy_geom_one,h] at hh
    rwa [mul_comm]
  · intro h
    let f : ℝ → ℝ := fun u => p*vacancyGeom D u
    have hc : Continuous f := continuous_const.mul (vacancy_geom_continuous D)
    have h0 : f 0=p := by simp [f,vacancy_geom_zero (show 0<D by omega)]
    have h1 : f 1=p*(D:ℝ) := by simp [f,vacancy_geom_one]
    have hin : (1:ℝ)∈ Icc (f 0) (f 1) := ⟨by rw [h0]; exact hp.2, by rw [h1,mul_comm]; exact h.le⟩
    obtain ⟨u,hu,he⟩ := intermediate_value_Icc (show (0:ℝ)≤1 by norm_num) hc.continuousOn hin
    have hu' : u<1 := by
      by_contra hn
      have hEq : u=1 := le_antisymm hu.2 (le_of_not_gt hn)
      rw [hEq,h1,mul_comm] at he
      linarith
    exact ⟨u,⟨hu.1,hu'⟩,(vacancy_root_below_one_iff hu').mpr he⟩

#print axioms vacancy_geom_identity
#print axioms vacancy_geom_strict
#print axioms vacancy_root_below_one_iff
#print axioms vacancy_root_unique_below_one
#print axioms vacancy_root_exists_below_one_iff
end PushyBethe
