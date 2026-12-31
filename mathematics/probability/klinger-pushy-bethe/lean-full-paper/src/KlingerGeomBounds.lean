import KlingerLeastRoot

noncomputable section
open Set
open scoped BigOperators
namespace PushyBethe

theorem vacancy_geom_nonneg (D : ℕ) {u : ℝ} (hu : 0≤u) :
    0≤vacancyGeom D u := by
  exact Finset.sum_nonneg fun j hj => pow_nonneg hu _

theorem vacancy_geom_le_card (D : ℕ) {u : ℝ} (hu : u∈Icc 0 1) :
    vacancyGeom D u≤D := by
  rw [←vacancy_geom_one D]
  exact Finset.sum_le_sum fun j hj => pow_le_pow_left₀ hu.1 hu.2 _

theorem vacancy_geom_ge_one {D : ℕ} (hD : 0<D) {u : ℝ} (hu : 0≤u) :
    1≤vacancyGeom D u := by
  calc
    1 = u^0 := by simp
    _ ≤ vacancyGeom D u :=
      Finset.single_le_sum (fun j hj => pow_nonneg hu j) (Finset.mem_range.mpr hD)

def vacancyMoment (D : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range D, vacancyGeom j u

theorem vacancy_geom_deficit (D : ℕ) (u : ℝ) :
    (D:ℝ)-vacancyGeom D u=(1-u)*vacancyMoment D u := by
  unfold vacancyMoment
  rw [Finset.mul_sum]
  simp_rw [vacancy_geom_identity]
  rw [Finset.sum_sub_distrib]
  simp [vacancyGeom]

theorem vacancy_moment_one (D : ℕ) :
    vacancyMoment D 1=(D:ℝ)*((D:ℝ)-1)/2 := by
  induction D with
  | zero => simp [vacancyMoment]
  | succ D ih =>
    rw [vacancyMoment,Finset.sum_range_succ]
    change vacancyMoment D 1+vacancyGeom D 1=((D+1:ℕ):ℝ)*(((D+1:ℕ):ℝ)-1)/2
    rw [ih,vacancy_geom_one,Nat.cast_add,Nat.cast_one]
    ring

theorem vacancy_moment_ge_one {D : ℕ} (hD : 2≤D) {u : ℝ} (hu : 0≤u) :
    1≤vacancyMoment D u := by
  calc
    1=vacancyGeom 1 u := by simp [vacancyGeom]
    _≤vacancyMoment D u := Finset.single_le_sum
      (fun j hj => vacancy_geom_nonneg j hu) (Finset.mem_range.mpr (by omega))

theorem vacancy_moment_bound (D : ℕ) {u : ℝ} (hu : u∈Icc 0 1) :
    vacancyMoment D u≤(D:ℝ)^2 := by
  unfold vacancyMoment
  calc
    _ ≤ ∑ j ∈ Finset.range D, (D:ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      exact (vacancy_geom_le_card j hu).trans (by exact_mod_cast (Finset.mem_range.mp hj).le)
    _ = _ := by simp [pow_two]

theorem vacancy_geom_deficit_bound (D : ℕ) {u : ℝ} (hu : u∈Icc 0 1) :
    0≤(D:ℝ)-vacancyGeom D u ∧
    (D:ℝ)-vacancyGeom D u≤(D:ℝ)^2*(1-u) := by
  constructor
  · linarith [vacancy_geom_le_card D hu]
  · rw [vacancy_geom_deficit,mul_comm]
    exact mul_le_mul_of_nonneg_right (vacancy_moment_bound D hu) (sub_nonneg.mpr hu.2)

theorem vacancy_moment_deficit_bound (D : ℕ) {u : ℝ} (hu : u∈Icc 0 1) :
    0≤vacancyMoment D 1-vacancyMoment D u ∧
    vacancyMoment D 1-vacancyMoment D u≤(D:ℝ)^3*(1-u) := by
  unfold vacancyMoment
  rw [←Finset.sum_sub_distrib]
  simp_rw [vacancy_geom_one]
  constructor
  · exact Finset.sum_nonneg fun j hj => (vacancy_geom_deficit_bound j hu).1
  · calc
      _ ≤ ∑ j ∈ Finset.range D, (D:ℝ)^2*(1-u) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' : (j:ℝ)≤D := by exact_mod_cast (Finset.mem_range.mp hj).le
        exact (vacancy_geom_deficit_bound j hu).2.trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg j) hj' _) (sub_nonneg.mpr hu.2))
      _ = _ := by simp [pow_succ,mul_assoc]

#print axioms vacancy_geom_deficit
#print axioms vacancy_moment_one
#print axioms vacancy_moment_bound
#print axioms vacancy_geom_deficit_bound
#print axioms vacancy_moment_deficit_bound
end PushyBethe
