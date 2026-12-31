import KlingerScalarRoot

noncomputable section
open Set Filter
namespace PushyBethe

theorem vacancy_one_mem (D : ℕ) (p : ℝ) : (1:ℝ)∈vacancyRootSet D p := by
  simp [vacancyRootSet]

theorem vacancy_least_root_actual {D : ℕ} (hD : 2≤D) {p : ℝ}
    (hp : p∈Icc 0 1) :
    IsLeast (vacancyRootSet D p) (leastVacancyRoot D p) := by
  by_cases hex : 1<(D:ℝ)*p
  · obtain ⟨u,hu,he⟩ := (vacancy_root_exists_below_one_iff hD hp).mpr hex
    have hleast : IsLeast (vacancyRootSet D p) u := by
      refine ⟨⟨⟨hu.1,hu.2.le⟩,he⟩,?_⟩
      intro v hv
      change v∈Icc 0 1 ∧ v=1-p+p*v^D at hv
      rcases lt_or_eq_of_le hv.1.2 with hv'|hv'
      · have hp' : 0<p := by
          by_contra hn
          have : p=0 := le_antisymm (le_of_not_gt hn) hp.1
          simp [this] at hex; linarith
        have hh := vacancy_root_unique_below_one hD hp' hu ⟨hv.1.1,hv'⟩ he hv.2
        exact hh.le
      · rw [hv']; exact hu.2.le
    rw [leastVacancyRoot,hleast.csInf_eq]
    exact hleast
  · have hleast : IsLeast (vacancyRootSet D p) (1:ℝ) := by
      refine ⟨vacancy_one_mem D p,?_⟩
      intro v hv
      change v∈Icc 0 1 ∧ v=1-p+p*v^D at hv
      by_contra hn
      have h := (vacancy_root_exists_below_one_iff hD hp).mp
        ⟨v,⟨hv.1.1,lt_of_not_ge hn⟩,hv.2⟩
      exact hex h
    rw [leastVacancyRoot,hleast.csInf_eq]
    exact hleast

theorem vacancy_least_root_below_one_iff {D : ℕ} (hD : 2≤D) {p : ℝ}
    (hp : p∈Icc 0 1) : leastVacancyRoot D p<1 ↔ 1<(D:ℝ)*p := by
  have h := vacancy_least_root_actual hD hp
  constructor
  · intro hu
    exact (vacancy_root_exists_below_one_iff hD hp).mp
      ⟨_,⟨h.1.1.1,hu⟩,h.1.2⟩
  · intro h'
    obtain ⟨u,hu,he⟩ := (vacancy_root_exists_below_one_iff hD hp).mpr h'
    exact lt_of_le_of_lt (h.2 ⟨⟨hu.1,hu.2.le⟩,he⟩) hu.2

def pushyEscapeMass (D C : ℕ) (p : ℝ) : ℝ :=
  1-(leastVacancyRoot D p)^C

theorem pushy_scalar_escape_positive_iff {D C : ℕ} (hD : 2≤D)
    (hC : 0<C) {p : ℝ} (hp : p∈Icc 0 1) :
    0<pushyEscapeMass D C p ↔ 1<(D:ℝ)*p := by
  rw [←vacancy_least_root_below_one_iff hD hp]
  have h := (vacancy_least_root_actual hD hp).1.1
  unfold pushyEscapeMass
  constructor
  · intro he
    by_contra hn
    have hh : leastVacancyRoot D p=1 := le_antisymm h.2 (le_of_not_gt hn)
    simp [hh] at he
  · intro he
    have := pow_lt_pow_left₀ he h.1 (Nat.ne_of_gt hC)
    simp only [one_pow] at this
    linarith

#print axioms vacancy_least_root_actual
#print axioms vacancy_least_root_below_one_iff
#print axioms pushy_scalar_escape_positive_iff
end PushyBethe
