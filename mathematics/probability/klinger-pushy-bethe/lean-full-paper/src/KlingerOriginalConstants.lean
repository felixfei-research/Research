import KlingerRouteMixture
import KlingerCriticalSlope
import KlingerDiluteRoot
import KlingerRate
noncomputable section
open Set MeasureTheory Classical Filter Asymptotics
open scoped BigOperators ENNReal NNReal Topology
namespace PushyBethe

theorem original_D_ge_two (b k : ℕ) (hb:2≤b) : 2≤b^(k+1) :=
  hb.trans (Nat.le_pow (by omega))

theorem original_C_geometric (b k : ℕ) (hb:2≤b) :
    (VacancyMachine.initialCount b k:ℝ)=(((b:ℝ)+1)*((b^(k+1):ℕ):ℝ)-((b:ℝ)+1))/((b:ℝ)-1) := by
  unfold VacancyMachine.initialCount
  push_cast
  rw [geom_sum_eq (by exact_mod_cast (show b≠1 by omega))]
  ring

theorem original_critical_slope (b k : ℕ) (hb:2≤b) :
    ∃ K : ℝ,0≤K ∧ ∀ p∈Icc (0:ℝ) 1, 1<((b^(k+1):ℕ):ℝ)*p →
      |pushyEscapeMass (b^(k+1)) (VacancyMachine.initialCount b k) p -
        2*((b:ℝ)+1)*((b^(k+1):ℕ):ℝ)/((b:ℝ)-1)*(1-1/((b^(k+1):ℕ):ℝ)-(1-p))|
        ≤K*(1-1/((b^(k+1):ℕ):ℝ)-(1-p))^2 := by
  let D:=b^(k+1)
  let C:=VacancyMachine.initialCount b k
  have hd:2≤D:=original_D_ge_two b k hb
  have hd0:0<(D:ℝ) := by exact_mod_cast (show 0<D by omega)
  have hb0:0<(b:ℝ)-1 := by
    have h:(1:ℝ)<b:=by exact_mod_cast (show 1<b by omega)
    linarith
  have hd1:(D:ℝ)-1≠0 := by
    have h:(1:ℝ)<D:=by exact_mod_cast (show 1<D by omega)
    linarith
  obtain ⟨K,hK,h⟩:=vacancy_critical_slope_bound hd C
  refine ⟨K*(D:ℝ)^2,by positivity,?_⟩
  intro p hp hs
  have hh:=h p hp hs
  have hC : (C:ℝ)=((b:ℝ)+1)*((D:ℝ)-1)/((b:ℝ)-1) := by
    have h:=original_C_geometric b k hb
    change (C:ℝ)=_ at h
    rw [h]
    ring
  have hδ : (D:ℝ)*p-1=(D:ℝ)*(1-1/(D:ℝ)-(1-p)) := by field_simp; ring
  have he : 2*(C:ℝ)/((D:ℝ)-1)*((D:ℝ)*p-1)=
      2*((b:ℝ)+1)*(D:ℝ)/((b:ℝ)-1)*(1-1/(D:ℝ)-(1-p)) := by
    rw [hC,hδ]
    field_simp [hd1,hb0.ne',hd0.ne']
  rw [he,hδ,mul_pow] at hh
  change |pushyEscapeMass D C p - _| ≤ _
  nlinarith only [hh]

theorem original_root_pos {D : ℕ} (hD:2≤D) {p : ℝ} (hp:p∈Icc 0 1) (h:p<1) :
    0<leastVacancyRoot D p := by
  have hu:=(vacancy_least_root_actual hD hp).1
  change leastVacancyRoot D p∈Icc 0 1 ∧ leastVacancyRoot D p=1-p+p*(leastVacancyRoot D p)^D at hu
  nlinarith [mul_nonneg hp.1 (pow_nonneg hu.1.1 D)]

theorem original_root_at_zero {D : ℕ} (hD:2≤D) : leastVacancyRoot D 0=1 := by
  have h:=(vacancy_least_root_actual hD (show (0:ℝ)∈Icc 0 1 by norm_num)).1.2
  simpa [vacancyRootSet] using h

theorem original_root_at_one {D : ℕ} (hD:2≤D) : leastVacancyRoot D 1=0 := by
  have h:=vacancy_least_root_actual hD (show (1:ℝ)∈Icc 0 1 by norm_num)
  exact le_antisymm (h.2 ⟨⟨le_rfl,by norm_num⟩,by simp [zero_pow (by omega : D≠0)]⟩) h.1.1.1

def vacancyAtDensity (ρ : ℝ) : ℝ≥0 := (min 1 (1-ρ)).toNNReal

theorem vacancyAtDensity_le (ρ : ℝ) : vacancyAtDensity ρ≤1 := by
  simpa [vacancyAtDensity] using Real.toNNReal_le_toNNReal (min_le_left 1 (1-ρ))

theorem vacancyAtDensity_exact {ρ : ℝ} (h:ρ∈Icc 0 1) : (vacancyAtDensity ρ:ℝ)=1-ρ := by
  unfold vacancyAtDensity
  rw [min_eq_right (by linarith [h.1]),Real.coe_toNNReal _ (by linarith [h.2])]

#print axioms original_C_geometric
#print axioms original_critical_slope
#print axioms original_root_pos
end PushyBethe
