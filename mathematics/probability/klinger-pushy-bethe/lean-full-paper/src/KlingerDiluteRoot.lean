import KlingerCriticalSlope

noncomputable section
open Set Filter
open scoped Topology
namespace PushyBethe

theorem vacancy_geom_ge_one_add {D : ℕ} (hD : 2≤D) {u : ℝ} (hu : 0≤u) :
    1+u≤vacancyGeom D u := by
  calc
    1+u = ∑ j ∈ Finset.range 2, u^j := by norm_num [Finset.sum_range_succ]
    _≤vacancyGeom D u := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono hD) (fun j hj hnj => pow_nonneg hu j)

theorem vacancy_dilute_ratio_bound {D : ℕ} (hD : 2≤D) {r : ℝ}
    (hr0 : 0<r) (hr1 : r<1/2) :
    |leastVacancyRoot D (1-r)/r-1|≤4*r := by
  let p : ℝ := 1-r
  let u := leastVacancyRoot D p
  have hp : p∈Icc 0 1 := ⟨by dsimp [p]; linarith,by dsimp [p]; linarith⟩
  have hDn : (2:ℝ)≤D := by exact_mod_cast hD
  have hsuper : 1<(D:ℝ)*p := by
    have := mul_le_mul_of_nonneg_right hDn hp.1
    dsimp [p] at *
    linarith
  have hu := (vacancy_least_root_actual hD hp).1.1
  have hu' := (vacancy_least_root_below_one_iff hD hp).mpr hsuper
  have hroot : u=r+p*u^D := by
    have h := (vacancy_least_root_actual hD hp).1.2
    dsimp [p] at h ⊢
    linarith
  have hgeom := (vacancy_root_below_one_iff hu').mp (vacancy_least_root_actual hD hp).1.2
  have hlow : r≤u := by nlinarith only [hroot, mul_nonneg hp.1 (pow_nonneg hu.1 D)]
  have h2r : p*vacancyGeom D (2*r)≥1 := by
    have hh := mul_le_mul_of_nonneg_left
      (vacancy_geom_ge_one_add hD (show 0≤2*r by positivity)) hp.1
    have hhk : (1-r)*(1+2*r)≥1 := by nlinarith only [mul_nonneg hr0.le (show 0≤1-2*r by linarith)]
    exact hhk.trans hh
  have hu2 : u≤2*r := by
    by_contra hn
    have hh := mul_lt_mul_of_pos_left
      (vacancy_geom_strict hD (show 0≤2*r by positivity) (lt_of_not_ge hn)) (show 0<p by dsimp [p]; linarith)
    rw [hgeom] at hh
    linarith
  change |u/r-1|≤_
  rw [abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ hr0).mpr (by simpa using hlow)))]
  apply (sub_le_iff_le_add).mpr
  apply (div_le_iff₀ hr0).mpr
  have hpow : u^D≤u^2 := pow_le_pow_of_le_one hu.1 hu.2 hD
  have hx : u^2≤(2*r)^2 := pow_le_pow_left₀ hu.1 hu2 2
  have hq : p*u^D≤u^D := by
    have := mul_le_mul_of_nonneg_right hp.2 (pow_nonneg hu.1 D)
    simpa using this
  nlinarith only [hroot,hpow,hx,hq]

theorem vacancy_dilute_ratio_tendsto {D : ℕ} (hD : 2≤D) :
    Tendsto (fun r : ℝ => leastVacancyRoot D (1-r)/r) (𝓝[>] 0) (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have h₁ : ∀ᶠ r : ℝ in 𝓝[>] 0, 0<r ∧ r<1/2 :=
    eventually_mem_nhdsWithin.mono (fun r hr => hr) |>.and
      ((eventually_lt_nhds (show (0:ℝ)<1/2 by norm_num)).filter_mono nhdsWithin_le_nhds)
  have h₂ : ∀ᶠ r : ℝ in 𝓝[>] 0, r<ε/4 :=
    (eventually_lt_nhds (show (0:ℝ)<ε/4 by positivity)).filter_mono nhdsWithin_le_nhds
  filter_upwards [h₁,h₂] with r hr hr'
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (vacancy_dilute_ratio_bound hD hr.1 hr.2) (by linarith)

theorem vacancy_dilute_trapping_tendsto {D : ℕ} (hD : 2≤D) (C : ℕ) :
    Tendsto (fun r : ℝ => (leastVacancyRoot D (1-r))^C/r^C) (𝓝[>] 0) (𝓝 1) := by
  have h := (vacancy_dilute_ratio_tendsto hD).pow C
  simpa only [div_pow,one_pow] using h

#print axioms vacancy_dilute_ratio_bound
#print axioms vacancy_dilute_ratio_tendsto
#print axioms vacancy_dilute_trapping_tendsto
end PushyBethe
