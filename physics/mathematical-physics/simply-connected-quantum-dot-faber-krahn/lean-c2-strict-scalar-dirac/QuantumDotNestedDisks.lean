import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic

open MeasureTheory Metric Filter Set Topology

noncomputable section
namespace QuantumDotRigidity

abbrev Plane := ℂ

theorem centerDist_add_radius_le {a b : Plane} {r R : ℝ}
    (hr : 0<r) (hab : ball a r ⊆ ball b R) :
    dist a b + r ≤ R := by
  have hab' : closedBall a r ⊆ closedBall b R := by
    rw [← closure_ball a hr.ne']
    exact (isClosed_closedBall.closure_subset_iff).mpr (hab.trans ball_subset_closedBall)
  by_cases he : a=b
  · subst b
    let v : Plane := 1
    have hv : ‖v‖=1 := by simp [v]
    have hz : a + r • v ∈ closedBall a r := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hv,
        Real.norm_eq_abs, abs_of_pos hr, mul_one]
    have h := hab' hz
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hv,
      Real.norm_eq_abs, abs_of_pos hr, mul_one] at h
    simpa using h
  · have hd : 0<dist a b := dist_pos.mpr he
    let s := r / dist a b
    let x := a + s • (a-b)
    have hs : 0<s := div_pos hr hd
    have hx : x ∈ closedBall a r := by
      rw [mem_closedBall, dist_eq_norm]
      change ‖a+s • (a-b)-a‖ ≤ r
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs, ← dist_eq_norm, div_mul_cancel₀ _ hd.ne']
    have hx' := hab' hx
    rw [mem_closedBall, dist_eq_norm] at hx'
    have hvec : x-b=(1+s) • (a-b) := by
      unfold x
      rw [add_smul, one_smul]
      abel
    rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0<1+s),
      ← dist_eq_norm, add_mul, one_mul, div_mul_cancel₀ _ hd.ne'] at hx'
    exact hx'

theorem nested_disks_center (c : ℕ → Plane) (r : ℕ → ℝ) (R : ℝ)
    (hr : ∀ n, 0<r n) (hR : Tendsto r atTop (𝓝 R))
    (hnested : ∀ m n, m≤n → ball (c m) (r m) ⊆ ball (c n) (r n)) :
    ∃ C, Tendsto c atTop (𝓝 C) ∧ (∀ n, dist (c n) C + r n ≤ R) := by
  have hd m n (hmn : m≤n) : dist (c m) (c n)+r m ≤ r n :=
    centerDist_add_radius_le (hr _) (hnested _ _ hmn)
  have hC : CauchySeq c := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hR (ε/2) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hm' := abs_lt.mp (Real.dist_eq _ _ ▸ hN _ hm)
    have hn' := abs_lt.mp (Real.dist_eq _ _ ▸ hN _ hn)
    rcases le_total m n with h | h
    · linarith [hd m n h]
    · rw [dist_comm]
      linarith [hd n m h]
  obtain ⟨C,hC⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨C,hC,fun n => ?_⟩
  have hT : Tendsto (fun m => dist (c n) (c m) + r n) atTop
      (𝓝 (dist (c n) C+r n)) :=
    ((continuous_const.dist continuous_id).continuousAt.tendsto.comp hC).add tendsto_const_nhds
  apply le_of_tendsto_of_tendsto hT hR
  filter_upwards [eventually_ge_atTop n] with m hm
  exact hd n m hm


theorem nested_disks_exhaust (c : ℕ → Plane) (r : ℕ → ℝ) (R : ℝ)
    (hr : ∀ n, 0<r n) (hR : Tendsto r atTop (𝓝 R))
    (hnested : ∀ m n, m≤n → ball (c m) (r m) ⊆ ball (c n) (r n)) :
    ∃ C, (⋃ n, ball (c n) (r n)) = ball C R := by
  obtain ⟨C,hC,hd⟩ := nested_disks_center c r R hr hR hnested
  refine ⟨C,Subset.antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    rw [mem_ball] at hn ⊢
    linarith [hd n,dist_triangle x (c n) C]
  · intro x hx
    have hx' : dist x C<R := hx
    let ε := (R-dist x C)/3
    have hε : 0<ε := by dsimp [ε]; linarith
    obtain ⟨N₁,h₁⟩ := Metric.tendsto_atTop.mp hC ε hε
    obtain ⟨N₂,h₂⟩ := Metric.tendsto_atTop.mp hR ε hε
    let n := max N₁ N₂
    apply mem_iUnion.mpr
    refine ⟨n,?_⟩
    rw [mem_ball]
    have hc := h₁ n (le_max_left N₁ N₂)
    have hr' := abs_lt.mp (Real.dist_eq _ _ ▸ h₂ n (le_max_right N₁ N₂))
    rw [dist_comm (c n) C] at hc
    dsimp [ε] at hc hr'
    linarith [dist_triangle x C (c n)]

theorem open_eq_disk_of_inclusion_same_area (Ω : Set Plane) (hΩ : IsOpen Ω)
    (C : Plane) (R : ℝ) (hR : 0<R) (hsub : ball C R ⊆ Ω)
    (harea : volume Ω = volume (ball C R)) : Ω = ball C R := by
  have hclosed : Ω ⊆ closedBall C R := by
    intro x hx
    by_contra hh
    let E := Ω \ closedBall C R
    have ho : IsOpen E := hΩ.sdiff isClosed_closedBall
    have hm : 0 < volume E := ho.measure_pos volume ⟨x,hx,hh⟩
    have hdis : Disjoint (ball C R) E := disjoint_left.mpr (fun z hz he => he.2 (ball_subset_closedBall hz))
    have hbound := measure_mono (μ:=volume)
      (union_subset hsub (show E ⊆ Ω from diff_subset))
    rw [measure_union hdis ho.measurableSet,harea] at hbound
    have hfin : volume (ball C R) ≠ ⊤ := by
      rw [Complex.volume_ball]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top
    exact (not_lt_of_ge hbound) (ENNReal.lt_add_right hfin hm.ne')
  apply Subset.antisymm ?_ hsub
  rw [← interior_closedBall C hR.ne']
  exact interior_maximal hclosed hΩ

theorem original_planar_rigidity_of_regular_levels (Ω : Set Plane) (hΩ : IsOpen Ω)
    (c : ℕ → Plane) (r : ℕ → ℝ) (R : ℝ) (hR : 0<R)
    (hr : ∀ n, 0<r n) (hrt : Tendsto r atTop (𝓝 R))
    (hsub : ∀ n, ball (c n) (r n) ⊆ Ω)
    (hnested : ∀ m n, m≤n → ball (c m) (r m) ⊆ ball (c n) (r n))
    (harea : volume Ω = ENNReal.ofReal R ^ 2 * NNReal.pi) :
    ∃ C, Ω = ball C R := by
  obtain ⟨C,hC⟩ := nested_disks_exhaust c r R hr hrt hnested
  refine ⟨C, open_eq_disk_of_inclusion_same_area Ω hΩ C R hR ?_ ?_⟩
  · rw [← hC]
    exact iUnion_subset hsub
  · rw [Complex.volume_ball,harea]

#print axioms original_planar_rigidity_of_regular_levels

/-- What is needed from the equality case of the coarea computation:
an actual decreasing sequence of regular superlevel latitudes, disks
on those particular latitudes, and the limiting area from the same
geometric inequality. No shape of the ambient domain is supplied. -/
structure RegularDiskLevels (Ω : Set Plane) where
  sphereHeight : Plane → ℝ
  latitude : ℕ → ℝ
  latitude_antitone : Antitone latitude
  center : ℕ → Plane
  radius : ℕ → ℝ
  radius_pos : ∀ n, 0<radius n
  superlevel_disk : ∀ n, {z ∈ Ω | latitude n < sphereHeight z} = ball (center n) (radius n)
  area_limit : Tendsto (fun n => volume {z ∈ Ω | latitude n < sphereHeight z})
    atTop (𝓝 (volume Ω))

theorem disk_of_regular_latitudes {Ω : Set Plane} (hΩ : IsOpen Ω)
    (R : ℝ) (hR : 0<R)
    (harea : volume Ω = ENNReal.ofReal R ^ 2 * NNReal.pi)
    (L : RegularDiskLevels Ω) : ∃ C, Ω = ball C R := by
  have hr' : Tendsto (fun n => ENNReal.ofReal (L.radius n)^2 * NNReal.pi)
      atTop (𝓝 (ENNReal.ofReal R ^ 2 * NNReal.pi)) := by
    simpa only [L.superlevel_disk,Complex.volume_ball,harea] using L.area_limit
  have hfin : ENNReal.ofReal R ^ 2 * NNReal.pi ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top
  have hmass (x : ℝ) (hx : 0≤x) :
      ((ENNReal.ofReal x)^2 * NNReal.pi).toReal = x^2 * Real.pi := by
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hx,
      ENNReal.coe_toReal, NNReal.coe_real_pi]
  have hrr : Tendsto (fun n => (L.radius n)^2 * Real.pi) atTop
      (𝓝 (R^2*Real.pi)) := by
    have hh := (ENNReal.tendsto_toReal hfin).comp hr'
    rw [hmass R hR.le] at hh
    apply hh.congr
    intro n
    exact hmass _ (L.radius_pos n).le
  have hv := hrr.div_const Real.pi
  simp only [mul_div_cancel_right₀ _ Real.pi_ne_zero] at hv
  have hrt : Tendsto L.radius atTop (𝓝 R) := by
    have hv' := Real.continuous_sqrt.continuousAt.tendsto.comp hv
    have he : (Real.sqrt ∘ fun n => (L.radius n)^2) = L.radius :=
      funext (fun n => Real.sqrt_sq (L.radius_pos n).le)
    rwa [he, Real.sqrt_sq hR.le] at hv'
  apply original_planar_rigidity_of_regular_levels Ω hΩ L.center L.radius R hR L.radius_pos hrt
    _ _ harea
  · intro n x hx
    rw [← L.superlevel_disk n] at hx
    exact hx.1
  · intro m n h x hx
    rw [← L.superlevel_disk m] at hx
    rw [← L.superlevel_disk n]
    exact ⟨hx.1,(L.latitude_antitone h).trans_lt hx.2⟩

#print axioms disk_of_regular_latitudes
end QuantumDotRigidity
