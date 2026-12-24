import SKPankovActualJacobianIntegralLimit
import Mathlib.Topology.UniformSpace.HeineCantor

/-! For the actual inverse cavity paths, the integrated derivative of
the drift converges uniformly over bounded terminal spatial sets
separated from zero. The proof joins actual trajectory convergence,
compact-strip continuity of the derivative, and its integrable tail. -/

open Set Filter MeasureTheory
open scoped Interval Topology

namespace SKPankov
noncomputable section

theorem actual_inverse_jacobian_uniform_on_spatial_set
    (γ W : ℝ → ℝ) (m A : ℝ → ℝ → ℝ) (Y : ℕ → ℝ → ℝ → ℝ)
    (s a M : ℝ) (hs : s<1) (ha : 0<a) (K : Set ℝ)
    (hK : ∀ x∈K, a≤|x| ∧ |x|≤M)
    (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝 (1:ℝ)))
    (htI : ∀ n, t n∈Ico s 1)
    (hγ : IntegrableOn γ (Icc s 1)) (hW : ContinuousOn W (Icc s 1))
    (hγNN : ∀ r, 0≤γ r) (hm0 : ∀ r, m r 0=0)
    (hmBound : ∀ r y, |m r y|≤1) (hANN : ∀ r y, 0≤A r y)
    (hEven : ∀ r y, A r (-y)=A r y)
    (hConc : ∀ r, ConcaveOn ℝ (Ici 0) (m r))
    (hDeriv : ∀ r y, HasDerivAt (m r) (A r y) y)
    (hDerivCont : ∀ R, R<1 → ContinuousOn (fun q : ℝ×ℝ => γ q.1*A q.1 q.2)
      (Icc s R ×ˢ univ))
    (hY : ∀ n x, ContinuousOn (Y n x) (Icc s (t n)))
    (hBY : ∀ n x, ContinuousOn (fun r => γ r*m r (Y n x r)) (Icc s (t n)))
    (hmY : ∀ n x, Measurable (fun r => γ r*m r (Y n x r)))
    (hEq : ∀ n x r, r∈Icc s (t n) →
      Y n x r=x-(W (t n)-W r)-∫ v in r..t n,γ v*m v (Y n x v)) :
    ∃ J : ℝ → ℝ, TendstoUniformlyOn (fun n x => ∫ r in s..t n, γ r*A r (Y n x r))
      J atTop K := by
  let b (r y : ℝ) := γ r*m r y
  let D (q : ℝ×ℝ) := γ q.1*A q.1 q.2
  let F (n : ℕ) (x r : ℝ) := D (r,Y n x r)
  have htI' (n : ℕ) : t n∈Icc s 1 := ⟨(htI n).1,(htI n).2.le⟩
  have hBound (n : ℕ) (x r : ℝ) (_ : r∈Icc s (t n)) : |b r (Y n x r)|≤γ r := by
    rw [show b r (Y n x r)=γ r*m r (Y n x r) by rfl,abs_mul,abs_of_nonneg (hγNN r)]
    exact mul_le_of_le_one_right (hγNN r) (hmBound _ _)
  have hMono (r : ℝ) (_ : r∈Icc s 1) : Monotone (b r) := by
    have hmon : Monotone (m r) := monotone_of_hasDerivAt_nonneg (hDeriv r) (hANN r)
    exact fun _ _ h => mul_le_mul_of_nonneg_left (hmon h) (hγNN r)
  have hOne (r y : ℝ) : m r y≤1 := (le_abs_self _).trans (hmBound r y)
  obtain ⟨R₀,hsR₀,hR₀,hAway⟩ :=
    actual_inverse_paths_eventual_away_zero b γ W Y s a hs ha t htI' hγ hW hBY hBound hEq
  have hTail (n : ℕ) (x r : ℝ) (hx : x∈K) (hr : r∈Icc R₀ (t n)) :
      |F n x r|≤(2/a)*γ r := by
    have H := actual_inverse_jacobian_late_majorant γ m A Y t a R₀ ha hγNN hANN hm0 hOne
      hEven hConc hDeriv hAway n x r hr (hK x hx).1
    change |γ r*A r (Y n x r)|≤_
    rw [abs_of_nonneg H.1]
    exact H.2
  have hFc (n : ℕ) (x : ℝ) (_ : x∈K) : ContinuousOn (F n x) (Icc s (t n)) := by
    apply (hDerivCont (t n) (htI n).2).comp
      (continuous_id.continuousOn.prodMk (hY n x))
    intro r hr
    exact ⟨hr,mem_univ _⟩
  let G (v : ℝ) := ∫ r in s..v,γ r
  have hγU : IntegrableOn γ (uIcc s 1) := by simpa only [uIcc_of_le hs.le] using hγ
  have hG : ContinuousOn G (Icc s 1) := by
    simpa only [G,uIcc_of_le hs.le] using intervalIntegral.continuousOn_primitive_interval hγU
  obtain ⟨BW,hBW⟩ := isCompact_Icc.bddAbove_image (f:=fun u=>|W u|) hW.abs
  obtain ⟨BG,hBG⟩ := isCompact_Icc.bddAbove_image (f:=fun u=>|G u|) hG.abs
  let B := max 0 M+2*max 0 BW+2*max 0 BG
  have hB (n : ℕ) (x r : ℝ) (hx : x∈K) (hr : r∈Icc s (t n)) :
      |Y n x r|≤B := by
    have hr₁ : r∈Icc s 1 := ⟨hr.1,hr.2.trans (htI' n).2⟩
    have hintB : IntervalIntegrable (fun v => b v (Y n x v)) volume r (t n) :=
      ((hBY n x).mono (Icc_subset_Icc_left hr.1)).intervalIntegrable_of_Icc hr.2
    have hintγ : IntervalIntegrable γ volume r (t n) := by
      apply IntegrableOn.intervalIntegrable
      rw [uIcc_of_le hr.2]
      exact hγ.mono_set (Icc_subset_Icc hr.1 (htI' n).2)
    have hsr : IntervalIntegrable γ volume s r := by
      apply IntegrableOn.intervalIntegrable
      rw [uIcc_of_le hr.1]
      exact hγ.mono_set (Icc_subset_Icc_right hr₁.2)
    have hInt : (∫ v in r..t n,γ v)=G (t n)-G r := by
      have h := intervalIntegral.integral_add_adjacent_intervals hsr hintγ
      dsimp only [G]
      linarith only [h]
    have hDsp := actual_inverse_path_displacement b γ W (Y n x) r (t n) x hr.2 hintB hintγ
      (fun v hv => hBound n x v ⟨hr.1.trans hv.1,hv.2⟩) (hEq n x r hr)
    rw [hInt] at hDsp
    have hWb : |W (t n)-W r|≤2*max 0 BW := by
      have h1 := hBW ⟨t n,htI' n,rfl⟩
      have h2 := hBW ⟨r,hr₁,rfl⟩
      have h := abs_sub (W (t n)) (W r)
      linarith only [h1,h2,h,le_max_right (0:ℝ) BW]
    have hGb : G (t n)-G r≤2*max 0 BG := by
      have h1 := hBG ⟨t n,htI' n,rfl⟩
      have h2 := hBG ⟨r,hr₁,rfl⟩
      have h := abs_sub (G (t n)) (G r)
      linarith only [h1,h2,h,le_abs_self (G (t n)-G r),le_max_right (0:ℝ) BG]
    have hYb := abs_add_le (Y n x r-x) x
    rw [sub_add_cancel] at hYb
    dsimp only [B]
    linarith only [hDsp,hWb,hGb,hYb,(hK x hx).2,le_max_right (0:ℝ) M]
  have hEarly (R : ℝ) (hsR : s≤R) (hR : R<1) (ε : ℝ) (hε : 0<ε) :
      ∃ N : ℕ, ∀ n≥N, ∀ j≥N, ∀ x∈K, ∀ r∈Icc s R, |F n x r-F j x r|<ε := by
    obtain ⟨Y₁,hLim⟩ := actual_inverse_trajectory_terminal_uniform_limit b γ W Y s R hsR hR
      t ht htI' hγ hW hMono hY hBY hmY hBound hEq
    let L := Icc s R ×ˢ Icc (-B) B
    have hLC : IsCompact L := isCompact_Icc.prod isCompact_Icc
    have hUC : UniformContinuousOn D L :=
      hLC.uniformContinuousOn_of_continuous ((hDerivCont R hR).mono fun _ h => ⟨h.1,mem_univ _⟩)
    obtain ⟨δ,hδ,hDδ⟩ := Metric.uniformContinuousOn_iff.mp hUC ε hε
    obtain ⟨N₁,hN₁⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.mp hLim (δ/2) (half_pos hδ))
    obtain ⟨N₂,hN₂⟩ := eventually_atTop.1 ((ht.eventually (Ioi_mem_nhds hR)).mono fun _ h=>h.le)
    let N := max N₁ N₂
    refine ⟨N,?_⟩
    intro n hn j hj x hx r hr
    have hnR : R≤t n := hN₂ n ((le_max_right _ _).trans hn)
    have hjR : R≤t j := hN₂ j ((le_max_right _ _).trans hj)
    have hrn : r∈Icc s (t n) := ⟨hr.1,hr.2.trans hnR⟩
    have hrj : r∈Icc s (t j) := ⟨hr.1,hr.2.trans hjR⟩
    have hqn : (r,Y n x r)∈L := ⟨hr,abs_le.mp (hB n x r hx hrn)⟩
    have hqj : (r,Y j x r)∈L := ⟨hr,abs_le.mp (hB j x r hx hrj)⟩
    have h1 := hN₁ n ((le_max_left _ _).trans hn) (x,r) ⟨mem_univ _,hr⟩
    have h2 := hN₁ j ((le_max_left _ _).trans hj) (x,r) ⟨mem_univ _,hr⟩
    have hd : dist (Y n x r) (Y j x r)<δ := by
      have h := dist_triangle (Y n x r) (Y₁ x r) (Y j x r)
      change dist (Y₁ x r) (Y n x r)<δ/2 at h1
      change dist (Y₁ x r) (Y j x r)<δ/2 at h2
      rw [dist_comm (Y n x r) (Y₁ x r)] at h
      linarith only [h,h1,h2]
    have hp : dist (r,Y n x r) (r,Y j x r)<δ := by
      rw [Prod.dist_eq,dist_self]
      exact max_lt (hδ) hd
    have h := hDδ (r,Y n x r) hqn (r,Y j x r) hqj hp
    simpa only [F,Real.dist_eq] using h
  exact actual_inverse_jacobian_integrals_uniform_limit K F γ s R₀ (2/a) hsR₀ hR₀
    (by positivity) t ht htI' hγ hFc hTail hEarly

#print axioms actual_inverse_jacobian_uniform_on_spatial_set

end
end SKPankov
