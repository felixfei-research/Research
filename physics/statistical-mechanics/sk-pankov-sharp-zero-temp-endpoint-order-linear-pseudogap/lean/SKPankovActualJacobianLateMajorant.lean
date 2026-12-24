import SKPankovActualInverseTrajectoryLimit
import Mathlib.Analysis.Convex.Deriv

/-! The terminal inverse-flow Jacobian has an integrable late-time
majorant. Far from zero, concavity of the actual magnetization bounds
its derivative by 1/|y|. The inverse path remains away from zero by
the true continuous-driver displacement and integrable drift. -/

open Set Filter MeasureTheory
open scoped Interval Topology

namespace SKPankov
noncomputable section

theorem actual_magnetization_derivative_away_zero
    (m A : ℝ → ℝ) (h₀ : m 0=0) (hOne : ∀ y, m y≤1)
    (hEven : ∀ y, A (-y)=A y)
    (hConc : ConcaveOn ℝ (Ici 0) m) (hDeriv : ∀ y, HasDerivAt m (A y) y)
    (y : ℝ) (hy : y≠0) : A y≤1/|y| := by
  have hPos (z : ℝ) (hz : 0<z) : A z≤1/z := by
    have hSlope := hConc.le_slope_of_hasDerivAt (show (0:ℝ)∈Ici 0 from mem_Ici.mpr le_rfl)
      (show z∈Ici 0 from hz.le) hz (hDeriv z)
    simp only [slope_def_field,h₀,sub_zero] at hSlope
    exact hSlope.trans (div_le_div_of_nonneg_right (hOne z) hz.le)
  rcases lt_or_gt_of_ne hy with h|h
  · rw [← hEven y,abs_of_neg h]
    exact hPos (-y) (neg_pos.mpr h)
  · rw [abs_of_pos h]
    exact hPos y h

theorem actual_inverse_path_displacement
    (b : ℝ → ℝ → ℝ) (γ W Y : ℝ → ℝ) (r t x : ℝ) (hrt : r≤t)
    (hB : IntervalIntegrable (fun v => b v (Y v)) volume r t)
    (hγ : IntervalIntegrable γ volume r t)
    (hBound : ∀ v∈Icc r t, |b v (Y v)|≤γ v)
    (hEq : Y r=x-(W t-W r)-∫ v in r..t,b v (Y v)) :
    |Y r-x|≤|W t-W r|+∫ v in r..t,γ v := by
  have hInt : |∫ v in r..t,b v (Y v)|≤∫ v in r..t,γ v :=
    (intervalIntegral.abs_integral_le_integral_abs hrt).trans
      (intervalIntegral.integral_mono_on hrt hB.abs hγ hBound)
  have hd : Y r-x= -((W t-W r)+(∫ v in r..t,b v (Y v))) := by rw [hEq]; ring
  rw [hd,abs_neg]
  exact (abs_add_le _ _).trans (add_le_add_left hInt _)

/-- On any fixed terminal spatial set separated from zero, all actual
inverse paths are uniformly separated from zero on a sufficiently late
strip; no derivative envelope or stochastic independence is assumed. -/
theorem actual_inverse_paths_eventual_away_zero
    (b : ℝ → ℝ → ℝ) (γ W : ℝ → ℝ) (Y : ℕ → ℝ → ℝ → ℝ)
    (s a : ℝ) (hs : s<1) (ha : 0<a) (t : ℕ → ℝ)
    (ht : ∀ n, t n∈Icc s 1)
    (hγ : IntegrableOn γ (Icc s 1)) (hW : ContinuousOn W (Icc s 1))
    (hBY : ∀ n x, ContinuousOn (fun r => b r (Y n x r)) (Icc s (t n)))
    (hBound : ∀ n x r, r∈Icc s (t n) → |b r (Y n x r)|≤γ r)
    (hEq : ∀ n x r, r∈Icc s (t n) →
      Y n x r=x-(W (t n)-W r)-∫ v in r..t n,b v (Y n x v)) :
    ∃ R : ℝ, s≤R ∧ R<1 ∧
      ∀ n x r, r∈Icc R (t n) → a≤|x| → a/2≤|Y n x r| := by
  let G (v : ℝ) := ∫ z in s..v,γ z
  have hγU : IntegrableOn γ (uIcc s 1) := by simpa only [uIcc_of_le hs.le] using hγ
  have hG : ContinuousOn G (Icc s 1) := by
    simpa only [G,uIcc_of_le hs.le] using intervalIntegral.continuousOn_primitive_interval hγU
  obtain ⟨ε₁,hε₁,hWε⟩ := Metric.continuousWithinAt_iff.mp
    (hW 1 ⟨hs.le,le_rfl⟩) (a/8) (by positivity)
  obtain ⟨ε₂,hε₂,hGε⟩ := Metric.continuousWithinAt_iff.mp
    (hG 1 ⟨hs.le,le_rfl⟩) (a/8) (by positivity)
  let e := min ((1-s)/2) (min (ε₁/2) (ε₂/2))
  have he : 0<e := lt_min (by linarith only [hs]) (lt_min (by positivity) (by positivity))
  let R := 1-e
  have hsR : s≤R := by
    have h := min_le_left ((1-s)/2) (min (ε₁/2) (ε₂/2))
    dsimp only [R,e]
    linarith only [h,hs]
  have hR : R<1 := by dsimp only [R]; linarith only [he]
  have hwNear (v : ℝ) (hv : v∈Icc R 1) : |W v-W 1|<a/8 := by
    have hvs : v∈Icc s 1 := ⟨hsR.trans hv.1,hv.2⟩
    have hve : dist v 1 < ε₁ := by
      rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hv.2)]
      have he' := (min_le_right ((1-s)/2) (min (ε₁/2) (ε₂/2))).trans (min_le_left _ _)
      dsimp only [R,e] at hv
      linarith only [hv.1,he',hε₁]
    simpa only [Real.dist_eq] using hWε hvs hve
  have hgNear (v : ℝ) (hv : v∈Icc R 1) : |G v-G 1|<a/8 := by
    have hvs : v∈Icc s 1 := ⟨hsR.trans hv.1,hv.2⟩
    have hve : dist v 1 < ε₂ := by
      rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hv.2)]
      have he' := (min_le_right ((1-s)/2) (min (ε₁/2) (ε₂/2))).trans (min_le_right _ _)
      dsimp only [R,e] at hv
      linarith only [hv.1,he',hε₂]
    simpa only [Real.dist_eq] using hGε hvs hve
  refine ⟨R,hsR,hR,?_⟩
  intro n x r hr hx
  have hrS : r∈Icc s (t n) := ⟨hsR.trans hr.1,hr.2⟩
  have hr₁ : r∈Icc R 1 := ⟨hr.1,hr.2.trans (ht n).2⟩
  have ht₁ : t n∈Icc R 1 := ⟨hr.1.trans hr.2,(ht n).2⟩
  have hB : IntervalIntegrable (fun v => b v (Y n x v)) volume r (t n) :=
    ((hBY n x).mono (Icc_subset_Icc_left hrS.1)).intervalIntegrable_of_Icc hr.2
  have hGinner : IntervalIntegrable γ volume r (t n) := by
    apply IntegrableOn.intervalIntegrable
    rw [uIcc_of_le hr.2]
    exact hγ.mono_set (Icc_subset_Icc hrS.1 (ht n).2)
  have hGouter : IntervalIntegrable γ volume s r := by
    apply IntegrableOn.intervalIntegrable
    rw [uIcc_of_le hrS.1]
    exact hγ.mono_set (Icc_subset_Icc_right hr₁.2)
  have hInt : (∫ v in r..t n,γ v)=G (t n)-G r := by
    have hAdd := intervalIntegral.integral_add_adjacent_intervals hGouter hGinner
    dsimp only [G]
    linarith only [hAdd]
  have hD := actual_inverse_path_displacement b γ W (Y n x) r (t n) x hr.2 hB hGinner
    (fun v hv => hBound n x v ⟨hrS.1.trans hv.1,hv.2⟩) (hEq n x r hrS)
  rw [hInt] at hD
  have hWdiff : |W (t n)-W r|<a/4 := by
    have h := abs_sub_le (W (t n)) (W 1) (W r)
    rw [abs_sub_comm (W 1) (W r)] at h
    linarith only [h,hwNear _ ht₁,hwNear _ hr₁]
  have hGdiff : G (t n)-G r<a/4 := by
    have h := abs_sub_le (G (t n)) (G 1) (G r)
    rw [abs_sub_comm (G 1) (G r)] at h
    linarith only [h,hgNear _ ht₁,hgNear _ hr₁,le_abs_self (G (t n)-G r)]
  have hRev : |x|≤|x-Y n x r|+|Y n x r| := by
    have h := abs_add_le (x-Y n x r) (Y n x r)
    rwa [sub_add_cancel] at h
  rw [abs_sub_comm x (Y n x r)] at hRev
  linarith only [hRev,hx,hD,hWdiff,hGdiff]

/-- Away-zero paths have an integrable terminal Jacobian majorant
2γ/a. This is sufficient for the terminal density law even before the
sharper Gaussian late-tail bound used in the wedge proof. -/
theorem actual_inverse_jacobian_late_majorant
    (γ : ℝ → ℝ) (m A : ℝ → ℝ → ℝ) (Y : ℕ → ℝ → ℝ → ℝ)
    (t : ℕ → ℝ) (a R : ℝ) (ha : 0<a)
    (hγ : ∀ r, 0≤γ r) (hA : ∀ r y, 0≤A r y)
    (hm0 : ∀ r, m r 0=0) (hOne : ∀ r y, m r y≤1)
    (hEven : ∀ r y, A r (-y)=A r y)
    (hConc : ∀ r, ConcaveOn ℝ (Ici 0) (m r))
    (hDeriv : ∀ r y, HasDerivAt (m r) (A r y) y)
    (hAway : ∀ n x r, r∈Icc R (t n) → a≤|x| → a/2≤|Y n x r|) :
    ∀ n x r, r∈Icc R (t n) → a≤|x| → 0≤γ r*A r (Y n x r) ∧
      γ r*A r (Y n x r)≤(2/a)*γ r := by
  intro n x r hr hx
  have hy := hAway n x r hr hx
  have hPos : 0 < |Y n x r| := (half_pos ha).trans_le hy
  have hy₀ : Y n x r≠0 := abs_pos.mp hPos
  have hAup := actual_magnetization_derivative_away_zero (m r) (A r)
    (hm0 r) (hOne r) (hEven r) (hConc r) (hDeriv r) (Y n x r) hy₀
  have hInv : 1/|Y n x r|≤2/a := by
    have h := one_div_le_one_div_of_le (half_pos ha) hy
    calc
      _ ≤ 1/(a/2) := h
      _ = _ := by field_simp [ha.ne'] <;> ring
  exact ⟨mul_nonneg (hγ r) (hA r _),by
    calc
      _ ≤ γ r*(2/a) := mul_le_mul_of_nonneg_left (hAup.trans hInv) (hγ r)
      _ = _ := mul_comm _ _⟩

#print axioms actual_magnetization_derivative_away_zero
#print axioms actual_inverse_path_displacement
#print axioms actual_inverse_paths_eventual_away_zero
#print axioms actual_inverse_jacobian_late_majorant

end
end SKPankov
