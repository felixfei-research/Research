import SKPankovActualJacobianLateMajorant

/-! Uniform convergence of the true Jacobian integrals: a uniformly
Cauchy integrand on each earlier strip plus one integrable terminal
majorant is sufficient, even though the endpoint derivative may diverge. -/

open Set Filter MeasureTheory
open scoped Interval Topology

namespace SKPankov
noncomputable section

theorem actual_inverse_jacobian_integrals_uniform_limit
    {α : Type*} (K : Set α) (F : ℕ → α → ℝ → ℝ)
    (γ : ℝ → ℝ) (s R₀ C : ℝ) (hsR₀ : s≤R₀) (hR₀ : R₀<1) (hC : 0≤C)
    (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝 (1:ℝ))) (htI : ∀ n, t n∈Icc s 1)
    (hγ : IntegrableOn γ (Icc s 1))
    (hFc : ∀ n x, x∈K → ContinuousOn (F n x) (Icc s (t n)))
    (hLate : ∀ n x r, x∈K → r∈Icc R₀ (t n) → |F n x r|≤C*γ r)
    (hEarly : ∀ R : ℝ, s≤R → R<1 → ∀ ε>0, ∃ N : ℕ,
      ∀ n≥N, ∀ m≥N, ∀ x∈K, ∀ r∈Icc s R, |F n x r-F m x r|<ε) :
    ∃ J : α → ℝ, TendstoUniformlyOn (fun n x => ∫ r in s..t n,F n x r) J atTop K := by
  have hs1 : s≤1 := hsR₀.trans hR₀.le
  let G (v : ℝ) := ∫ r in s..v,γ r
  let I (n : ℕ) (x : α) := ∫ r in s..t n,F n x r
  have hγU : IntegrableOn γ (uIcc s 1) := by
    simpa only [uIcc_of_le hs1] using hγ
  have hG : ContinuousOn G (Icc s 1) := by
    simpa only [G,uIcc_of_le hs1] using intervalIntegral.continuousOn_primitive_interval hγU
  have hInt (f : ℝ → ℝ) (hf : ContinuousOn f (Icc s 1)) {u v : ℝ}
      (hu : s≤u) (hv : v≤1) (h : u≤v) : IntervalIntegrable f volume u v :=
    (hf.mono (Icc_subset_Icc hu hv)).intervalIntegrable_of_Icc h
  have hγInt {u v : ℝ} (hu : s≤u) (hv : v≤1) (h : u≤v) : IntervalIntegrable γ volume u v := by
    apply IntegrableOn.intervalIntegrable
    rw [uIcc_of_le h]
    exact hγ.mono_set (Icc_subset_Icc hu hv)
  have hγDiff (u v : ℝ) (hu : s≤u) (hv : v≤1) (h : u≤v) :
      (∫ r in u..v,γ r) = G v-G u := by
    have hAdd := intervalIntegral.integral_add_adjacent_intervals
      (hγInt le_rfl (h.trans hv) hu) (hγInt hu hv h)
    dsimp only [G]
    linarith only [hAdd]
  have hCauchy (ε : ℝ) (hε : 0<ε) :
      ∃ N : ℕ, ∀ n≥N, ∀ m≥N, ∀ x∈K, |I n x-I m x|<ε := by
    let η := ε/(12*(C+1))
    have hη : 0<η := div_pos hε (by positivity)
    obtain ⟨d,hd,hGnear⟩ := Metric.continuousWithinAt_iff.mp
      (hG 1 ⟨hs1,le_rfl⟩) η hη
    let R := 1-min ((1-R₀)/2) (d/2)
    have hR₀R : R₀≤R := by
      have h := min_le_left ((1-R₀)/2) (d/2)
      dsimp only [R]
      linarith only [h,hR₀]
    have hR : R<1 := by
      have h := lt_min (show 0<(1-R₀)/2 by linarith only [hR₀]) (half_pos hd)
      dsimp only [R]
      linarith only [h]
    have hSR : s≤R := hsR₀.trans hR₀R
    have hGclose (v : ℝ) (hv : v∈Icc R 1) : |G v-G 1|<η := by
      have hvs : v∈Icc s 1 := ⟨hSR.trans hv.1,hv.2⟩
      have hdist : dist v 1<d := by
        rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hv.2)]
        have he := min_le_right ((1-R₀)/2) (d/2)
        dsimp only [R] at hv
        linarith only [hv.1,he,hd]
      simpa only [Real.dist_eq] using hGnear hvs hdist
    obtain ⟨N₁,hN₁⟩ := eventually_atTop.1
      ((ht.eventually (Ioi_mem_nhds hR)).mono fun n h => h.le)
    let e := ε/(3*(1+(R-s)))
    have he : 0<e := div_pos hε (by have h : 0≤R-s := sub_nonneg.mpr hSR; positivity)
    obtain ⟨N₂,hN₂⟩ := hEarly R hSR hR e he
    let N := max N₁ N₂
    refine ⟨N,?_⟩
    intro n hn m hm x hx
    have hnR : R≤t n := hN₁ n ((le_max_left _ _).trans hn)
    have hmR : R≤t m := hN₁ m ((le_max_left _ _).trans hm)
    have hsplit (k : ℕ) (hk : R≤t k) : I k x =
        (∫ r in s..R,F k x r)+(∫ r in R..t k,F k x r) := by
      have h1 : IntervalIntegrable (F k x) volume s R := ((hFc k x hx).mono (Icc_subset_Icc_right hk)).intervalIntegrable_of_Icc hSR
      have h2 : IntervalIntegrable (F k x) volume R (t k) := ((hFc k x hx).mono (Icc_subset_Icc_left hSR)).intervalIntegrable_of_Icc hk
      exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
    have hTail (k : ℕ) (hk : R≤t k) : |∫ r in R..t k,F k x r|≤ε/6 := by
      have hF : IntervalIntegrable (F k x) volume R (t k) := ((hFc k x hx).mono (Icc_subset_Icc_left hSR)).intervalIntegrable_of_Icc hk
      have hγk := hγInt hSR (htI k).2 hk
      have hB : |∫ r in R..t k,F k x r|≤C*(G (t k)-G R) := by
        calc
          _ ≤ ∫ r in R..t k,|F k x r| := intervalIntegral.abs_integral_le_integral_abs hk
          _ ≤ ∫ r in R..t k,C*γ r := intervalIntegral.integral_mono_on hk hF.abs
            (hγk.const_mul C) (fun r hr => hLate k x r hx ⟨hR₀R.trans hr.1,hr.2⟩)
          _ = _ := by rw [intervalIntegral.integral_const_mul,hγDiff R (t k) hSR (htI k).2 hk]
      have hGdiff : G (t k)-G R≤2*η := by
        have h1 := hGclose (t k) ⟨hk,(htI k).2⟩
        have h2 := hGclose R ⟨le_rfl,hR.le⟩
        linarith only [(abs_lt.mp h1).2,(abs_lt.mp h2).1]
      have hηC : C*(2*η)≤ε/6 := by
        have hηeq : η*(12*(C+1))=ε := by dsimp only [η]; field_simp [show C+1≠0 by positivity]
        nlinarith only [hηeq,hη.le]
      exact hB.trans ((mul_le_mul_of_nonneg_left hGdiff hC).trans hηC)
    have hFn : IntervalIntegrable (F n x) volume s R := ((hFc n x hx).mono (Icc_subset_Icc_right hnR)).intervalIntegrable_of_Icc hSR
    have hFm : IntervalIntegrable (F m x) volume s R := ((hFc m x hx).mono (Icc_subset_Icc_right hmR)).intervalIntegrable_of_Icc hSR
    have hDiff : |(∫ r in s..R,F n x r)-(∫ r in s..R,F m x r)|≤ε/3 := by
      rw [← intervalIntegral.integral_sub hFn hFm]
      calc
        _ ≤ ∫ r in s..R,|F n x r-F m x r| := intervalIntegral.abs_integral_le_integral_abs hSR
        _ ≤ ∫ _ in s..R,e := intervalIntegral.integral_mono_on hSR (hFn.sub hFm).abs
          intervalIntegrable_const (fun r hr => (hN₂ n ((le_max_right _ _).trans hn)
            m ((le_max_right _ _).trans hm) x hx r hr).le)
        _ ≤ ε/3 := by
          rw [intervalIntegral.integral_const,smul_eq_mul]
          have heq : e*(3*(1+(R-s)))=ε := by dsimp only [e]; field_simp [show 1+(R-s)≠0 by have h : 0≤R-s := sub_nonneg.mpr hSR; positivity]
          nlinarith only [heq,he.le]
    rw [hsplit n hnR,hsplit m hmR]
    have heq : ((∫ r in s..R,F n x r)+(∫ r in R..t n,F n x r)) -
        ((∫ r in s..R,F m x r)+(∫ r in R..t m,F m x r)) =
        ((∫ r in s..R,F n x r)-(∫ r in s..R,F m x r)) +
        ((∫ r in R..t n,F n x r)-(∫ r in R..t m,F m x r)) := by ring
    rw [heq]
    have hAbs := abs_add_le ((∫ r in s..R,F n x r)-(∫ r in s..R,F m x r))
      ((∫ r in R..t n,F n x r)-(∫ r in R..t m,F m x r))
    have hAbs2 := abs_sub (∫ r in R..t n,F n x r) (∫ r in R..t m,F m x r)
    linarith only [hAbs,hAbs2,hDiff,hTail n hnR,hTail m hmR,hε]
  have hExist (x : α) (hx : x∈K) : ∃ j, Tendsto (fun n => I n x) atTop (𝓝 j) := by
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff.2
    intro ε hε
    obtain ⟨N,hN⟩ := hCauchy ε hε
    exact ⟨N,fun n hn m hm => by simpa only [Real.dist_eq] using hN n hn m hm x hx⟩
  classical
  let J (x : α) := if hx : x∈K then Classical.choose (hExist x hx) else 0
  have hLim (x : α) (hx : x∈K) : Tendsto (fun n=>I n x) atTop (𝓝 (J x)) := by
    simp only [J,dif_pos hx]
    exact Classical.choose_spec (hExist x hx)
  refine ⟨J,?_⟩
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := hCauchy (ε/2) (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with n hn
  intro x hx
  have htDiff : Tendsto (fun m => |I m x-I n x|) atTop (𝓝 |J x-I n x|) :=
    (continuous_abs.tendsto _).comp ((hLim x hx).sub tendsto_const_nhds)
  have hb : |J x-I n x|≤ε/2 := le_of_tendsto htDiff
    ((eventually_ge_atTop N).mono fun m hm => (hN m hm n hn x hx).le)
  rw [Real.dist_eq]
  exact hb.trans_lt (by linarith only [hε])

#print axioms actual_inverse_jacobian_integrals_uniform_limit

end
end SKPankov
