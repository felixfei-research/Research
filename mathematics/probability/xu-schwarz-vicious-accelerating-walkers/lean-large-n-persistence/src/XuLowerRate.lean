import XuLowerConstants
import XuUpperRate
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal BigOperators
namespace XuLargeN

theorem lower_rate_extract {n : ℕ} (hn : 4 ≤ n) {θ : ℝ} (S : ℕ → ℝ≥0∞)
    (hS : ∀ k, S k ≠ 0 ∧ S k ≠ ∞)
    (hgrid : ∀ k, S k ≤ ENNReal.ofReal (2*Real.exp (-((2*(k+1) : ℕ):ℝ)*n/768)))
    (hrate : Tendsto (fun k : ℕ => -Real.log (S k).toReal/
      (lowerGrid n*((2*(k+1):ℕ):ℝ))) atTop (𝓝 θ)) :
    (n:ℝ)*Real.sqrt n/(1536*meshConstant) ≤ θ := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hd : 0 < lowerGrid n := div_pos meshConstant_pos (Real.sqrt_pos.2 hn0)
  apply ge_of_tendsto hrate
  obtain ⟨k0,hk0⟩ := exists_nat_gt (1536*Real.log 2)
  refine eventually_atTop.mpr ⟨k0, ?_⟩
  intro k hk
  let m : ℝ := ((2*(k+1):ℕ):ℝ)
  have hm : 0 < m := by dsimp [m]; positivity
  have hk' : (k0:ℝ)≤k := by exact_mod_cast hk
  have hkm : (k:ℝ) ≤ m := by dsimp [m]; push_cast; linarith
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have habs : Real.log 2 ≤ m*n/1536 := by
    have hmn := mul_le_mul_of_nonneg_left hn1 hm.le
    nlinarith
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hgrid k)
  rw [ENNReal.toReal_ofReal (by positivity)] at hreal
  have hpos := ENNReal.toReal_pos (hS k).1 (hS k).2
  have hlog := Real.log_le_log hpos hreal
  rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _),Real.log_exp] at hlog
  change Real.log (S k).toReal ≤ Real.log 2 + (-m*n/768) at hlog
  change (n:ℝ)*Real.sqrt n/(1536*meshConstant) ≤ -Real.log (S k).toReal/(lowerGrid n*m)
  apply (le_div_iff₀ (mul_pos hd hm)).mpr
  have he : (n:ℝ)*Real.sqrt n/(1536*meshConstant)*(lowerGrid n*m) = m*n/1536 := by
    unfold lowerGrid
    field_simp [meshConstant_pos.ne', (Real.sqrt_pos.2 hn0).ne']
  rw [he]
  linarith


noncomputable def lowerStart {n : ℕ} (i : Fin n) : ℝ := (i:ℕ)/(n:ℝ)
noncomputable def lowerSample {Ω : Type*} {n : ℕ} (W : Ω → Fin n → ℝ → ℝ)
    (j : ℕ) (ω : Ω) (i : Fin n) : ℝ :=
  physicalPosition 1 (lowerStart i) 0 (W ω i) (j*lowerGrid n)

noncomputable def sampleMean {n : ℕ} (j : ℕ) (i : Fin n) : ℝ :=
  Real.exp (-(3:ℝ)/2*(j*lowerGrid n))*lowerStart i

def lowerPhysicalSurvival {Ω : Type*} {n : ℕ} (W : Ω → Fin n → ℝ → ℝ)
    (T : ℝ) (ω : Ω) : Prop :=
  ∀ t ∈ Icc (0:ℝ) T, StrictMono (fun i : Fin n => physicalPosition 1 (lowerStart i) 0 (W ω i) t)

noncomputable def innovationNN (n : ℕ) : ℝ≥0 := (innovationVariance (lowerGrid n)).toNNReal

theorem sampleMean_abs_le_one {n : ℕ} (hn : 0 < n) (j : ℕ) (i : Fin n) :
    |sampleMean j i| ≤ 1 := by
  have hh : 0 < lowerGrid n := div_pos meshConstant_pos (by positivity)
  have hd : 0 ≤ (j:ℝ)*lowerGrid n := mul_nonneg (Nat.cast_nonneg _) hh.le
  have hC : 0 ≤ lowerStart i := by unfold lowerStart; positivity
  have hC' : lowerStart i ≤ 1 := (div_le_one (by positivity)).mpr
    (by exact_mod_cast i.isLt.le)
  unfold sampleMean
  rw [abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) hC)]
  exact (mul_le_of_le_one_left hC (Real.exp_le_one_iff.mpr (by linarith))).trans hC'


noncomputable def gridTerm (k : ℕ) : ℕ := 2*(k+1)
noncomputable def gridTime (n k : ℕ) : ℝ := lowerGrid n*gridTerm k

theorem physical_theta_lower {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 4096 ≤ n) (hmesh : lowerGrid n ≤ 1)
    (W : Ω → Fin n → ℝ → ℝ)
    (hWM : ∀ i, Measurable (fun x : Ω × ℝ => W x.1 i x.2))
    (spec : (k : ℕ) → Fin n → Fin (gridTerm k) → ℝ)
    (hs : ∀ k i j, 0 ≤ spec k i j)
    (htrace : ∀ k i, ∑ j, spec k i j =
      ∑ j : Fin (gridTerm k), sampledCovariance ((j:ℕ)*lowerGrid n) (j*lowerGrid n))
    (hev : ∀ k i j, ∃ v : Fin (gridTerm k) → ℝ, (∃ t, v t ≠ 0) ∧
      ∀ t : Fin (gridTerm k), ∑ u : Fin (gridTerm k),
        sampledCovariance ((t:ℕ)*lowerGrid n) (u*lowerGrid n)*v u = spec k i j*v t)
    (hGaussian : ∀ k i,
      (∫⁻ ω, ENNReal.ofReal (Real.exp ((lowerGrid n/24)*
        ∑ j : Fin (gridTerm k), (lowerSample W j ω i-sampleMean j i)^2)) ∂μ) =
      ENNReal.ofReal (Real.exp (-(1/2:ℝ)*∑ j, Real.log (1-2*(lowerGrid n/24)*spec k i j))))
    (hIndependentMoment : ∀ k,
      (∫⁻ ω, ENNReal.ofReal (Real.exp ((lowerGrid n/24)*
        centeredSampleEnergy (fun j => lowerSample W j ω) sampleMean (gridTerm k))) ∂μ) =
      ∏ i, ∫⁻ ω, ENNReal.ofReal (Real.exp ((lowerGrid n/24)*
        ∑ j : Fin (gridTerm k), (lowerSample W j ω i-sampleMean j i)^2)) ∂μ)
    (mean : ℕ → {S : Finset (Fin n) // S.card = n/2} → Ω → Fin (n/2) → ℝ)
    (hGaussLaw : ∀ j (s : Finset ℕ), (∀ i ∈ s, i < j) → ∀ S,
      μ (occurrenceSubset (lowerSample W) (lowerBoxRadius n) j S ∩
        gridMeet (cheapOrderedSample (lowerSample W) (n/2) (lowerBoxRadius n)) s) =
      ∫⁻ ω in gridMeet (cheapOrderedSample (lowerSample W) (n/2) (lowerBoxRadius n)) s,
        (Measure.pi (fun i => gaussianReal (mean j S ω i) (innovationNN n)))
          (orderedBox (lowerBoxRadius n) (Equiv.refl (Fin (n/2)))) ∂μ)
    (hPositive : ∀ k, μ {ω | lowerPhysicalSurvival W (gridTime n k) ω} ≠ 0)
    {θ : ℝ}
    (hrate : Tendsto (fun k : ℕ =>
      -Real.log (μ {ω | lowerPhysicalSurvival W (gridTime n k) ω}).toReal/(gridTime n k)) atTop (𝓝 θ)) :
    (n:ℝ)*Real.sqrt n/(1536*meshConstant) ≤ θ := by
  have hn4 : 4 ≤ n := by omega
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hd : 0 < lowerGrid n := div_pos meshConstant_pos (Real.sqrt_pos.2 hn0)
  have hδ : lowerGrid n ∈ Ioc (0:ℝ) 1 := ⟨hd,hmesh⟩
  have hR : 64 ≤ (lowerBoxRadius n)^2 := by
    unfold lowerBoxRadius
    rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
    rw [show (64:ℝ) = Real.sqrt 4096 by
      rw [show (4096:ℝ) = 64^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 64)]]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hR0 : 0 ≤ lowerBoxRadius n := Real.sqrt_nonneg _
  have ha : ∀ j (i : Fin n), |sampleMean j i| ≤ lowerBoxRadius n / 2 := by
    intro j i
    exact (sampleMean_abs_le_one (show 0<n by omega) j i).trans (by
      nlinarith [mul_nonneg hR0 (show 0 ≤ lowerBoxRadius n by exact hR0)])
  have hi := innovationVariance_lower (show lowerGrid n ∈ Icc (0:ℝ) 1 from ⟨hd.le,hmesh⟩)
  have hi0 : 0 < innovationVariance (lowerGrid n) :=
    (show 0 < Real.exp (-3)*(lowerGrid n)^3/3 by positivity).trans_le hi
  have hv : innovationNN n ≠ 0 := by
    unfold innovationNN
    simp [Real.toNNReal_eq_zero, not_le.mpr hi0]
  have hvc : Real.exp (-3)*(lowerGrid n)^3/3 ≤ (innovationNN n:ℝ) := by
    rwa [innovationNN, Real.coe_toNNReal _ hi0.le]
  have hl' : (n:ℝ) ≤ 3*((n/2:ℕ):ℝ) := by exact_mod_cast (show n ≤ 3*(n/2) by omega)
  have hq := factorial_gaussian_rate (show 0<n by omega) (show 0<n/2 by omega) hl' hvc
  have hq1 : orderingRate n (n/2) (lowerBoxRadius n) (innovationNN n) ≤ 1 :=
    hq.trans (by simpa using ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by linarith : -(n:ℝ) ≤ 0)))
  refine lower_rate_extract hn4 (fun k => μ {ω | lowerPhysicalSurvival W (gridTime n k) ω})
    (fun k => ⟨hPositive k, ne_of_lt ((measure_mono (subset_univ _) |>.trans_eq measure_univ).trans_lt ENNReal.one_lt_top)⟩)
    (fun k => ?_) hrate
  have heach (i : Fin n) :
      (∫⁻ ω, ENNReal.ofReal (Real.exp ((lowerGrid n/24)*
        ∑ j : Fin (gridTerm k), (lowerSample W j ω i-sampleMean j i)^2)) ∂μ) ≤
      ENNReal.ofReal (Real.exp ((lowerGrid n/12)*gridTerm k)) :=
    physical_sample_mgf_bound μ _ (spec k i) hδ (hs k i) (htrace k i)
      (hev k i) (hGaussian k i)
  have hMom : (∫⁻ ω, ENNReal.ofReal (Real.exp ((lowerGrid n/24)*
        centeredSampleEnergy (fun j => lowerSample W j ω) sampleMean (gridTerm k))) ∂μ) ≤
      ENNReal.ofReal (Real.exp ((lowerGrid n/12)*gridTerm k*n)) := by
    rw [hIndependentMoment k]
    refine (Finset.prod_le_prod' (fun i _ => heach i)).trans_eq ?_
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin, ← ENNReal.ofReal_pow (Real.exp_nonneg _),
      ← Real.exp_nat_mul]
    congr 2; ring
  have hQ : Measurable (fun ω => centeredSampleEnergy (fun j => lowerSample W j ω) sampleMean (gridTerm k)) := by
    unfold centeredSampleEnergy lowerSample
    exact Finset.measurable_sum _ (fun j _ => Finset.measurable_sum _ (fun i _ =>
      ((measurable_physicalPosition 1 measurable_const measurable_const
        (T := fun _ => j*lowerGrid n) measurable_const (hWM i)).sub_const _).pow_const 2))
  have hbound := ordered_sample_probability_upper μ (lowerSample W) sampleMean hR0 hd ha
    (le_rfl : n/2 ≤ n/2) hv hq1 hQ hMom mean hGaussLaw
  have hsub : {ω | lowerPhysicalSurvival W (gridTime n k) ω} ⊆
      {ω | ∀ j ∈ Finset.range (gridTerm k), StrictMono (lowerSample W j ω)} := by
    intro ω hω j hj
    exact hω (j*lowerGrid n) ⟨by positivity, by
      have hj' : (j:ℝ) ≤ (gridTerm k:ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
      calc
        _ ≤ (gridTerm k:ℝ)*lowerGrid n := mul_le_mul_of_nonneg_right hj' hd.le
        _ = gridTime n k := by unfold gridTime; ring⟩
  exact (measure_mono hsub).trans (hbound.trans
    (paired_grid_numeric_bound hn4 ⟨k+1, by unfold gridTerm; omega⟩ hR hvc))

#print axioms physical_theta_lower
end XuLargeN
