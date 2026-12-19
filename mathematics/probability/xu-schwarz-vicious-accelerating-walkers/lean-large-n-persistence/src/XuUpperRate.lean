import XuOrderedConfinement
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal BigOperators
namespace XuLargeN

noncomputable def stepSize (n : ℕ) : ℝ := (Real.sqrt n)⁻¹
noncomputable def spaceSize (n : ℕ) : ℝ := stepSize n * Real.sqrt (stepSize n)
noncomputable def centers (n : ℕ) (i : Fin n) : ℝ := 2*spaceSize n*i.val

theorem size_pos {n : ℕ} (hn : 0 < n) : 0 < stepSize n := by
  unfold stepSize
  positivity

theorem size_le_one {n : ℕ} (hn : 0 < n) : stepSize n ≤ 1 := by
  have hs : 1 ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ n by omega))
  unfold stepSize
  simpa using (inv_le_one_of_one_le₀ hs)

theorem center_gap {n : ℕ} (hn : 0 < n) (i j : Fin n) (hij : i < j) :
    2*spaceSize n ≤ centers n j - centers n i := by
  have hi : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val by exact hij)
  have hp := size_pos hn
  unfold centers spaceSize
  nlinarith [mul_nonneg (mul_nonneg hp.le (Real.sqrt_nonneg (stepSize n)))
    (sub_nonneg.mpr hi)]

theorem center_rate_bound {n : ℕ} (hn : 0 < n) :
    shiftCost (centerForce (centers n)) 1 ≤ (9/8:ℝ)*(n:ℝ)*Real.sqrt n := by
  have hs := Real.sqrt_pos.2 (show (0:ℝ)<n by exact_mod_cast hn)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have he : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn'.le
  have hd := size_pos hn
  have hsp : 0 ≤ spaceSize n := by unfold spaceSize; positivity
  have hpoint (i : Fin n) : centerForce (centers n) i ^ 2 ≤
      ((3/2:ℝ)*spaceSize n*n)^2 := by
    have hi : (i.val:ℝ) ≤ n := by exact_mod_cast i.isLt.le
    unfold centerForce centers
    apply pow_le_pow_left₀
    · positivity
    · nlinarith [mul_nonneg hsp (sub_nonneg.mpr hi)]
  have hsum : ∑ i, centerForce (centers n) i ^ 2 ≤ (n:ℝ)*((3/2:ℝ)*spaceSize n*n)^2 := by
    calc
      _ ≤ ∑ _i : Fin n, ((3/2:ℝ)*spaceSize n*n)^2 := Finset.sum_le_sum (fun i _ => hpoint i)
      _ = _ := by simp
  have hspace : spaceSize n^2 = (stepSize n)^3 := by
    unfold spaceSize
    rw [mul_pow, Real.sq_sqrt hd.le]
    ring
  have hpower : (n:ℝ)^3*(stepSize n)^3 = (n:ℝ)*Real.sqrt n := by
    unfold stepSize
    rw [← mul_pow]
    have hx : (n:ℝ)*(Real.sqrt n)⁻¹ = Real.sqrt n := by
      field_simp
      nlinarith [he]
    rw [hx]
    nlinarith [congrArg (fun x : ℝ => x * Real.sqrt n) he]
  unfold shiftCost
  rw [one_mul]
  have hrewrite : (n:ℝ)*((3/2:ℝ)*spaceSize n*n)^2 =
      (9/4:ℝ)*((n:ℝ)^3*(stepSize n)^3) := by
    calc
      _ = 9/4 * ((n:ℝ)^3 * spaceSize n^2) := by ring
      _ = _ := by rw [hspace]
  rw [hrewrite,hpower] at hsum
  linarith


theorem measurable_centeredConfinement {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (W : Ω → Fin n → ℝ → ℝ) (hW : ∀ ω i, Continuous (W ω i))
    (hWM : ∀ i, Measurable (fun p : Ω × ℝ => W p.1 i p.2))
    {r T : ℝ} (hr : 0 < r) (hT : 0 < T) :
    MeasurableSet {ω | CenteredConfinement (W ω) r T} := by
  have he : {ω | CenteredConfinement (W ω) r T} = ⋂ i : Fin n,
      {ω | ∀ t ∈ Icc (0:ℝ) 1, |physicalPosition 1 0 0 (W ω i) (T*t)/r| < 1} := by
    ext ω
    simp only [mem_setOf_eq, mem_iInter, CenteredConfinement]
    constructor
    · intro h i t ht
      rw [abs_div,abs_of_pos hr,div_lt_iff₀ hr,one_mul]
      exact h i _ ⟨mul_nonneg hT.le ht.1,mul_le_of_le_one_right hT.le ht.2⟩
    · intro h i t ht
      have ht' : t/T ∈ Icc (0:ℝ) 1 := ⟨div_nonneg ht.1 hT.le, (div_le_iff₀ hT).2 (by simpa using ht.2)⟩
      have hh := h i _ ht'
      rw [abs_div,abs_of_pos hr,div_lt_iff₀ hr,one_mul] at hh
      convert hh using 3
      field_simp
  rw [he]
  apply MeasurableSet.iInter
  intro i
  apply measurable_strict_path
  · intro ω
    exact ((physicalPosition_continuous 1 0 0 (hW ω i)).comp
      (continuous_const.mul continuous_id)).div_const _
  · intro t
    exact (measurable_physicalPosition 1 measurable_const measurable_const
      (T := fun _ => T*t) measurable_const (hWM i)).div_const _

theorem ordered_actual_grid_survival {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    {n : ℕ} (hn : 0 < n) (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Γ)
    (B : Ω → ℝ → ℝ) (W : Γ → Fin n → ℝ → ℝ)
    (hBc : ∀ ω, Continuous (B ω)) (hWc : ∀ ω i, Continuous (W ω i))
    (hW0 : ∀ ω i, W ω i 0 = 0)
    (hBM : Measurable (fun x : Ω × ℝ => B x.1 x.2))
    (hWM : ∀ i, Measurable (fun x : Γ × ℝ => W x.1 i x.2))
    (hCM : SymmetricBrownianShiftBound μ B) (hCMN : symmetricVectorShiftBound ν W)
    (p : ℝ≥0∞)
    (hp : p ≤ ENNReal.ofReal (Real.exp (-(25:ℝ)/2)) * μ {ω | SymmetricTube (B ω)})
    {m : ℕ} (hm : 0 < m)
    (hInd : iIndepSet (fun i => {ω | ∀ t ∈ Icc (0:ℝ) (stepSize n*m),
      |physicalPosition 1 0 0 (W ω i) t| < spaceSize n}) ν)
    (D : Fin n → Γ → FreshTape Ω (m+1)) (hD : ∀ i, Measurable (D i))
    (hcut : ∀ i ω, hasCanonicalBlocks B
      (fun s => W ω i (stepSize n*s)/Real.sqrt (stepSize n)) (m+1) 0 (D i ω))
    (hIID : ∀ i, Measure.map (D i) ν = freshTapeLaw μ (m+1)) :
    ENNReal.ofReal (Real.exp (-shiftCost (centerForce (centers n)) (stepSize n*m))) *
        (p^(m+1))^n ≤ ν {ω | OrderedSurvival (W ω) (centers n) (stepSize n*m)} := by
  have hd := size_pos hn
  have hσ := Real.sqrt_pos.2 hd
  have hT : 0 < stepSize n*m := mul_pos hd (by exact_mod_cast hm)
  refine finite_particle_ordered_survival_lower ν W hWc _ _ hT.le _ (center_gap hn)
    hCMN (centeredConfinement_locality) ?_ hInd (p^(m+1)) ?_
  · exact measurable_centeredConfinement W hWc hWM (mul_pos hd hσ) hT
  · intro i
    have hi := physical_multi_block_probability μ ν B
      (fun ω s => W ω i (stepSize n*s)/Real.sqrt (stepSize n)) (stepSize n) (0,0)
      hBc (fun ω => ((hWc ω i).comp (continuous_const.mul continuous_id)).div_const _)
      (fun ω => by simp [hW0]) hBM hCM ⟨hd.le, size_le_one hn⟩
      (by norm_num [returnBox]) p hp _ (D i) (hD i) (hcut i) (hIID i)
    refine hi.trans (measure_mono ?_)
    intro ω hω
    exact centered_blocks_imply_physical_confinement B hd hσ m (W ω i) hω


theorem exponent_upper_from_exact_grid {n : ℕ} (hn : 0<n) {p θ : ℝ}
    (hp : p ∈ Ioc (0:ℝ) 1)
    (S : ℕ → ℝ≥0∞) (hS : ∀ m, S m ≤ 1)
    (hgrid : ∀ m : ℕ,
      ENNReal.ofReal (Real.exp (-shiftCost (centerForce (centers n)) (stepSize n*(m+1)))) *
        ((ENNReal.ofReal p)^(m+2))^n ≤ S m)
    (hrate : Tendsto (fun m : ℕ => -Real.log (S m).toReal/(stepSize n*(m+1))) atTop (𝓝 θ)) :
    θ ≤ (9/8-2*Real.log p)*(n:ℝ)*Real.sqrt n := by
  have hd := size_pos hn
  apply le_of_tendsto' hrate
  intro m
  let T : ℝ := stepSize n*((m:ℝ)+1)
  have hT : 0 < T := by dsimp [T]; positivity
  have hfinite : S m ≠ ∞ := ne_of_lt ((hS m).trans_lt ENNReal.one_lt_top)
  have hreal := ENNReal.toReal_mono hfinite (hgrid m)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (Real.exp_nonneg _), ENNReal.toReal_ofReal hp.1.le] at hreal
  have hpos : 0 < Real.exp (-shiftCost (centerForce (centers n)) T)*(p^(m+2))^n  := mul_pos (Real.exp_pos _) (pow_pos (pow_pos hp.1 _) _)
  have hlog := Real.log_le_log hpos hreal
  rw [Real.log_mul (Real.exp_ne_zero _) (ne_of_gt (pow_pos (pow_pos hp.1 (m+2)) n)),
      Real.log_exp, Real.log_pow,Real.log_pow] at hlog
  push_cast at hlog
  have hnp : (0:ℝ)≤n  := by positivity
  have hlogp : Real.log p ≤ 0 := Real.log_nonpos hp.1.le hp.2
  have hs := center_rate_bound hn
  have hcost : shiftCost (centerForce (centers n)) T = T*shiftCost (centerForce (centers n)) 1 := by
    unfold shiftCost; ring
  have hs' := mul_le_mul_of_nonneg_left hs hT.le
  have hmul : (n:ℝ)*((m:ℝ)+2)*(-Real.log p) ≤ (2*(-Real.log p)*(n:ℝ)*Real.sqrt n)*T := by
    have ht : Real.sqrt n*T = (m:ℝ)+1 := by
      have hsq : Real.sqrt n ≠ 0  := by positivity
      unfold T stepSize
      field_simp
    have e : (2*(-Real.log p)*(n:ℝ)*Real.sqrt n)*T =
        2*(-Real.log p)*(n:ℝ)*((m:ℝ)+1) := by rw [← ht]; ring
    rw [e]
    nlinarith [mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ m) hnp)
      (neg_nonneg.mpr hlogp)]
  apply (div_le_iff₀ hT).mpr
  change -Real.log (S m).toReal ≤ _ * T
  change -shiftCost (centerForce (centers n)) T + (n:ℝ)*(((m:ℝ)+2)*Real.log p)
      ≤ Real.log (S m).toReal at hlog
  rw [hcost] at hlog
  linarith


/-- Upper side of the actual finite-particle Xu–Schwarz asymptotic.
The probability and exponent are tied to the same physical path.
Only generic Brownian shift/scaling/increment/independence and the
separate persistence rate identification enter as probabilistic inputs. -/
theorem physical_theta_upper {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    {n : ℕ} (hn : 0 < n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure Γ) [IsProbabilityMeasure ν]
    (B : Ω → ℝ → ℝ) (W : Γ → Fin n → ℝ → ℝ)
    (hBc : ∀ ω, Continuous (B ω)) (hWc : ∀ ω i, Continuous (W ω i))
    (hW0 : ∀ ω i, W ω i 0 = 0)
    (hBM : Measurable (fun x : Ω × ℝ => B x.1 x.2))
    (hWM : ∀ i, Measurable (fun x : Γ × ℝ => W x.1 i x.2))
    (hCM : SymmetricBrownianShiftBound μ B) (hCMN : symmetricVectorShiftBound ν W)
    {p : ℝ} (hp : p ∈ Ioc (0:ℝ) 1)
    (hpB : ENNReal.ofReal p ≤ ENNReal.ofReal (Real.exp (-(25:ℝ)/2)) *
      μ {ω | SymmetricTube (B ω)})
    (hInd : ∀ m : ℕ, iIndepSet (fun i => {ω | ∀ t ∈ Icc (0:ℝ) (stepSize n*(m+1)),
      |physicalPosition 1 0 0 (W ω i) t| < spaceSize n}) ν)
    (D : (m : ℕ) → Fin n → Γ → FreshTape Ω (m+2)) (hD : ∀ m i, Measurable (D m i))
    (hcut : ∀ m i ω, hasCanonicalBlocks B
      (fun s => W ω i (stepSize n*s)/Real.sqrt (stepSize n)) (m+2) 0 (D m i ω))
    (hIID : ∀ m i, Measure.map (D m i) ν = freshTapeLaw μ (m+2))
    {θ : ℝ}
    (hrate : Tendsto (fun m : ℕ =>
      -Real.log (ν {ω | OrderedSurvival (W ω) (centers n) (stepSize n*(m+1))}).toReal /
        (stepSize n*(m+1))) atTop (𝓝 θ)) :
    θ ≤ (9/8-2*Real.log p)*(n:ℝ)*Real.sqrt n := by
  refine exponent_upper_from_exact_grid hn hp
    (fun m => ν {ω | OrderedSurvival (W ω) (centers n) (stepSize n*(m+1))})
    (fun m => measure_mono (subset_univ _) |>.trans_eq measure_univ) (fun m => ?_) hrate
  have h := ordered_actual_grid_survival hn μ ν B W hBc hWc hW0 hBM hWM hCM hCMN
      (ENNReal.ofReal p) hpB (Nat.succ_pos m) (by simpa using hInd m) (D m) (hD m) (hcut m) (hIID m)
  simpa [Nat.cast_succ] using h

#print axioms physical_theta_upper

end XuLargeN
