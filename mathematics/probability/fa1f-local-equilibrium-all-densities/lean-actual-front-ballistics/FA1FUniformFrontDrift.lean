import FA1FFrontEmpirical
open Filter MeasureTheory
open scoped Topology
noncomputable section
namespace FA1FFront

theorem frontEmpirical_ultralimit_stationary {q : ℝ} (hq : 0≤q) (hQ : q≤1)
    (U : Ultrafilter ℕ) (T : ℕ→ℝ) (hT : ∀ n,0<T n) (HT : Tendsto T (U:Filter ℕ) atTop)
    (x : ℕ→State) (ν : Measure State)
    (H : FrontWeakLimit U (fun n=>frontEmpiricalLaw hq hQ (hT n) (x n)) ν) :
    StationaryFront q ν := by
  intro a b s hs f
  let μ n := frontEmpiricalLaw hq hQ (hT n) (x n)
  let g := actualFrontOperator a b hs f
  have Hbound : Tendsto (fun n=>(2*s*‖f‖)/T n) (U:Filter ℕ) (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero.comp HT).const_mul (2*s*‖f‖)
  have H0 : Tendsto (fun n=>(∫ y,g y ∂μ n)-(∫ y,f y ∂μ n)) (U:Filter ℕ) (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero,Real.norm_eq_abs]
    exact squeeze_zero (fun _=>abs_nonneg _) (fun n=>frontEmpirical_stationarity_error hq hQ (hT n) hs (x n) f)
      Hbound
  exact sub_eq_zero.mp (tendsto_nhds_unique ((H g).sub (H f)) H0)

theorem actual_stationary_front_nonempty {q : ℝ} (hq : 0≤q) (hQ : q≤1) :
    (FrontAdmissible (StationaryFront q)).Nonempty := by
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  let T := fun n : ℕ => (n:ℝ)+1
  have hT (n : ℕ) : 0<T n := by dsimp [T]; positivity
  have HT : Tendsto T (U:Filter ℕ) atTop :=
    (tendsto_atTop_mono (show ∀ n : ℕ, (n:ℝ)≤(n:ℝ)+1 from fun _=>le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop).mono_left (Ultrafilter.of_le _)
  let x := fun _ : ℕ => (fun _ : ℕ=>false)
  obtain ⟨ν,hν,H⟩ := actual_front_weak_ultralimit U
    (fun n=>frontEmpiricalLaw hq hQ (hT n) (x n)) (fun n=>frontEmpirical_probability hq hQ (hT n) (x n))
  exact ⟨ν,hν,frontEmpirical_ultralimit_stationary hq hQ U T hT HT x ν H⟩

theorem actual_stationary_front_uniform_positive {q : ℝ} (hq : 0<q) (hQ : q<1) :
    ∃ v : ℝ, 0<v ∧ ∀ ν∈FrontAdmissible (StationaryFront q), v ≤ invariantDrift q ν :=
  actual_all_stationary_uniform_drift_pos hq hQ (actual_stationary_front_nonempty hq.le hQ.le)

def expectedFrontAdvance {q : ℝ} (hq : 0≤q) (hQ : q≤1) (T : ℝ) (x : State) : ℝ :=
  ∫ t in 0..T,frontTimeEval hq hQ t (driftObs q) x

/-- One positive average drift bound holds uniformly for the actual semigroup
from every initial environment and all sufficiently long time blocks. -/
theorem actual_uniform_expected_front_advance {q : ℝ} (hq : 0<q) (hQ : q<1) :
    ∃ b : ℝ, 0<b ∧ ∃ T₀ : ℝ, 0<T₀ ∧ ∀ T≥T₀, ∀ x,
      b*T ≤ expectedFrontAdvance hq.le hQ.le T x := by
  obtain ⟨v,hv,HV⟩ := actual_stationary_front_uniform_positive hq hQ
  refine ⟨v/2,by positivity,?_⟩
  by_contra! H
  have Hb (n : ℕ) : ∃ T≥(n:ℝ)+1, ∃ x, expectedFrontAdvance hq.le hQ.le T x < v/2*T :=
    H _ (by positivity)
  choose T hT x hx using Hb
  have hTp (n : ℕ) : 0<T n := (by positivity : 0<(n:ℝ)+1).trans_le (hT n)
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have HT : Tendsto T (U:Filter ℕ) atTop := by
    apply Filter.Tendsto.mono_left _ (Ultrafilter.of_le _)
    exact tendsto_atTop_mono hT (tendsto_atTop_mono (show ∀ n : ℕ, (n:ℝ)≤(n:ℝ)+1 from fun _=>le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)
  let μ := fun n=>frontEmpiricalLaw hq.le hQ.le (hTp n) (x n)
  obtain ⟨ν,hν,W⟩ := actual_front_weak_ultralimit U μ
    (fun n=>frontEmpirical_probability hq.le hQ.le (hTp n) (x n))
  have hs := frontEmpirical_ultralimit_stationary hq.le hQ.le U T hTp HT x ν W
  have HV' := HV ν ⟨hν,hs⟩
  have HE (n : ℕ) : (∫ y,driftObs q y ∂μ n) ≤ v/2 := by
    rw [frontEmpirical_exact]
    change (T n)⁻¹*expectedFrontAdvance hq.le hQ.le (T n) (x n)≤v/2
    rw [mul_comm,← div_eq_mul_inv]
    exact ((div_lt_iff₀ (hTp n)).mpr (hx n)).le
  have Hν := le_of_tendsto_of_tendsto' (W (driftObs q)) tendsto_const_nhds HE
  change invariantDrift q ν≤v/2 at Hν
  linarith only [hv,HV',Hν]

#print axioms actual_uniform_expected_front_advance
end FA1FFront
