import WavePositiveDual
import WaveActualGrowth
open BCCCloud MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace CriticalWave

theorem diverging_scaled_exponential {c t r : ℝ} (hc : 0<c) (ht : 0<t) (hr : 0<r) :
    Tendsto (fun L : ℝ => c/(L*t)*Real.exp (L*r)) atTop atTop := by
  have h0 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (r/2) (by linarith)
  have h1 : Tendsto (fun L : ℝ => L*t*Real.exp (-(r/2)*L)) atTop (𝓝 0) := by
    convert h0.mul_const t using 1
    · ext L; rw [Real.rpow_one]; ring
    · ring
  have h2 : Tendsto (fun L : ℝ => Real.exp (L*(r/2))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const (by linarith))
  refine tendsto_atTop_mono' _ ?_ h2
  filter_upwards [h1.eventually_lt_const hc,eventually_gt_atTop (0:ℝ)] with L hL hLp
  have h : (L*t)*Real.exp (L*(r/2)) ≤ c*Real.exp (L*r) := by
    have hh := mul_le_mul_of_nonneg_right hL.le (Real.exp_pos (L*r)).le
    rw [mul_assoc,← Real.exp_add,show -(r/2)*L+L*r=L*(r/2) by ring] at hh
    exact hh
  rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos hLp ht)]
  linarith only [h]

theorem actual_growing_tilt_divergence {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U : ℝ→R3→ℕ→Ω→ℝ} {theta p t lam M : ℝ}
    (W : WickWaveInput μ theta U) (h : WaveTest) (x : R3)
    (htheta : 0<theta) (hp : 1<p) (ht : 0<t) (hlam : 0<lam)
    (hV : ∀ y, Real.sqrt theta*h y≤M)
    (hRate : (noiseEnergy h)/(2*(p-1))<t*Real.sqrt lam)
    (hGrowth : ∃ c>0,∀ᶠ T : ℝ in atTop,∃ y : R3, c/T*Real.exp (T*Real.sqrt lam)≤
      displacement (fun z=>Real.sqrt theta*h z) (T,y)) :
    Tendsto (fun N => normP μ (U t x N) p) atTop atTop := by
  obtain ⟨c,hc,H⟩ := hGrowth
  let r := t*Real.sqrt lam-(noiseEnergy h)/(2*(p-1))
  have hr : 0<r := sub_pos.2 hRate
  have h0 := diverging_scaled_exponential hc ht hr
  rw [tendsto_atTop] at h0 ⊢
  intro K
  have H' := (tendsto_id.atTop_mul_const ht).eventually H
  have hm : ∀ᶠ L : ℝ in atTop, K<c/(L*t)*Real.exp (L*r) :=
    (h0 (K+1)).mono (fun _ hL => (lt_add_one K).trans_le hL)
  obtain ⟨L,hLL,hLp,hy⟩ :=
    (hm.and ((eventually_gt_atTop (0:ℝ)).and H')).exists
  obtain ⟨y,hy⟩ := hy
  let hL := waveTestScale h hLp x y
  have hθ : 0≤Real.sqrt theta := Real.sqrt_nonneg _
  have hB : ∀ z,0≤Real.sqrt theta*hL z ∧ Real.sqrt theta*hL z≤L^2*M := by
    intro z
    refine ⟨mul_nonneg hθ (hL.nonneg _),?_⟩
    change Real.sqrt theta*(L^2*h (spatialScale L x y z))≤L^2*M
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hV _) (sq_nonneg _)
  have hM : 0≤L^2*M := mul_nonneg (sq_nonneg _) ((mul_nonneg hθ (h.nonneg x)).trans (hV x))
  have he : (fun z=>Real.sqrt theta*hL z)=potentialScale (fun z=>Real.sqrt theta*h z) L x y :=
    actual_potential_commutes_with_tilt_scale theta L h x y
  have hev : (((noiseEnergy hL).toNNReal):ℝ)=L*noiseEnergy h := by
    rw [Real.coe_toNNReal _ (noiseEnergy_nonneg _),waveTestScale_energy]
  have hK : K<Real.exp (-((((noiseEnergy hL).toNNReal):ℝ)/(2*(p-1))))*
      displacement (fun z=>Real.sqrt theta*hL z) (t,x) := by
    rw [hev,he,physical_wave_displacement_scale]
    refine hLL.trans_le ?_
    calc
      _ = Real.exp (-(L*noiseEnergy h/(2*(p-1))))*(c/(L*t)*Real.exp ((L*t)*Real.sqrt lam)) := by
        rw [mul_left_comm,← Real.exp_add]
        congr 2
        unfold r
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hy (Real.exp_pos _).le
  exact fixed_physical_tilt_eventual_lower W ht.le hp x
    (continuous_const.mul hL.continuous) hM hB hK

end CriticalWave
