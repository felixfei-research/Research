import WaveWickPair
import WavePhysicalScale
open BCCCloud MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Interval
namespace CriticalWave

/-- Fixed-time evaluation of the original finite chaos and one white-noise
tilt; `coefficient` is contraction of the original symmetric kernels against
the tensor powers of the tilt. `kernelStep` is the ordered time integral
from the free wave kernel, prior to identifying the summation. -/
structure WickWaveInput {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (theta : ℝ) (U : ℝ→R3→ℕ→Ω→ℝ) where
  source : WaveTest→Ω→ℝ
  sourceMeas : ∀ h, Measurable (source h)
  gaussian : ∀ h, μ.map (source h)=gaussianReal 0 ((noiseEnergy h).toNNReal)
  F : ℝ→R3→ℕ→Lp ℝ 2 μ
  H : WaveTest→ℕ→Lp ℝ 2 μ
  Exp : WaveTest→Lp ℝ 2 μ
  coefficient : WaveTest→ℕ→ℝ→R3→ℝ
  input : ∀ t x N, ((∑ n ∈ Finset.range (N+1), F t x n : Lp ℝ 2 μ) : Ω→ℝ) =ᵐ[μ] U t x N
  expRep : ∀ h, (Exp h:Ω→ℝ)=ᵐ[μ] tilt (source h) ((noiseEnergy h).toNNReal)
  expSum : ∀ h, HasSum (fun n=>((n.factorial:ℝ)⁻¹) • H h n) (Exp h)
  isometry : ∀ h t x n m, inner ℝ (F t x n) (H h m)=
    if n=m then (n.factorial:ℝ)*coefficient h n t x else 0
  kernelZero : ∀ h t x,coefficient h 0 t x=1
  kernelStep : ∀ h n t x, 0≤t → coefficient h (n+1) t x=
    ∫ s in (0:ℝ)..t, (t-s)*∫ w,(Real.sqrt theta*h (jump (t-s) x w))*
      coefficient h n s (jump (t-s) x w) ∂param
  finiteMoments : ∀ t x n p, 1<p → MemLp (U t x n) (ENNReal.ofReal p) μ
  pairIntegrable : ∀ h t x n, Integrable (fun ω=>U t x n ω * tilt (source h) ((noiseEnergy h).toNNReal) ω) μ
  pairAbsIntegrable : ∀ h t x n, Integrable (fun ω=>|U t x n ω| * tilt (source h) ((noiseEnergy h).toNNReal) ω) μ

theorem actual_contracted_chaos_iterates {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {theta : ℝ} {U : ℝ→R3→ℕ→Ω→ℝ} (W : WickWaveInput μ theta U) (h : WaveTest) (n : ℕ) (t : ℝ) (x : R3) (ht : 0≤t) :
    W.coefficient h n t x=duhamelIter (fun y=>Real.sqrt theta*h y) n (t,x) := by
  induction n generalizing t x with
  | zero => exact W.kernelZero h t x
  | succ n ih =>
    rw [W.kernelStep h n t x ht, duhamelIter, duhamel]
    apply intervalIntegral.integral_congr
    intro s hs
    have hs₀ : 0≤s := by rw [uIcc_of_le ht] at hs; exact hs.1
    simp only [integrand]
    simp_rw [ih s _ hs₀]

theorem actual_tilt_time_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {theta : ℝ} {U : ℝ→R3→ℕ→Ω→ℝ} (W : WickWaveInput μ theta U)
    {h : WaveTest} {M t : ℝ} (ht : 0≤t) (x : R3)
    (hV : Continuous (fun y=>Real.sqrt theta*h y))
    (hM : 0≤M) (hB : ∀ y,0≤Real.sqrt theta*h y ∧ Real.sqrt theta*h y≤M) :
    Tendsto (fun N => ∫ ω,U t x N ω * tilt (W.source h) ((noiseEnergy h).toNNReal) ω ∂μ) atTop
      (𝓝 (displacement (fun y=>Real.sqrt theta*h y) (t,x))) := by
  have hP (N : ℕ) := actual_truncation_pairing (W.expSum h) (W.isometry h t x)
    (W.expRep h) (W.input t x) N
  simp_rw [hP,fun n=>actual_contracted_chaos_iterates W h n t x ht]
  have hs := duhamelIter_summable (fun y=>Real.sqrt theta*h y) hV M hM hB t x ht
  exact hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

theorem fixed_physical_tilt_eventual_lower {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {theta : ℝ} {U : ℝ→R3→ℕ→Ω→ℝ} (W : WickWaveInput μ theta U)
    {h : WaveTest} {M t p K : ℝ} (ht : 0≤t) (hp : 1<p) (x : R3)
    (hV : Continuous (fun y=>Real.sqrt theta*h y))
    (hM : 0≤M) (hB : ∀ y,0≤Real.sqrt theta*h y ∧ Real.sqrt theta*h y≤M)
    (hK : K<Real.exp (-((((noiseEnergy h).toNNReal:ℝ))/(2*(p-1))))*displacement (fun y=>Real.sqrt theta*h y) (t,x)) :
    ∀ᶠ N in atTop,K≤normP μ (U t x N) p := by
  have H := (actual_tilt_time_limit W ht x hV hM hB).const_mul
    (Real.exp (-((((noiseEnergy h).toNNReal:ℝ))/(2*(p-1)))))
  filter_upwards [H.eventually_const_lt hK] with N hN
  exact hN.le.trans (physical_holder_tilt_lower (W.sourceMeas h) (W.gaussian h) hp
    (W.finiteMoments t x N p hp) (W.pairIntegrable h t x N) (W.pairAbsIntegrable h t x N))

end CriticalWave
