import SemidiskGreenApproxDensity
import SemidiskSmoothTestApprox
noncomputable section
open Set Filter MeasureTheory Metric EndoJordan EndoConnected
open scoped Topology InnerProductSpace ContDiff
namespace SemidiskPhysical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

def sourcePair {Ω:Set Point} (u:H10 Ω) (φ:Point→ℝ) (n:ℕ):ℝ:=∫ z,φ z*sourceDensity u n z
def sourceMass {Ω:Set Point} (u:H10 Ω):ℝ:=firstLambda Ω*∫ z,mass Ω u z

theorem sourceMass_nonneg {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u) : 0≤sourceMass u := by
  rw [sourceMass,←sourceDensity_mass ho hb hn hconv u hu 0]
  exact integral_nonneg (sourceDensity_nonneg u hu 0)

theorem sourcePair_diff_bound {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u) (φ ψ:Point→ℝ)
    (hφ:Continuous φ) (hψ:Continuous ψ) (η:ℝ) (hη:0≤η) (h:∀ z,|φ z-ψ z|≤η) (n:ℕ):
    |sourcePair u φ n-sourcePair u ψ n|≤η*sourceMass u := by
  have hS:Continuous (sourceDensity u n):=sourceDensity_continuous u n
  have hSc:HasCompactSupport (sourceDensity u n):=sourceDensity_compact ho hb u n
  have h1:Integrable (fun z=>φ z*sourceDensity u n z):=(hφ.mul hS).integrable_of_hasCompactSupport hSc.mul_left
  have h2:Integrable (fun z=>ψ z*sourceDensity u n z):=(hψ.mul hS).integrable_of_hasCompactSupport hSc.mul_left
  have h3:Integrable (fun z=>(φ z-ψ z)*sourceDensity u n z):=((hφ.sub hψ).mul hS).integrable_of_hasCompactSupport hSc.mul_left
  have hI:Integrable (sourceDensity u n):=hS.integrable_of_hasCompactSupport hSc
  unfold sourcePair
  rw [←integral_sub h1 h2]
  simp_rw [←sub_mul]
  have hN:|∫ z,(φ z-ψ z)*sourceDensity u n z|≤∫ z,|(φ z-ψ z)*sourceDensity u n z|:=by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun z:Point=>(φ z-ψ z)*sourceDensity u n z)
  refine hN.trans ?_
  have H: (∫ z,|(φ z-ψ z)*sourceDensity u n z|)≤∫ z,η*sourceDensity u n z := by
    apply integral_mono h3.abs (hI.const_mul η)
    intro z
    change |(φ z-ψ z)*sourceDensity u n z|≤η*sourceDensity u n z
    rw [abs_mul,abs_of_nonneg (sourceDensity_nonneg u hu n z)]
    exact mul_le_mul_of_nonneg_right (h z) (sourceDensity_nonneg u hu n z)
  rw [integral_const_mul,sourceDensity_mass ho hb hn hconv u hu] at H
  exact H

theorem sourcePair_cauchy {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u)
    (φ:CompactlySupportedContinuousMap Point ℝ) : CauchySeq (sourcePair u φ) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have hM:0≤sourceMass u:=sourceMass_nonneg ho hb hn hconv u hu
  let η:=ε/(4*(sourceMass u+1))
  have hη:0<η:=by dsimp [η];positivity
  obtain ⟨ψ,hψ,hpc,hA⟩:=smooth_test_approx φ hη
  have hB(z:Point):|φ z-ψ z|≤η := by rw [abs_sub_comm];exact hA z
  have hPair(n:ℕ):|sourcePair u φ n-sourcePair u ψ n|≤η*sourceMass u :=
    sourcePair_diff_bound ho hb hn hconv u hu φ ψ φ.continuous hψ.continuous η hη.le hB n
  have hC:CauchySeq (sourcePair u ψ):=(sourceDensity_test_limit ho hb u ψ hψ hpc).cauchySeq
  obtain ⟨N,hN⟩:=Metric.cauchySeq_iff.mp hC (ε/2) (by positivity)
  refine ⟨N,fun n hn' m hm=>?_⟩
  have hd:=hN n hn' m hm
  have hEta:η*sourceMass u<ε/4 := by
    dsimp [η]
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by positivity : 0<4*(sourceMass u+1))).mpr
    nlinarith
  rw [Real.dist_eq] at hd ⊢
  have H:=norm_sub_le_norm_sub_add_norm_sub (sourcePair u φ n) (sourcePair u ψ n) (sourcePair u φ m)
  have H2:=norm_sub_le_norm_sub_add_norm_sub (sourcePair u ψ n) (sourcePair u ψ m) (sourcePair u φ m)
  simp only [Real.norm_eq_abs] at H H2
  have H3:=hPair m
  rw [abs_sub_comm] at H3
  linarith only [H,H2,H3,hPair n,hd,hEta]

noncomputable def sourceLimit {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u)
    (φ:CompactlySupportedContinuousMap Point ℝ):ℝ :=
  Classical.choose (cauchySeq_tendsto_of_complete (sourcePair_cauchy ho hb hn hconv u hu φ))

theorem sourceLimit_tendsto {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u)
    (φ:CompactlySupportedContinuousMap Point ℝ):
    Tendsto (sourcePair u φ) atTop (𝓝 (sourceLimit ho hb hn hconv u hu φ)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete (sourcePair_cauchy ho hb hn hconv u hu φ))

#print axioms sourcePair_diff_bound
#print axioms sourcePair_cauchy
#print axioms sourceLimit_tendsto
end SemidiskPhysical
