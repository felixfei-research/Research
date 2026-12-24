import LiebActualCanonicalFillerDirichletMain
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

/-! Actual compactly-supported smoothing by normalized smooth bump convolution.
The literal physical functions and their continuous Cartesian jet fields are
convolved with one common kernel. No assumption of density of H¹₀ enters. -/
noncomputable section
open MeasureTheory Filter Set Topology Metric ContinuousLinearMap Function
open scoped ENNReal ContDiff Convolution Pointwise
namespace LiebFiniteSpinSewing
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

def actualSmoothBump (r : ℝ) (hr : 0<r) : ContDiffBump (0:E) :=
  ⟨r/2,r,half_pos hr,half_lt_self hr⟩

def actualMollify (r : ℝ) (hr : 0<r) (g : E→H) : E→H :=
  ((actualSmoothBump r hr : ContDiffBump (0:E)).normed volume ⋆[lsmul ℝ ℝ, volume] g)

theorem actual_mollify_smooth (g : E→H) (hg : Continuous g) (r : ℝ) (hr : 0<r) :
    ContDiff ℝ ∞ (actualMollify r hr g) := by
  unfold actualMollify
  exact (actualSmoothBump r hr).hasCompactSupport_normed.contDiff_convolution_left _
    (actualSmoothBump r hr).contDiff_normed hg.locallyIntegrable

theorem actual_mollify_support (g : E→H) (K : Set E) (hg : ∀ x∉K,g x=0)
    (r : ℝ) (hr : 0<r) (x : E) (hx : x∉ K+closedBall (0:E) r) :
    actualMollify r hr g x=0 := by
  by_contra hn
  have hs : x∈support (actualMollify r hr g) := hn
  have he := support_convolution_subset (f:=(actualSmoothBump r hr : ContDiffBump (0:E)).normed volume)
    (g:=g) (lsmul ℝ ℝ : ℝ→L[ℝ] H→L[ℝ] H) (μ:=(volume:Measure E)) hs
  rw [ContDiffBump.support_normed_eq] at he
  have hp : support g ⊆ K := by
    intro z hz
    by_contra h
    exact hz (hg z h)
  exact hx (by
    rw [add_comm K]
    exact add_subset_add ball_subset_closedBall hp he)

theorem actual_mollify_pointwise (g : E→H) (hg : Continuous g)
    (r : ℕ→ℝ) (hr : ∀ n,0<r n) (hT : Tendsto r atTop (𝓝 0)) (x : E) :
    Tendsto (fun n=>actualMollify (r n) (hr n) g x) atTop (𝓝 (g x)) := by
  exact ContDiffBump.convolution_tendsto_right_of_continuous
    (φ:=fun n=>actualSmoothBump (r n) (hr n)) hT hg x

theorem actual_mollify_L2 (g : E→H) (hg : Continuous g) (K : Set E)
    (hK : IsCompact K) (hs : ∀ x∉K,g x=0)
    (r : ℕ→ℝ) (hr : ∀ n,0<r n) (hT : Tendsto r atTop (𝓝 0))
    (R : ℝ) (hR : 0<R) (hB : ∀ n,r n≤R) :
    Tendsto (fun n=>∫ x,‖actualMollify (r n) (hr n) g x-g x‖^2) atTop (𝓝 0) := by
  let Q := K+closedBall (0:E) R
  have hQ : IsCompact Q := hK.add (isCompact_closedBall _ _)
  have hKQ : K⊆Q := by
    intro x hx
    exact ⟨x,hx,0,mem_closedBall_self hR.le,add_zero x⟩
  have hIQ : Integrable (Q.indicator (fun _=> (1:ℝ))) (volume : Measure E) := by
    rw [integrable_indicator_iff hQ.isClosed.measurableSet]
    exact integrableOn_const hQ.measure_lt_top.ne
  obtain ⟨C,hC⟩ := (HasCompactSupport.intro hK hs).exists_bound_of_continuous hg
  have hC0 : 0≤C := (norm_nonneg (g 0)).trans (hC 0)
  have hD (n : ℕ) (x : E) : ‖actualMollify (r n) (hr n) g x-g x‖≤2*C := by
    rw [← dist_eq_norm]
    apply ContDiffBump.dist_normed_convolution_le (φ:=actualSmoothBump (r n) (hr n)) hg.aestronglyMeasurable
    intro y _
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith only [hC x,hC y])
  have hz (n : ℕ) (x : E) (hx : x∉Q) : actualMollify (r n) (hr n) g x-g x=0 := by
    rw [hs x (fun h=>hx (hKQ h)),sub_zero]
    apply actual_mollify_support g K hs _ _
    exact fun h=>hx (add_subset_add_left (closedBall_subset_closedBall (hB n)) h)
  have hBound (n : ℕ) (x : E) : ‖‖actualMollify (r n) (hr n) g x-g x‖^2‖≤
      Q.indicator (fun _=>(2*C)^2) x := by
    by_cases hx : x∈Q
    · rw [indicator_of_mem hx,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hD n x) _
    · rw [indicator_of_notMem hx,hz n x hx]
      simp
  have hInt : Integrable (Q.indicator (fun _=>(2*C)^2)) (volume:Measure E) := by
    rw [integrable_indicator_iff hQ.isClosed.measurableSet]
    exact integrableOn_const hQ.measure_lt_top.ne
  have hConv := tendsto_integral_filter_of_dominated_convergence (μ:=(volume:Measure E))
    (l:=atTop) (F:=fun n : ℕ=>fun x=>‖actualMollify (r n) (hr n) g x-g x‖^2)
    (f:=fun _=> (0:ℝ)) (Q.indicator (fun _=>(2*C)^2))
    (Eventually.of_forall fun n=>(((((actual_mollify_smooth g hg _ _).continuous).sub hg).norm).pow 2).aestronglyMeasurable)
    (Eventually.of_forall fun n=>Eventually.of_forall fun x=>hBound n x) hInt
    (Eventually.of_forall fun x=>by
      have h := (((actual_mollify_pointwise g hg r hr hT x).sub_const (g x)).norm).pow 2
      simpa using h)
  simpa using hConv

#print axioms actual_mollify_smooth
#print axioms actual_mollify_support
#print axioms actual_mollify_pointwise
#print axioms actual_mollify_L2
end LiebFiniteSpinSewing
