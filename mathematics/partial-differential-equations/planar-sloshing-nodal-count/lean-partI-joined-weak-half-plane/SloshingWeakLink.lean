import SloshingMeanValue
import SloshingSpectralEnergy
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter
open scoped Topology
namespace SloshingNeumann

noncomputable def point (x y : ℝ) : Plane := !₂[x,y]

noncomputable def logPotential (g : ℝ → ℝ) (z : Plane) : ℝ :=
  -(Real.pi)⁻¹ * ∫ t, g t * Real.log ‖z - point t 0‖

noncomputable def poissonKernel (y x : ℝ) : ℝ := y / (Real.pi * (x^2+y^2))

noncomputable def poissonTrace (g : ℝ → ℝ) (y x : ℝ) : ℝ :=
  ∫ t, poissonKernel y (x-t) * g t

noncomputable def pair (g φ : ℝ → ℝ) : ℝ := ∫ x, g x * φ x

def TangentialInDistributions (a h : ℝ → ℝ) (Test : Type*)
    (test testDeriv : Test → ℝ → ℝ) : Prop :=
  ∀ ψ, pair a (testDeriv ψ) = -pair h (test ψ)

def HalfPlaneTest (x : Plane) : Prop := 0 < x 1

noncomputable def dirichletEnergy (U : Plane → ℝ) : ℝ :=
  ∫ z in {x | HalfPlaneTest x}, ‖fderiv ℝ U z‖ ^ 2

def FiniteDirichlet (U : Plane → ℝ) : Prop :=
  IntegrableOn (fun z => ‖fderiv ℝ U z‖ ^ 2) {x | HalfPlaneTest x}

noncomputable def dirichletPair (U ψ : Plane → ℝ) (z : Plane) : ℝ :=
  ∑ i : Fin 2, fderiv ℝ U z (EuclideanSpace.single i 1) *
    fderiv ℝ ψ z (EuclideanSpace.single i 1)

noncomputable def weakDirichlet (U ψ : Plane → ℝ) : ℝ :=
  ∫ z in {x | HalfPlaneTest x}, dirichletPair U ψ z

theorem slab_dirichlet_limit (U ψ : Plane → ℝ)
    (h : IntegrableOn (dirichletPair U ψ) {x | HalfPlaneTest x}) :
    Tendsto (fun y : ℝ => ∫ z in {x : Plane | y < x 1}, dirichletPair U ψ z)
      (𝓝[>] (0:ℝ)) (𝓝 (weakDirichlet U ψ)) := by
  let A : Set Plane := {x | HalfPlaneTest x}
  let f := A.indicator (dirichletPair U ψ)
  have hA : MeasurableSet A := by
    exact measurableSet_lt measurable_const (continuous_apply 1).measurable
  have hf : Integrable f := h.integrable_indicator hA
  have hS (y : ℝ) : MeasurableSet {x : Plane | y < x 1} :=
    measurableSet_lt measurable_const (continuous_apply 1).measurable
  have hD : Tendsto (fun y : ℝ => ∫ z, ({x : Plane | y < x 1} : Set Plane).indicator f z)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ z, f z)) := by
    apply tendsto_integral_filter_of_dominated_convergence (bound := fun x => ‖f x‖)
    · exact Eventually.of_forall fun y => hf.aestronglyMeasurable.indicator (hS y)
    · exact Eventually.of_forall fun y => Eventually.of_forall fun x => by
        by_cases hx : y < x 1 <;> simp [hx]
    · exact hf.norm
    · apply Eventually.of_forall
      intro x
      by_cases hx : 0 < x 1
      · apply tendsto_const_nhds.congr'
        filter_upwards [(Iio_mem_nhds hx : Iio (x 1) ∈ 𝓝 (0:ℝ)) |> mem_nhdsWithin_of_mem_nhds] with y hy
        simp [show y < x 1 from hy]
      · apply tendsto_const_nhds.congr
        intro y
        have hxA : x ∉ A := hx
        by_cases hy : y < x 1 <;> simp [f, indicator_of_notMem hxA,hy]

  have hLim : (∫ z, f z) = weakDirichlet U ψ := by rw [show f = A.indicator _ from rfl, integral_indicator hA]; rfl
  rw [hLim] at hD
  apply hD.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [integral_indicator (hS y)]
  apply setIntegral_congr_fun (hS y)
  intro z hz
  have hy0 : 0 < y := hy
  exact indicator_of_mem (show z ∈ A from hy0.trans hz) _

/-- Classical machinery here is restricted to the explicit log and Poisson
kernels, distributional Green formula, and homogeneous reflection. In
particular no supplied theorem concludes constancy or the final trace linkage. -/
structure WeakNeumannInput (g : ℝ → ℝ) (U : Plane → ℝ) (a : ℝ → ℝ)
    (boundaryTest volumeTest : Type*)
    (test testDeriv : boundaryTest → ℝ → ℝ)
    (volumeTestFn : volumeTest → Plane → ℝ)
    (hilbert : (ℝ → ℝ) → ℝ → ℝ) : Prop where
  finiteU : FiniteDirichlet U
  weakU : ∀ ψ, weakDirichlet U (volumeTestFn ψ) = pair g (fun x => volumeTestFn ψ (point x 0))
  wallPoissonLimit : ∀ ψ,
    Tendsto (fun y => pair (poissonTrace g y) (fun x => volumeTestFn ψ (point x y))) (𝓝[>] (0:ℝ))
      (𝓝 (pair g (fun x => volumeTestFn ψ (point x 0))))
  -- Classical smooth Green formula only on the separated slabs, not on the singular wall.
  logSlabGreen : ∀ y > 0, ∀ ψ,
    (∫ z in {x : Plane | y < x 1}, dirichletPair (logPotential g) (volumeTestFn ψ) z) =
      pair (poissonTrace g y) (fun x => volumeTestFn ψ (point x y))
  logTestEnergyProduct : FiniteDirichlet (logPotential g) → ∀ ψ,
    IntegrableOn (dirichletPair (logPotential g) (volumeTestFn ψ)) {x | HalfPlaneTest x}
  -- The generic Fourier/Poisson Plancherel formula, used only after finiteness
  -- of the independently derived logarithmic spectral integral.
  poissonPlancherel : Integrable (spectralWeight (fun t => (g t : ℂ))) →
    FiniteDirichlet (logPotential g) ∧
      dirichletEnergy (logPotential g) =
        (2*Real.pi)⁻¹ * ∫ t, spectralWeight (fun s => (g s : ℂ)) t
  -- An independent weak-even reflection plus Weyl regularity. The reflected
  -- representative has the ball mean-value identities for its directional derivatives.
  homogeneousReflection :
    FiniteDirichlet (logPotential g) →
    (∀ ψ, weakDirichlet U (volumeTestFn ψ) = weakDirichlet (logPotential g) (volumeTestFn ψ)) →
    ∃ (R : Plane → ℝ) (D : Plane → Plane →L[ℝ] ℝ),
      (∀ z, HalfPlaneTest z → R z = U z - logPotential g z) ∧
      (∀ z, HasFDerivAt R (D z) z) ∧
      (∀ v : Plane, Integrable (fun z => (D z v)^2)) ∧
      (∀ v x : Plane, ∀ r > 0, IntegrableOn (fun z => D z v) (Metric.ball x r)) ∧
      (∀ v x : Plane, ∀ r > 0,
        (∫ z in Metric.ball x r, D z v) = (Real.pi * r^2) * D x v)
  -- The interior horizontal derivative of the log kernel is -P_y*(Hg);
  -- this is only one-dimensional compact-test integration by parts at y>0.
  logHorizontalIBP : ∀ y > 0, ∀ ψ,
    pair (fun x => logPotential g (point x y)) (testDeriv ψ) =
      pair (poissonTrace (hilbert g) y) (test ψ)
  hilbertPoissonLimit : ∀ ψ,
    Tendsto (fun y => pair (poissonTrace (hilbert g) y) (test ψ)) (𝓝[>] (0:ℝ))
      (𝓝 (pair (hilbert g) (test ψ)))
  physicalTraceLimit : ∀ ψ,
    Tendsto (fun y => pair (fun x => U (point x y)) (testDeriv ψ)) (𝓝[>] (0:ℝ))
      (𝓝 (pair a (testDeriv ψ)))
  derivativeTestIntegrable : ∀ ψ, Integrable (testDeriv ψ)
  derivativeTestMeanZero : ∀ ψ, (∫ t, testDeriv ψ t) = 0
  logSliceTestIntegrable : ∀ y > 0, ∀ ψ,
    Integrable (fun x => logPotential g (point x y) * testDeriv ψ x)

theorem log_potential_actual_weak_normal_and_no_affine
    (g : ℝ → ℝ) (U : Plane → ℝ) (a : ℝ → ℝ) {T V : Type*}
    (test testDeriv : T → ℝ → ℝ) (volumeTestFn : V → Plane → ℝ)
    (hilbert : (ℝ → ℝ) → ℝ → ℝ)
    (H : WeakNeumannInput g U a T V test testDeriv volumeTestFn hilbert)
    (hg : Measurable g)
    (hL1 : Integrable fun t => (g t : ℂ)) (h0 : (∫ t, (g t : ℂ)) = 0)
    {δ p : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hMoment : Integrable fun t => |t|^δ * ‖(g t : ℂ)‖)
    (hp : 2 < p) (hLp : Integrable fun t => ‖transform (fun t => (g t : ℂ)) t‖^p) :
    FiniteDirichlet (logPotential g) ∧
    dirichletEnergy (logPotential g) = (2*Real.pi)⁻¹ * ∫ t, spectralWeight (fun s => (g s : ℂ)) t ∧
    (∀ ψ, weakDirichlet (logPotential g) (volumeTestFn ψ) = pair g (fun x => volumeTestFn ψ (point x 0))) ∧
    (∃ k, ∀ z, HalfPlaneTest z → U z = logPotential g z + k) ∧
    TangentialInDistributions a (fun x => -hilbert g x) T test testDeriv := by
  have hMeas := transform_measurable (fun t => (g t : ℂ)) (Complex.continuous_ofReal.measurable.comp hg)
  have hSpectral := physical_neumann_spectral_energy (fun t => (g t : ℂ)) hMeas hL1 h0 hδ hδ1 hMoment hp hLp
  have hV := (H.poissonPlancherel hSpectral).1
  have hWall ψ : weakDirichlet (logPotential g) (volumeTestFn ψ) =
      pair g (fun x => volumeTestFn ψ (point x 0)) := by
    have hs := slab_dirichlet_limit _ _ (H.logTestEnergyProduct hV ψ)
    have he : ∀ᶠ y : ℝ in 𝓝[>] (0:ℝ),
        (∫ z in {x : Plane | y < x 1}, dirichletPair (logPotential g) (volumeTestFn ψ) z) =
          pair (poissonTrace g y) (fun x => volumeTestFn ψ (point x y)) := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact H.logSlabGreen y hy ψ
    exact tendsto_nhds_unique (hs.congr' he) (H.wallPoissonLimit ψ)
  obtain ⟨R,D,hR,hD,hDE,hDL,hDM⟩ := H.homogeneousReflection hV
    (fun ψ => (H.weakU ψ).trans (hWall ψ).symm)
  obtain ⟨k,hk⟩ := finite_energy_reflected_correction_constant R 0 D
    (by simpa only [Pi.zero_apply, sub_zero] using hD) hDE hDL hDM
  have hCorrect (z : Plane) (hz : HalfPlaneTest z) : U z = logPotential g z + k := by
    have hc := (hR z hz).symm.trans (by simpa using hk z)
    linarith
  refine ⟨hV,(H.poissonPlancherel hSpectral).2,hWall,⟨k,hCorrect⟩,?_⟩
  intro ψ
  have hline {y : ℝ} (hy : 0 < y) :
      pair (fun x => U (point x y)) (testDeriv ψ) =
        pair (poissonTrace (hilbert g) y) (test ψ) := by
    have hxy (x : ℝ) : HalfPlaneTest (point x y) := by
      simpa [HalfPlaneTest, point] using hy
    have he : (fun x => U (point x y) * testDeriv ψ x) =
        (fun x => logPotential g (point x y) * testDeriv ψ x + k * testDeriv ψ x) := by
      funext x
      rw [hCorrect _ (hxy x), add_mul]
    unfold pair
    rw [he, integral_add (H.logSliceTestIntegrable y hy ψ) ((H.derivativeTestIntegrable ψ).const_mul _),
      integral_const_mul, H.derivativeTestMeanZero, mul_zero, add_zero]
    exact H.logHorizontalIBP y hy ψ
  have he : ∀ᶠ y : ℝ in 𝓝[>] (0:ℝ),
      pair (fun x => U (point x y)) (testDeriv ψ) = pair (poissonTrace (hilbert g) y) (test ψ) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact hline hy
  have hpEq := (H.physicalTraceLimit ψ).congr' he
  have hFin := tendsto_nhds_unique hpEq (H.hilbertPoissonLimit ψ)
  rw [hFin]
  simp [pair, neg_mul, integral_neg]

/-- A weak tangential derivative is unique for a separating smooth test class.
The named instance of separation is the fundamental lemma for locally integrable
distributions. This turns the §3 test identity into the a.e. linkage consumed by
the separately checked contact-obstruction proof. -/
theorem same_trace_actual_hilbert_derivative {T : Type*}
    (test testDeriv : T → ℝ → ℝ) (a aPrime Hg : ℝ → ℝ)
    (ha : TangentialInDistributions a aPrime T test testDeriv)
    (hh : TangentialInDistributions a (fun x => -Hg x) T test testDeriv)
    (hP : ∀ ψ, Integrable (fun t => aPrime t * test ψ t))
    (hH : ∀ ψ, Integrable (fun t => Hg t * test ψ t))
    (hSeparate : (∀ ψ, pair (fun x => aPrime x + Hg x) (test ψ) = 0) →
      (fun x => aPrime x + Hg x) =ᵐ[volume] 0) :
    aPrime =ᵐ[volume] (fun x => -Hg x) := by
  have he := hSeparate (fun ψ => by
    have h1 := ha ψ
    have h2 := hh ψ
    change (∫ t, a t * testDeriv ψ t) = -(∫ t, aPrime t * test ψ t) at h1
    change (∫ t, a t * testDeriv ψ t) = -(∫ t, (-Hg t) * test ψ t) at h2
    simp only [neg_mul, integral_neg, neg_neg] at h2
    unfold pair
    simp only [add_mul, integral_add (hP ψ) (hH ψ)]
    linarith)
  exact he.mono fun t ht => by
    change aPrime t + Hg t = 0 at ht
    linarith

end SloshingNeumann
