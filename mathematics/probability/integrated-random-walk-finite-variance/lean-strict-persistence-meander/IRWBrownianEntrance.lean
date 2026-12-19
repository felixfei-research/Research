import IRWEndpointScaling
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Topology Interval
namespace IRWHarmonic

noncomputable def Dilation (τ : ℝ) (z : State) : State := scaleBy (Real.sqrt τ) z

noncomputable def brownState {Ω : Type*} (W : Ω→ℝ→ℝ) (ω : Ω) (z : State) (t : ℝ) : State :=
  (z.1+t*z.2+(∫ s in (0:ℝ)..t,W ω s),z.2+W ω t)

def brownAlive {Ω : Type*} (W : Ω→ℝ→ℝ) (z : State) (t : ℝ) : Set Ω :=
  {ω | ∀ s∈Icc (0:ℝ) t, 0<(brownState W ω z s).1}

noncomputable def brownEntrance {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (W : Ω→ℝ→ℝ) (F : State→ℝ) (ε : ℝ) (z : State) : ℝ :=
  ∫ ω, (brownAlive W (Dilation ε z) (1-ε)).indicator
    (fun u=>F (brownState W u (Dilation ε z) (1-ε))) ω ∂ν

structure IsNamedBrownian {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (W : Ω→ℝ→ℝ) : Prop where
  zero : ∀ᵐ ω ∂ν, W ω 0=0
  continuity : ∀ᵐ ω ∂ν, Continuous (W ω)
  incrementLaw : ∀ s t : ℝ, 0≤s → s≤t →
    ν.map (fun ω=>W ω t-W ω s) = gaussianReal 0 (t-s).toNNReal
  independentIncrements : ∀ n : ℕ, ∀ t : Fin (n+1)→ℝ, Monotone t → 0≤t 0 →
    iIndepFun (fun i : Fin n=>fun ω => W ω (t i.succ)-W ω (t i.castSucc)) ν
  killedMeas : ∀ z t, MeasurableSet (brownAlive W z t)
  endpointMeas : ∀ z t, Measurable (fun ω=>brownState W ω z t)

lemma abs_brown_entrance_le {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {W : Ω→ℝ→ℝ} (hW : IsNamedBrownian ν W)
    {F : State→ℝ} (hF : Measurable F) {M : ℝ} (hM : ∀ z,|F z|≤M) (ε : ℝ) (z : State) :
    |brownEntrance ν W F ε z|≤M := by
  have hM0 : 0≤M := (abs_nonneg _).trans (hM 0)
  let A := brownAlive W (Dilation ε z) (1-ε)
  let ψ := fun u=>F (brownState W u (Dilation ε z) (1-ε))
  have hA : MeasurableSet A := hW.killedMeas _ _
  have hψ : Measurable ψ := hF.comp (hW.endpointMeas _ _)
  have hI : Integrable (A.indicator ψ) ν := by
    apply Integrable.of_bound (hψ.indicator hA).aestronglyMeasurable M
    exact ae_of_all _ (fun u=>by
      by_cases hz : u∈A
      · simpa only [indicator_of_mem hz,Real.norm_eq_abs] using hM (brownState W u (Dilation ε z) (1-ε))
      · rw [indicator_of_notMem hz,norm_zero]; exact hM0)
  unfold brownEntrance
  rw [←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have ht := integral_mono hI.norm (integrable_const (μ:=ν) M) (fun u=>by
    change ‖A.indicator ψ u‖≤M
    by_cases hz : u∈A
    · simpa only [indicator_of_mem hz,Real.norm_eq_abs] using hM (brownState W u (Dilation ε z) (1-ε))
    · rw [indicator_of_notMem hz,norm_zero]; exact hM0)
  simpa using ht

/-- The compact positive-height Brownian theorem at (10), including
negative velocities. This is an analytic input at the Brownian level,
not a conditioned entrance theorem for the discrete walk. -/
def NamedBrownianBoundary {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (W : Ω→ℝ→ℝ) (h : State→ℝ) (κ : ℝ) (m : Measure State) (F : State→ℝ) : Prop :=
  ∀ δ>0, ∀ L≥1, ∀ η>0, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ z∈compactCut δ L,
    |brownEntrance ν W F ε z/(quarterScale ε*h z) -(κ*(∫ y,F y ∂m))|≤η

def ReferenceTimeScale (t : ℕ→ℝ) : Prop :=
  Tendsto (fun n=>t n/(n:ℝ)) atTop (𝓝 1)

lemma usual_time_scale : ReferenceTimeScale (fun n=>(n:ℝ)) := by
  unfold ReferenceTimeScale
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hz : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  exact (div_self hz).symm

lemma one_later_time_scale : ReferenceTimeScale (fun n=>(n:ℝ)+1) := by
  unfold ReferenceTimeScale
  have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)).add (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  apply (show Tendsto (fun n : ℕ => 1+(n:ℝ)⁻¹) atTop (𝓝 1) by simpa using h).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hz : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  field_simp [hz]

/-- Unconditioned finite-variance invariance principle at a fixed split,
with the killed event and deterministic varying starting points in one fixed
compact. It is used only after the first killed segment is integrated. -/
def NamedFixedSplitDonsker {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (ν : Measure Ω)
    (W : Ω→ℝ→ℝ) (F : State→ℝ) : Prop :=
  ∀ t : ℕ→ℝ, ReferenceTimeScale t → ∀ ε ∈ Ioo (0:ℝ) (1/2), ∀ δ>0, ∀ L≥1, ∀ η>0,
    ∀ᶠ n : ℕ in atTop, ∀ z, scaledState (splitTime ε n:ℝ) z∈compactCut δ L →
      |scaledExpectation μ F (n-splitTime ε n) (t n) z -
        brownEntrance ν W F ε (scaledState (splitTime ε n:ℝ) z)|≤η

end IRWHarmonic
