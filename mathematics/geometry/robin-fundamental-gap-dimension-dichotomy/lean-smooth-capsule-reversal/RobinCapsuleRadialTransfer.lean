import RobinCapsuleGaugeDerivatives
import RobinCapsuleSmoothBoundary
import RobinCapsulePhysical

open Set Filter Topology Metric MeasureTheory
open scoped Pointwise

noncomputable section
namespace RobinCapsule
open RobinSmoothing

variable {X H Q E F : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Raw coefficients on the common radial coordinates. The coefficient
formula is a continuous function of a positive radial gauge and finite
first derivatives (e.g. determinants, positive square roots and inverse
matrices in the physical L²/trace transformation). No coefficient
convergence or spectral limit is supplied. -/
structure RoundedRadialMultiplier (d : ℕ) (s ε : ℝ) (δ : ℕ→ℝ)
    (X H Q E F : Type*) [MeasurableSpace X] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : ℕ→H→L[ℝ] Q) (B₀ : H→L[ℝ] Q) where
  measure : Measure X
  position : X→Ambient d
  directional : ℕ→X→Fin (d+2)→ℝ
  directional₀ : X→Fin (d+2)→ℝ
  coeffFormula : X→RadialGaugeJet d→E→L[ℝ] F
  represent : H→X→E
  bound : ℝ
  bound_nonnegative : 0≤bound
  square_integrable : ∀ u, Integrable (fun x => ‖represent u x‖^2) measure
  differentiability : ∀ᵐ x ∂measure,
    (∀ n i, HasDerivAt (fun t : ℝ => gauge (roundedCapsule d s ε (δ n))
      (position x+t•EuclideanSpace.single i 1)) (directional n x i) 0) ∧
    (∀ i, HasDerivAt (fun t : ℝ => gauge (actualCapsule d (2*(s+ε)) ε)
      (position x+t•EuclideanSpace.single i 1)) (directional₀ x i) 0)
  bounded_formulas : ∀ᵐ x ∂measure,
    (∀ n, ‖coeffFormula x
      (gauge (roundedCapsule d s ε (δ n)) (position x),directional n x)‖≤bound) ∧
    ‖coeffFormula x
      (gauge (actualCapsule d (2*(s+ε)) ε) (position x),directional₀ x)‖≤bound
  local_continuity : ∀ᵐ x ∂measure, ∀ w : E, ContinuousAt (fun q => coeffFormula x q w)
    (gauge (actualCapsule d (2*(s+ε)) ε) (position x),directional₀ x)
  measurability : ∀ n u, AEStronglyMeasurable (fun x =>
    ‖coeffFormula x (gauge (roundedCapsule d s ε (δ n)) (position x),directional n x) (represent u x) -
      coeffFormula x (gauge (actualCapsule d (2*(s+ε)) ε) (position x),directional₀ x) (represent u x)‖^2) measure
  realization : ∀ n u, ‖B n u-B₀ u‖^2 = ∫ x,
    ‖coeffFormula x (gauge (roundedCapsule d s ε (δ n)) (position x),directional n x) (represent u x) -
      coeffFormula x (gauge (actualCapsule d (2*(s+ε)) ε) (position x),directional₀ x) (represent u x)‖^2 ∂measure

-- The output Hilbert space may differ from the graph/coordinate input.
def RoundedRadialMultiplier.toReadout {d : ℕ} {s ε : ℝ} {δ : ℕ→ℝ}
    {B : ℕ→H→L[ℝ] Q} {B₀ : H→L[ℝ] Q}
    (T : RoundedRadialMultiplier d s ε δ X H Q E F B B₀)
    (hs : 0<s) (hε : 0<ε) (hδ : ∀ n, 0<δ n) (hds : ∀ n, δ n≤s)
    (hlim : Tendsto δ atTop (𝓝 0)) :
    MatrixMultiplierReadout X E F B B₀ where
  measure := T.measure
  coefficient n x := T.coeffFormula x
    (gauge (roundedCapsule d s ε (δ n)) (T.position x),T.directional n x)
  coefficient₀ x := T.coeffFormula x
    (gauge (actualCapsule d (2*(s+ε)) ε) (T.position x),T.directional₀ x)
  represent := T.represent
  size := T.bound
  size_nonneg := T.bound_nonnegative
  squareIntegrable := T.square_integrable
  uniformCoefficients := T.bounded_formulas
  pointwiseCoefficients := by
    filter_upwards [T.differentiability,T.local_continuity] with x hD hC
    intro w
    exact (hC w).tendsto.comp
      (radial_gauge_jet_tendsto hs hε δ hδ hds hlim (T.position x)
        (fun n => T.directional n x) (T.directional₀ x) hD.1 hD.2)
  measurableNorms := T.measurability
  exactL2Norm := T.realization

end RobinCapsule

namespace RobinCapsule
open RobinSmoothing

def roundThickness (s : ℝ) (n : ℕ) : ℝ := s/((n : ℝ)+1)

theorem roundThickness_properties {s : ℝ} (hs : 0<s) :
    (∀ n, 0<roundThickness s n) ∧ (∀ n, roundThickness s n≤s)
      ∧ Tendsto (roundThickness s) atTop (𝓝 0) := by
  have hpos (n : ℕ) : 0<(n:ℝ)+1 := by positivity
  refine ⟨fun n => div_pos hs (hpos n),fun n => (div_le_iff₀ (hpos n)).mpr ?_,
    ?_⟩
  · have h := mul_nonneg hs.le (Nat.cast_nonneg (α := ℝ) n)
    nlinarith
  · have h := tendsto_atTop_add_const_right atTop (1:ℝ) (tendsto_natCast_atTop_atTop (R := ℝ))
    exact h.const_div_atTop s

structure RoundedPhysicalField (d : ℕ) (V : Type*) (Ω : Set (Ambient d)) where
  surface : Measure (Ambient d)
  value : V→Ambient d→ℝ
  gradient : V→Ambient d→Ambient d
  trace : V→Ambient d→ℝ

variable {V Hm G K X E F : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Hm] [NormedSpace ℝ Hm]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Actual same-parameter weak Robin forms on the approximants and on
the limiting capsule, pulled back to a single reference graph. -/
structure RoundedPhysicalIndex (d : ℕ) (s ε β : ℝ) (j : ℕ)
    (V Hm G K X E F : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Hm] [NormedSpace ℝ Hm]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  graph : ChartTransferCore V Hm G K (Fin j)
  mass : RoundedRadialMultiplier d s ε (roundThickness s) X Hm Hm E F graph.massWeight graph.massWeight₀
  energy : RoundedRadialMultiplier d s ε (roundThickness s) X G K E F graph.formWeight graph.formWeight₀
  adjoint : RoundedRadialMultiplier d s ε (roundThickness s) X K G E F
    (fun n => (graph.formWeight n).adjoint) graph.formWeight₀.adjoint
  fields : ∀ n, RoundedPhysicalField d V (roundedCapsule d s ε (roundThickness s n))
  fields₀ : RoundedPhysicalField d V (actualCapsule d (2*(s+ε)) ε)
  massIdentity : ∀ n u, ‖(graph.P n).mass u‖^2 =
    ∫ x in roundedCapsule d s ε (roundThickness s n), (fields n).value u x ^ 2
  massIdentity₀ : ∀ u, ‖graph.P₀.mass u‖^2 =
    ∫ x in actualCapsule d (2*(s+ε)) ε, fields₀.value u x ^ 2
  energyIdentity : ∀ n u, ‖(graph.P n).energy u‖^2 =
    (∫ x in roundedCapsule d s ε (roundThickness s n), ‖(fields n).gradient u x‖^2) +
      β*(∫ x, (fields n).trace u x ^ 2 ∂(fields n).surface)
  energyIdentity₀ : ∀ u, ‖graph.P₀.energy u‖^2 =
    (∫ x in actualCapsule d (2*(s+ε)) ε, ‖fields₀.gradient u x‖^2) +
      β*(∫ x, fields₀.trace u x ^ 2 ∂fields₀.surface)

theorem actual_rounded_capsule_index_converges {d j : ℕ} {s ε β : ℝ} (hs : 0<s) (hε : 0<ε)
    (P : RoundedPhysicalIndex d s ε β j V Hm G K X E F) :
    Tendsto (fun n => (P.graph.P n).value) atTop (𝓝 P.graph.P₀.value) := by
  obtain ⟨ha,hb,hc⟩ := roundThickness_properties hs
  exact robin_fixed_index_from_pointwise_chart_coefficients P.graph
    (P.mass.toReadout hs hε ha hb hc) (P.energy.toReadout hs hε ha hb hc)
    (P.adjoint.toReadout hs hε ha hb hc)

variable {VR W HR KR : Type*} [AddCommGroup VR] [Module ℝ VR]
  [AddCommGroup W] [Module ℝ W]
  [NormedAddCommGroup HR] [InnerProductSpace ℝ HR]
  [NormedAddCommGroup KR] [InnerProductSpace ℝ KR]

/-- Theorem 2: one actual positive-parameter smooth strict reversal at
the original diameter, not a small-domain or changed-parameter comparison. -/
theorem original_smooth_capsule_interval_reversal {d : ℕ} {D β : ℝ} (hβ : 0<β)
    (R : QuadraticParallelBodyRegularity d)
    (A : TwoCapsuleIndices d β VR W HR KR)
    (hD : A.first.comparison.diameter = D)
    (charts : ∀ m,
      let ε := A.first.comparison.thickness m
      let s := D/2-ε
      ∃ U : RoundedPhysicalIndex d s ε β 1 V Hm G K X E F,
      ∃ V₂ : RoundedPhysicalIndex d s ε β 2 V Hm G K X E F,
      U.graph.P₀.value = originalCapsuleRobinValue A.first m ∧
      V₂.graph.P₀.value = originalCapsuleRobinValue A.second m ∧
      ∀ n, U.fields n = V₂.fields n) :
    ∃ m : ℕ,
      let ε := A.first.comparison.thickness m
      let s := D/2-ε
      ∃ U : RoundedPhysicalIndex d s ε β 1 V Hm G K X E F,
      ∃ V₂ : RoundedPhysicalIndex d s ε β 2 V Hm G K X E F,
      ∃ n : ℕ,
        Metric.diam (roundedCapsule d s ε (roundThickness s n)) = D ∧
        IsOpen (roundedCapsule d s ε (roundThickness s n)) ∧
        0 ∈ roundedCapsule d s ε (roundThickness s n) ∧
        StrictConvex ℝ (closure (roundedCapsule d s ε (roundThickness s n))) ∧
        HasSmoothBoundary (roundedCapsule d s ε (roundThickness s n)) ∧
        U.fields n = V₂.fields n ∧
        (V₂.graph.P n).value - (U.graph.P n).value < RobinInterval.actualIntervalGap D β := by
  obtain ⟨m,hm⟩ := (original_thin_capsule_strict_interval_reversal hβ A).2.exists
  rw [hD] at hm
  let ε := A.first.comparison.thickness m
  let s := D/2-ε
  have hε : 0<ε := (A.first.halfWidth m).1
  have hs : 0<s := by
    unfold s ε
    have h := A.first.strictHalfWidth m
    rwa [sub_pos,←hD]
  obtain ⟨U,V₂,hU,hV₂,hfields⟩ := charts m
  have hgap := (actual_rounded_capsule_index_converges hs hε V₂).sub
    (actual_rounded_capsule_index_converges hs hε U)
  rw [hU,hV₂] at hgap
  obtain ⟨n,hn⟩ := (hgap.eventually_lt_const hm).exists
  obtain ⟨a,b,_⟩ := roundThickness_properties hs
  have ho : IsOpen (roundedCapsule d s ε (roundThickness s n)) := isOpen_ball.add_left
  have hz : 0 ∈ roundedCapsule d s ε (roundThickness s n) :=
    (rounded_capsule_sandwich d hs hε (a n)).1
      (capsule_contains_center_ball d hs (mem_ball_self hε))
  refine ⟨m,U,V₂,n,?_,ho,hz,rounded_capsule_strictly_convex_closure hs hε (a n) (b n),
    rounded_capsule_smooth_boundary R hs hε (a n),hfields n,hn⟩
  have hDia := rounded_capsule_exact_fixed_diameter d hs hε (a n) (b n)
  convert hDia using 1
  unfold s
  ring

#print axioms actual_rounded_capsule_index_converges
#print axioms original_smooth_capsule_interval_reversal
end RobinCapsule
