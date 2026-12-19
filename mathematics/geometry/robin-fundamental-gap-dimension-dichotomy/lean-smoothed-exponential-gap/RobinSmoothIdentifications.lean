import RobinSmoothDiameter
import RobinChartCoefficients

open MeasureTheory Set Filter Topology
open scoped BigOperators

noncomputable section
namespace RobinSmoothing
open RobinThin

def normalizedExpDefining (k : ℕ) (D ε : ℝ) (n : ℕ) (x : ThinPoint k) : ℝ :=
  expWalls (thinWallFamily k D ε) (steepness k D ε n)
    ((D/smoothedDiameter k D ε n)⁻¹ • x)

theorem normalized_smooth_regular_definition (k : ℕ) {D ε : ℝ}
    (hD : 0<D) (hε : 0<ε) (n : ℕ) :
    normalizedSmoothDomain k D ε n = {x | normalizedExpDefining k D ε n x < 1} ∧
    ContDiff ℝ ⊤ (normalizedExpDefining k D ε n) ∧
    StrictConvex ℝ {x | normalizedExpDefining k D ε n x ≤ 1} ∧
    (∀ x, normalizedExpDefining k D ε n x=1 →
      0 < deriv (fun t : ℝ => normalizedExpDefining k D ε n (t • x)) 1) := by
  let s := D/smoothedDiameter k D ε n
  let W := thinWallFamily k D ε
  let p := steepness k D ε n
  have hs : 0<s := div_pos hD (smoothed_diameter_positive k hD hε n)
  have hp : 0<p := (steepness_bounds k hD hε n).1
  have h0 : expWalls W p 0<1 := approximant_at_origin k hD hε n
  refine ⟨?_,?_⟩
  · ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change expWalls W p (s⁻¹ • (s • y)) < 1
      rw [smul_smul,inv_mul_cancel₀ hs.ne',one_smul]
      exact hy
    · intro hx
      refine ⟨s⁻¹ • x,hx,?_⟩
      change s • (s⁻¹ • x) = x
      rw [smul_smul,mul_inv_cancel₀ hs.ne',one_smul]
  · have hCD : ContDiff ℝ ⊤ (normalizedExpDefining k D ε n) :=
      (smooth_expWalls W p).comp (by fun_prop)
    refine ⟨hCD,?_,?_⟩
    · intro x hx y hy hxy a b ha hb hab
      have hxy' : s⁻¹ • x ≠ s⁻¹ • y := by
        intro hh
        apply hxy
        have ht := congrArg (fun z : ThinPoint k => s • z) hh
        simpa only [smul_smul,mul_inv_cancel₀ hs.ne',one_smul] using ht
      have h := (expWalls_strictConvex W hp).2 (mem_univ (s⁻¹ • x)) (mem_univ (s⁻¹ • y))
        hxy' ha hb hab
      have h1 : s⁻¹ • (a • x + b • y) = a • (s⁻¹ • x) + b • (s⁻¹ • y) := by
        rw [smul_add,smul_comm s⁻¹ a,smul_comm s⁻¹ b]
      have hlt : normalizedExpDefining k D ε n (a • x + b • y)<1 := by
        change expWalls W p (s⁻¹ • (a • x + b • y))<1
        rw [h1]
        simp only [smul_eq_mul] at h
        change expWalls W p (s⁻¹ • x)≤1 at hx
        change expWalls W p (s⁻¹ • y)≤1 at hy
        apply h.trans_le
        linear_combination a*hx+b*hy+hab
      exact (interior_maximal
        (show {x | normalizedExpDefining k D ε n x<1} ⊆
          {x | normalizedExpDefining k D ε n x≤1} from
            fun x hx => (show normalizedExpDefining k D ε n x<1 from hx).le)
        (isOpen_lt hCD.continuous continuous_const)) hlt
    · intro x hx
      change expWalls W p (s⁻¹ • x)=1 at hx
      have h := radial_derivative_positive_at_regular_boundary W hp h0 (s⁻¹ • x) hx
      have he : (fun t : ℝ => normalizedExpDefining k D ε n (t • x)) =
          (fun t : ℝ => expWalls W p (t • (s⁻¹ • x))) := by
        funext t
        change expWalls W p (s⁻¹ • (t • x)) = _
        rw [smul_comm]
      rwa [he]

/-- A real physical trial and its weak gradient and trace on the actual
normalized domain. The squared gradient is in the physical Euclidean norm,
not the product norm used only to encode coordinates of the thin body. -/
structure RobinPhysicalFields (k : ℕ) (V : Type*) (Ω : Set (ThinPoint k)) where
  surface : Measure (ThinPoint k)
  value : V → ThinPoint k → ℝ
  axialDerivative : V → ThinPoint k → ℝ
  transverseDerivative : V → ThinPoint k → EuclideanSpace ℝ (Fin (k+2))
  trace : V → ThinPoint k → ℝ

variable {V Hm G K X E F : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Hm] [NormedSpace ℝ Hm]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- One fixed-index Robin min--max on the actual smoothed, normalized
domains. The input chart maps use the usual change of variables for the
physical H¹ gradient, surface trace, and Lebesgue mass, on a common ball. -/
structure PhysicalRobinIndexCharts (k : ℕ) (D ε β : ℝ) (j : ℕ)
    (V Hm G K X E F : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Hm] [NormedSpace ℝ Hm]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  core : ChartTransferCore V Hm G K (Fin j)
  massCoefficients : MatrixMultiplierReadout X E F core.massWeight core.massWeight₀
  formCoefficients : MatrixMultiplierReadout X E F core.formWeight core.formWeight₀
  transposeCoefficients : MatrixMultiplierReadout X E F (fun n => (core.formWeight n).adjoint)
    core.formWeight₀.adjoint
  fields : ∀ n, RobinPhysicalFields k V (normalizedSmoothDomain k D ε n)
  fields₀ : RobinPhysicalFields k V (normalizedThinDomain k D ε)
  physicalMass : ∀ n u, ‖(core.P n).mass u‖^2 =
    ∫ z in normalizedSmoothDomain k D ε n, (fields n).value u z ^ 2
  physicalMass₀ : ∀ u, ‖core.P₀.mass u‖^2 =
    ∫ z in normalizedThinDomain k D ε, fields₀.value u z ^ 2
  physicalEnergy : ∀ n u, ‖(core.P n).energy u‖^2 =
    (∫ z in normalizedSmoothDomain k D ε n, ((fields n).axialDerivative u z)^2 + ‖(fields n).transverseDerivative u z‖^2) +
      β*(∫ z, (fields n).trace u z ^ 2 ∂(fields n).surface)
  physicalEnergy₀ : ∀ u, ‖core.P₀.energy u‖^2 =
    (∫ z in normalizedThinDomain k D ε, (fields₀.axialDerivative u z)^2 + ‖fields₀.transverseDerivative u z‖^2) +
      β*(∫ z, fields₀.trace u z ^ 2 ∂fields₀.surface)

theorem actual_smooth_robin_index_converges {k j : ℕ} {D ε β : ℝ}
    (A : PhysicalRobinIndexCharts k D ε β j V Hm G K X E F) :
    Tendsto (fun n => (A.core.P n).value) atTop (𝓝 A.core.P₀.value) :=
  robin_fixed_index_from_pointwise_chart_coefficients
    A.core A.massCoefficients A.formCoefficients A.transposeCoefficients

#print axioms normalized_smooth_regular_definition
#print axioms actual_smooth_robin_index_converges
end RobinSmoothing
