import LondonActualLocalConvolution

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Metric Set
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S K:Type*} [Fintype S] [DecidableEq S] [Fintype K]

def londonDefectFieldSquare (F:E→K→ℝ)(x:E):ℝ:=∑k,(F x k)^2

def londonLocalSmoothedSquare (ζ:E→ℝ)(T:ℝ)(F:E→K→ℝ)(u:E):ℝ:=
  ∑k,(londonSmoothedComponent μ ζ T (fun x=>F x k) u)^2

/-- Actual uniform pointwise vector square of the convoluted field, with no
site-count loss and the exact three-dimensional radius scaling. -/
theorem actual_london_smoothed_field_square (hDim:Module.finrank ℝ E=3)
    (ζ:E→ℝ)(hζcont:Continuous ζ)(hζsq:Integrable (fun x=>(ζ x)^2) μ)
    {T ell:ℝ}(hT:0<T)(hζ:∀z,1≤‖z‖→ζ z=0)
    (F:E→K→ℝ)(hF:∀k,MemLp (fun x=>F x k) 2 μ)(y u:E)(hu:u∈ball y ell):
    londonLocalSmoothedSquare μ ζ T F u ≤
      (T^3)⁻¹*(∫x,(ζ x)^2 ∂μ)*(∫ x in ball y (T+ell),londonDefectFieldSquare F x ∂μ) := by
  unfold londonLocalSmoothedSquare londonDefectFieldSquare
  rw [integral_finset_sum _ (fun k _=>(hF k).integrable_sq.integrableOn),Finset.mul_sum]
  exact Finset.sum_le_sum (fun k _=>
    actual_london_smoothed_component_CS μ hDim ζ hζcont hζsq hT hζ (fun x=>F x k) (hF k) y u hu)

/-- The actual local upper radius from convolution, rather than an
assumed bound on the local sup gradient. -/
def londonSmoothedRadius (ζ:E→ℝ)(T ell:ℝ)(F:E→K→ℝ)(y:E):ℝ:=
  Real.sqrt ((T^3)⁻¹*(∫x,(ζ x)^2 ∂μ)*(∫x in ball y (T+ell),londonDefectFieldSquare F x ∂μ))

theorem actual_london_smoothed_radius_square (ζ:E→ℝ){T ell:ℝ}(hT:0<T)
    (F:E→K→ℝ)(y:E):
    (londonSmoothedRadius μ ζ T ell F y)^2=
      (T^3)⁻¹*(∫x,(ζ x)^2 ∂μ)*(∫x in ball y (T+ell),londonDefectFieldSquare F x ∂μ) := by
  unfold londonSmoothedRadius
  apply Real.sq_sqrt
  have hA:0≤∫ x,(ζ x)^2 ∂μ:=integral_nonneg (fun x=>sq_nonneg _)
  have hB:0≤∫ x in ball y (T+ell),londonDefectFieldSquare F x ∂μ:=
    integral_nonneg (fun x=>Finset.sum_nonneg (fun _ _=>sq_nonneg _))
  positivity

/-- Uniform control of the true local smoothed component vector and the
global disjoint-energy budget from the literal L² defect field. The
classical Coulomb identity is the only electrostatic energy input here. -/
theorem actual_london_physical_defect_smoothing_budget
    (hDim:Module.finrank ℝ E=3) (ζ:E→ℝ)(hζcont:Continuous ζ)
    (hζsq:Integrable (fun x=>(ζ x)^2) μ)(hζ:∀z,1≤‖z‖→ζ z=0)
    (y:S→E)(s ell:S→ℝ)(hs:∀i,0<s i)(hsep:∀i j,i≠j→s i≤dist (y i) (y j))
    {L M D:ℝ}(hL:0<L)(hM:0<M)(hEll:∀i,L≤ell i)
    (hsmall:∀i,M*ell i+ell i≤s i/100)
    (F:E→K→ℝ)(hF:∀k,MemLp (fun x=>F x k) 2 μ)
    (hCoulomb:(∫x,londonDefectFieldSquare F x ∂μ)=8*Real.pi*D):
    let t:=fun i=>londonSmoothedRadius μ ζ (M*ell i) (ell i) F (y i)
    (∀i,0≤t i) ∧
    (∀i u,u∈ball (y i) (ell i)→londonLocalSmoothedSquare μ ζ (M*ell i) F u≤(t i)^2) ∧
    (∑i,(ell i)^2*(t i)^2)≤(8*Real.pi*(∫x,(ζ x)^2 ∂μ)/(M^3*L))*D := by
  dsimp only
  have hT(i:S):0<M*ell i:=mul_pos hM (hL.trans_le (hEll i))
  have hC:0≤∫x,(ζ x)^2 ∂μ:=integral_nonneg (fun x=>sq_nonneg _)
  refine ⟨fun i=>Real.sqrt_nonneg _,?_,?_⟩
  · intro i u hu
    rw [actual_london_smoothed_radius_square μ ζ (hT i) F (y i)]
    exact actual_london_smoothed_field_square μ hDim ζ hζcont hζsq (hT i) hζ F hF (y i) u hu
  · apply actual_defect_field_budget μ (fun i=>ball (y i) (M*ell i+ell i))
      (londonDefectFieldSquare F) (fun i=>measurableSet_ball)
      (actual_adaptive_balls_disjoint y s (fun i=>M*ell i+ell i) hs hsep hsmall)
      (integrable_finset_sum _ (fun k _=>(hF k).integrable_sq))
      (fun x=>Finset.sum_nonneg (fun k _=>sq_nonneg _)) ell _ hL hM hC hEll
    · intro i
      rw [actual_london_smoothed_radius_square μ ζ (hT i) F (y i)]
      apply le_of_eq
      ring
    · exact hCoulomb

#print axioms actual_london_smoothed_field_square
#print axioms actual_london_smoothed_radius_square
#print axioms actual_london_physical_defect_smoothing_budget
end
end LondonLower
