import LondonActualCoordinateMultiplierYoung
import LondonActualPairTensorShiftedForm
import LondonActualAtomicDirichletDomain
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*}[Fintype S][DecidableEq S]

/-- Actual localized coordinate multiplication need only be bounded on
its Dirichlet ball. The ground and test waves vanish beyond that ball;
the literal uncut potential and the ball cutoff yield identical
quadratic-form integrals. -/
theorem actual_london_dirichlet_coordinate_multiplier_young (W:E→ℝ)(hW:Measurable W)
    {ℓ a β:ℝ}(ha:0≤a)(hβ:0<β)(hBound:∀x:E,‖x‖<ℓ→|W x|≤a)
    (u:LondonAtomicH1Graph μ)(hu:u∈londonAtomicDirichlet μ ℓ)(hMu:‖u.1‖=1)
    (F:(S→E)→ℝ)(hFM:Measurable F)(hF:MemLp F 2 (Measure.pi (fun _:S=>μ)))(i:S)
    (hSup:∀x:S→E,ℓ≤‖x i‖→F x=0):
    let g:=(u.1:E→ℝ)
    let P:=londonCoordinateGroundProj μ g F i
    let ν:=Measure.pi (fun _:S=>μ)
    let d:=∫t in ball (0:E) ℓ,W t*(g t)^2 ∂μ
    Integrable (fun x:S→E=>W (x i)*(F x)^2) ν ∧
    -β*((∫x:S→E,(F x)^2 ∂ν)-(∫x:S→E,(P x)^2 ∂ν))-
      (|d|+9*a^2/(4*β))*(∫x:S→E,(F x)^2 ∂ν)≤∫x:S→E,W (x i)*(F x)^2 ∂ν:=by
  intro g P ν d
  let U:=(ball (0:E) ℓ).indicator W
  have hU:Measurable U:=hW.indicator measurableSet_ball
  have hUB(x:E):|U x|≤a:=by
    by_cases hx:x∈ball (0:E) ℓ
    · rw [show U x=W x by exact indicator_of_mem hx _]
      exact hBound x (by simpa [mem_ball,dist_eq_norm] using hx)
    · simp [U,hx,ha]
  have hgM:Measurable g:=(Lp.stronglyMeasurable (u.1:Lp ℝ 2 μ)).measurable
  have hg:MemLp g 2 μ:=Lp.memLp u.1
  have hNorm:(∫t:E,(g t)^2 ∂μ)=1:=by
    simp only [pow_two,g]
    rw [london_l2_mass_pairing μ,real_inner_self_eq_norm_sq,hMu,one_pow]
  have H:=actual_london_coordinate_multiplier_young μ U hU ha hβ hUB g hgM hg hNorm F hFM hF i
  have hD:(∫t:E,U t*(g t)^2 ∂μ)=d:=by
    have EE:(fun t:E=>U t*(g t)^2)=(ball (0:E) ℓ).indicator (fun t=>W t*(g t)^2):=by
      funext t
      by_cases ht:t∈ball (0:E) ℓ <;> simp [U,ht]
    rw [EE,integral_indicator measurableSet_ball]
  have hS:(fun x:S→E=>U (x i)*(F x)^2)=(fun x:S→E=>W (x i)*(F x)^2):=by
    funext x
    by_cases hx:x i∈ball (0:E) ℓ
    · simp [U,hx]
    · have hh:ℓ≤‖x i‖:=by simpa [mem_ball,dist_eq_norm,not_lt] using hx
      simp [U,hSup x hh]
  exact ⟨hS ▸ H.1,by simpa only [hD,hS] using H.2⟩
#print axioms actual_london_dirichlet_coordinate_multiplier_young
end
end LondonLower
