import LiebActualPhysicalSlotAEProduct

/-! Strong L² of the actual finite physical multiplier when limiting
wavefunction, jets or weighted derivative terms vanish at the density
nodes. No global positive lower bound for the density is imposed. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "J" => Fin (N+1)

theorem actual_finite_physical_product_strong
    (S : Finset J) (a : ℕ→J→E→ℝ) (a0 : J→E→ℝ) (r : E→ℝ)
    (f : ℕ→X→H) (f0 : X→H)
    (hAM : ∀ n j,Measurable (a n j)) (hA0M : ∀ j,Measurable (a0 j))
    (hB : ∀ n j x,0≤a n j x ∧ a n j x≤1) (hB0 : ∀ j x,0≤a0 j x ∧ a0 j x≤1)
    (hF : ∀ n,MemLp (f n) 2) (hF0 : MemLp f0 2)
    (hS : Tendsto (fun n=>∫ x,‖f n x-f0 x‖^2) atTop (𝓝 0))
    (hPt : ∀ j,∀ᵐ x ∂volume,r x≠0→Tendsto (fun n=>a n j x) atTop (𝓝 (a0 j x)))
    (hZero : ∀ j,∀ᵐ x ∂volume,r (x j)=0→f0 x=0) :
    Tendsto (fun n=>∫ x,‖actualPhysicalFiniteFactor S (a n) x • f n x-
      actualPhysicalFiniteFactor S a0 x • f0 x‖^2) atTop (𝓝 0) := by
  have hm n := actual_physical_finite_factor_mem S (a n) (hAM n) (hB n)
  have hm0 := actual_physical_finite_factor_mem S a0 hA0M hB0
  exact actual_variable_bounded_product_L2_limit volume
    (fun n=>actualPhysicalFiniteFactor S (a n)) (actualPhysicalFiniteFactor S a0) hm0.2 hm0.1.aestronglyMeasurable
    f0 f (fun n=>(hm n).2) (fun n=>(hm n).1.aestronglyMeasurable)
    hF0.aestronglyMeasurable (fun n=>(hF n).aestronglyMeasurable)
    ((memLp_two_iff_integrable_sq_norm hF0.aestronglyMeasurable).mp hF0)
    (fun n=>(memLp_two_iff_integrable_sq_norm (hF n).aestronglyMeasurable).mp (hF n))
    (fun n=>(memLp_two_iff_integrable_sq_norm ((hF n).sub hF0).aestronglyMeasurable).mp ((hF n).sub hF0)) hS
    (actual_finite_physical_factor_ae_limit S a a0 r f0 hPt hZero)

#print axioms actual_finite_physical_product_strong
end LiebFiniteSpinSewing
