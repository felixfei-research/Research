import GibbsDLRFinite
open scoped BigOperators
open Function Set Filter MeasureTheory
namespace GibbsFit.Binary
variable {k : ℕ}
local notation "Cc" => CompactlySupportedContinuousMap Configuration ℝ

theorem actual_stationary_finite_pair_site_limit (F : Ultrafilter ℕ) (hF : (F:Filter ℕ)≤atTop)
    (a : Fin (k+1)→ℝ) (ha : a 0=0) :
    ∃ ν : Measure Configuration, IsProbabilityMeasure ν ∧ MeasurePreserving shift ν ν ∧
      (∀ g : Cc, Tendsto (fun n => ∫ x,g x ∂periodicThermalLaw (finitePairPotential a) n)
        (F:Filter ℕ) (nhds (∫ x,g x ∂ν))) ∧
      (∀ (z : ℤ) (S : Finset ℤ) (g : Cc)
        (_hg : ∀ x y : Configuration, (∀ j∈S,x j=y j) → g x=g y),
          (∫ x,finitePairHeatBathTest a z g x ∂ν) = ∫ x,g x ∂ν) := by
  let μ (n : ℕ) := periodicThermalLaw (finitePairPotential a) n
  obtain ⟨ν,hν,ht⟩ := exists_actual_weak_ultralimit F μ (fun _=>inferInstance)
  letI := hν
  refine ⟨ν,hν,weak_ultralimit_stationary F μ (fun _=>periodicThermalLaw_stationary _ _) ν ht,ht,?_⟩
  intro z S g hg
  have hinf : ∀ᶠ n : ℕ in atTop, ∀ j∈S, |j-z|<((n+k+1:ℕ):ℤ) := by
    rw [S.eventually_all]
    intro j hj
    filter_upwards [eventually_ge_atTop ((j-z).natAbs+1)] with n hn
    have he : (j-z).natAbs = |j-z| := Int.natCast_natAbs _
    omega
  have hh : Filter.EventuallyEq (F:Filter ℕ)
      (fun n => ∫ x,finitePairHeatBathTest a z g x ∂μ n)
      (fun n => ∫ x,g x ∂μ n) :=
    (hinf.filter_mono hF).mono (fun n h=>actual_periodic_site_update_for_local_tests a ha z S h g hg)
  exact tendsto_nhds_unique ((ht (finitePairHeatBathTest a z g)).congr' hh) (ht g)
#print axioms actual_stationary_finite_pair_site_limit
end GibbsFit.Binary

