import GibbsLocalTestInvariance
open scoped BigOperators ENNReal
open Set Function Filter MeasureTheory ProbabilityTheory
namespace GibbsFit.Binary
variable {k : ℕ}

theorem literal_finite_pair_profile_is_DLR (F : Ultrafilter ℕ) (e : ℕ→ℕ)
    (he : Tendsto e (F:Filter ℕ) atTop) (a : Fin (k+1)→ℝ) (ha0 : a 0=0)
    (p : Block k→ℝ)
    (hp : Tendsto (fun n=>periodicGibbsFlow (finitePairPotential a) (e n)) (F:Filter ℕ) (nhds p)) :
    ∃ (ν : Measure Configuration) (_ : IsProbabilityMeasure ν), MeasurePreserving shift ν ν ∧
      HasPairDLR (coeffExtend a) ν ∧ cylinderMass ν=p := by
  let G := F.map e
  obtain ⟨ν,hν,hs,hlim,h⟩ :=
    actual_stationary_finite_pair_site_limit G (show (G:Filter ℕ)≤atTop from he) a ha0
  letI := hν
  have ha := coeffExtend_summable_abs a
  have hz0 : coeffExtend a 0=0 := (coeffExtend_fin a (0:Fin (k+1))).trans ha0
  have hinv : ∀ z, pairHeatBathLaw (coeffExtend a) z ν=ν := by
    apply pairHeatBath_invariant_of_local_tests (coeffExtend a) ha ν
    intro z S g hg
    rw [generalPairHeatBathTest_coeffExtend_eq]
    exact h z S g hg
  have hdlr := (actual_pairDLR_iff_full_single_site_specifications _ hz0 ha ν).mpr hinv
  let μ n := periodicThermalLaw (finitePairPotential a) n
  have hh := weak_ultralimit_cylinders (k:=k) G μ ν hlim
  simp only [μ,periodicThermalLaw_cylinderMass] at hh
  have hhe : Tendsto e (F:Filter ℕ) (G:Filter ℕ) := le_rfl
  exact ⟨ν,hν,hs,hdlr,tendsto_nhds_unique (hh.comp hhe) hp⟩
#print axioms literal_finite_pair_profile_is_DLR
end GibbsFit.Binary

