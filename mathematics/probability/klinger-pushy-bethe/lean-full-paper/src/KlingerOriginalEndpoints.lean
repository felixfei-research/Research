import KlingerOriginalTail
noncomputable section
open Set MeasureTheory Classical Filter Asymptotics
open scoped BigOperators ENNReal NNReal Topology
namespace PushyBethe
variable {b k : ℕ} {σ : Type*} [MeasurableSpace σ]

theorem original_total_series (hb : 2≤b) (R : σ→LocalRoute b k)
    (hR:∀ x A,Measurable (fun s=>(R s).terminal x A)) (μ : Measure σ) [IsProbabilityMeasure μ]
    (c : WalkConvention) {ρ : ℝ} (hρ:ρ∈Icc 0 1) :
    ∑' m,originalRangeMass (by omega) R μ c ρ m =
      (leastVacancyRoot (b^(k+1)) (1-ρ))^(VacancyMachine.initialCount b k) := by
  let hb0:0<b:=by omega
  let ν:=densityWalkerLaw b μ ρ
  let E:=mixedWalkFinite hb0 R c
  let F:=mixedWalkRangeSize hb0 R c
  have he : E=⋃ m,F m := by
    ext q
    change q.2∈actualFiniteRange hb0 (R q.1) c↔_
    rw [actualFiniteRange_union,mem_iUnion,mem_iUnion]; rfl
  have hdis : Pairwise (fun i j=>Disjoint (F i) (F j)) := by
    intro i j hn
    exact Set.disjoint_left.mpr (by intro q hi hj; exact Set.disjoint_left.mp (actualFiniteRangeSize_disjoint hb0 (R q.1) c hn) hi hj)
  have hsum : ν E=∑' m,ν (F m) := by rw [he,measure_iUnion hdis (mixedWalkRangeSize_measurable hb0 R hR c)]
  haveI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (μ.prod (actualWalkerLaw b _ _)))
  have hh := congrArg ENNReal.toReal hsum
  rw [ENNReal.tsum_toReal_eq (fun m=>measure_ne_top ν (F m))] at hh
  change originalTrap hb0 R μ c ρ = ∑' m,originalRangeMass hb0 R μ c ρ m at hh
  rw [←hh,(original_probability_laws hb R hR μ c hρ).2.2.1]

theorem original_critical_trapping (hb : 2≤b) (R : σ→LocalRoute b k)
    (hR:∀ x A,Measurable (fun s=>(R s).terminal x A)) (μ : Measure σ) [IsProbabilityMeasure μ]
    (c : WalkConvention) :
    let D:=b^(k+1)
    let ρc:ℝ:=1-1/(D:ℝ)
    ∀ᵐ q ∂densityWalkerLaw b μ ρc,q∈mixedWalkFinite (by omega) R c := by
  let D:=b^(k+1)
  let ρc:ℝ:=1-1/(D:ℝ)
  have hd:=original_D_ge_two b k hb
  have hD:2≤(D:ℝ):=by exact_mod_cast hd
  have hD0:0<(D:ℝ):=by linarith
  have hp:0≤1/(D:ℝ) ∧ 1/(D:ℝ)≤1 := ⟨by positivity,(div_le_iff₀ hD0).mpr (by linarith)⟩
  have hρ:ρc∈Icc 0 1:=⟨by dsimp [ρc]; linarith [hp.2],by dsimp [ρc]; linarith [hp.1]⟩
  have hu:leastVacancyRoot D (1-ρc)=1 := by
    have hpp:(1-ρc:ℝ)∈Icc 0 1:=⟨by linarith [hρ.2],by linarith [hρ.1]⟩
    apply le_antisymm (vacancy_least_root_actual hd hpp).1.1.2
    apply le_of_not_gt
    intro h
    have hh:1<(D:ℝ)*(1-ρc):=(vacancy_least_root_below_one_iff hd hpp).mp h
    have he:(D:ℝ)*(1-ρc)=1 := by dsimp [ρc]; field_simp; ring
    linarith
  have hh:originalTrap (by omega) R μ c ρc=1 := by
    rw [(original_probability_laws hb R hR μ c hρ).2.2.1,hu,one_pow]
  let ν:=densityWalkerLaw b μ ρc
  haveI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (μ.prod (actualWalkerLaw b _ _)))
  apply (ae_iff_measure_eq (mixedWalkFinite_measurable (by omega) R hR c).nullMeasurableSet).mpr
  rw [measure_univ]
  exact (ENNReal.toReal_eq_one_iff _).mp hh

theorem original_endpoint_zero_density (hb : 2≤b) (R : σ→LocalRoute b k)
    (hR:∀ x A,Measurable (fun s=>(R s).terminal x A)) (μ : Measure σ) [IsProbabilityMeasure μ]
    (c : WalkConvention) :
    ∀ᵐ q ∂densityWalkerLaw b μ 0,q∈mixedWalkEscape (by omega) R c := by
  have hh:originalEscape (by omega) R μ c 0=1 := by
    rw [(original_probability_laws hb R hR μ c (show (0:ℝ)∈Icc 0 1 by norm_num)).2.1]
    simp [original_root_at_one (original_D_ge_two b k hb),zero_pow (Nat.ne_of_gt (VacancyMachine.initialCount_pos b k))]
  let ν:=densityWalkerLaw b μ 0
  haveI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (μ.prod (actualWalkerLaw b _ _)))
  apply (ae_iff_measure_eq (mixedWalkEscape_measurable (by omega) R hR c).nullMeasurableSet).mpr
  rw [measure_univ]
  exact (ENNReal.toReal_eq_one_iff _).mp hh

theorem original_endpoint_full_density (hb : 2≤b) (R : σ→LocalRoute b k)
    (hR:∀ x A,Measurable (fun s=>(R s).terminal x A)) (μ : Measure σ) [IsProbabilityMeasure μ]
    (c : WalkConvention) :
    ∀ᵐ q ∂densityWalkerLaw b μ 1,q∈mixedWalkRangeSize (by omega) R c 0 := by
  let C:=VacancyMachine.initialCount b k
  have hC:0<(C:ℝ):=by exact_mod_cast VacancyMachine.initialCount_pos b k
  have hh:originalRangeMass (by omega) R μ c 1 0=1 := by
    rw [(original_probability_laws hb R hR μ c (show (1:ℝ)∈Icc 0 1 by norm_num)).2.2.2 0]
    simp only [mul_zero,add_zero,Nat.choose_zero_right,Nat.cast_one,pow_zero,mul_one,one_pow]
    exact div_self hC.ne'
  let ν:=densityWalkerLaw b μ 1
  haveI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (μ.prod (actualWalkerLaw b _ _)))
  apply (ae_iff_measure_eq (mixedWalkRangeSize_measurable (by omega) R hR c 0).nullMeasurableSet).mpr
  rw [measure_univ]
  exact (ENNReal.toReal_eq_one_iff _).mp hh

#print axioms original_total_series
#print axioms original_critical_trapping
#print axioms original_endpoint_zero_density
#print axioms original_endpoint_full_density
end PushyBethe
