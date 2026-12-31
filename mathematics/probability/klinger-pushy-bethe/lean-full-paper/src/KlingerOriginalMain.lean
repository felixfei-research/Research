import KlingerEndpointPaths
noncomputable section
open Set MeasureTheory Classical Filter Asymptotics
open scoped BigOperators ENNReal NNReal Topology
namespace PushyBethe
variable {k : ℕ} {σ : Type*} [MeasurableSpace σ]

/-- Exact original physical Bethe-tree theorem. Route seeds are sampled
independently of the physical Bernoulli field and walker choices via the product
law; every measurable family of admissible vertex-local rules is allowed.
The degree is z and the regular descendant branching number is z-1. -/
theorem original_klinger_pushy_bethe_full (z : ℕ) (hz:3≤z)
    (R : σ→LocalRoute (z-1) k) (hR:∀ x A,Measurable (fun s=>(R s).terminal x A))
    (μ : Measure σ) [IsProbabilityMeasure μ] :
    let b:=z-1
    let D:=b^(k+1)
    let C:=VacancyMachine.initialCount b k
    let ρc:ℝ:=1-1/(D:ℝ)
    (C:ℝ)=(z:ℝ)*((D:ℝ)-1)/((b:ℝ)-1) ∧
    ∀ c : WalkConvention,
      (∀ ρ∈Icc (0:ℝ) 1,
        let u:=leastVacancyRoot D (1-ρ)
        IsLeast {v∈Icc (0:ℝ) 1 | v=ρ+(1-ρ)*v^D} u ∧
        originalEscape (by omega) R μ c ρ=1-u^C ∧
        (0<originalEscape (by omega) R μ c ρ ↔ ρ<ρc) ∧
        originalTrap (by omega) R μ c ρ=u^C ∧
        (∑' m,originalRangeMass (by omega) R μ c ρ m)=u^C ∧
        ∀ m,originalRangeMass (by omega) R μ c ρ m=
           (C:ℝ)/(C+D*m:ℕ)*((C+D*m).choose m:ℝ)*(1-ρ)^m*ρ^(C+(D-1)*m)) ∧
      (∀ ρ∈Ioo (0:ℝ) 1,
        ((fun m=>originalRangeMass (by omega) R μ c ρ m) ~[atTop]
          (fun m=>originalAmplitude D C ρ/((m:ℝ)*Real.sqrt (m:ℝ))*originalRate D ρ^m)) ∧
        originalRate D ρ≤1 ∧ (originalRate D ρ=1↔ρ=ρc) ∧
        (∀ m,originalTrap (by omega) R μ c ρ>0 ∧
          originalConditionalMass (by omega) R μ c ρ m=
            originalRangeMass (by omega) R μ c ρ m/(leastVacancyRoot D (1-ρ))^C) ∧
        ((fun m=>originalConditionalMass (by omega) R μ c ρ m) ~[atTop]
          (fun m=>(originalAmplitude D C ρ/((m:ℝ)*Real.sqrt (m:ℝ))*originalRate D ρ^m)/
            (leastVacancyRoot D (1-ρ))^C))) ∧
      (∃ K : ℝ,0≤K ∧ ∀ ρ∈Icc (0:ℝ) 1,ρ<ρc →
        |originalEscape (by omega) R μ c ρ-2*(z:ℝ)*(D:ℝ)/((b:ℝ)-1)*(ρc-ρ)|≤K*(ρc-ρ)^2) ∧
      Tendsto (fun ρ=>originalTrap (by omega) R μ c ρ/ρ^C) (𝓝[>] 0) (𝓝 1) ∧
      (∀ᵐ q ∂densityWalkerLaw b μ ρc,q∈mixedWalkFinite (by omega) R c) ∧
      (∀ᵐ q ∂densityWalkerLaw b μ 0,q∈mixedWalkEscape (by omega) R c) ∧
      (∀ᵐ q ∂densityWalkerLaw b μ 1,∀ n,actualWalker (by omega) (R q.1) c n q.2=[]) := by
  let b:=z-1
  have hb:2≤b:=by dsimp [b]; omega
  have hz':(b:ℝ)+1=z := by
    have he:b+1=z:=by dsimp [b]; omega
    exact_mod_cast he
  refine ⟨?_,fun c=>?_⟩
  · rw [←hz']
    have h:=original_C_geometric b k hb
    change _ = _
    rw [h]
    ring
  · refine ⟨?_,?_,?_,original_actual_dilute hb R hR μ c,
      original_critical_trapping hb R hR μ c,original_endpoint_zero_density hb R hR μ c,
      original_endpoint_stays_root hb R hR μ c⟩
    · intro ρ hρ
      obtain ⟨h1,h2,h3,h4⟩:=original_probability_laws hb R hR μ c hρ
      exact ⟨h1,h2,original_escape_threshold hb R hR μ c hρ,h3,original_total_series hb R hR μ c hρ,h4⟩
    · intro ρ hρ
      have hp:ρ∈Icc 0 1:=⟨hρ.1.le,hρ.2.le⟩
      obtain ⟨hr1,hr2⟩:=original_rate_critical b k hb hp
      exact ⟨original_actual_tail hb R hR μ c hp,hr1,hr2,original_conditional_mass hb R hR μ c hρ,
        original_conditional_tail hb R hR μ c hρ⟩
    · rw [←hz']
      exact original_actual_critical_slope hb R hR μ c

#print axioms original_klinger_pushy_bethe_full
end PushyBethe
