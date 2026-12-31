import KlingerOriginalConstants
noncomputable section
open Set MeasureTheory Classical Filter Asymptotics
open scoped BigOperators ENNReal NNReal Topology
namespace PushyBethe
variable {b k : ℕ} {σ : Type*} [MeasurableSpace σ]

def densityWalkerLaw (b : ℕ) (μ : Measure σ) (ρ : ℝ) : Measure (σ×(SiteField×WalkerField b)) :=
  μ.prod (actualWalkerLaw b (vacancyAtDensity ρ) (vacancyAtDensity_le ρ))
def originalEscape (hb : 0<b) (R : σ→LocalRoute b k) (μ : Measure σ) (c : WalkConvention) (ρ : ℝ) : ℝ :=
  (densityWalkerLaw b μ ρ (mixedWalkEscape hb R c)).toReal
def originalTrap (hb : 0<b) (R : σ→LocalRoute b k) (μ : Measure σ) (c : WalkConvention) (ρ : ℝ) : ℝ :=
  (densityWalkerLaw b μ ρ (mixedWalkFinite hb R c)).toReal
def originalRangeMass (hb : 0<b) (R : σ→LocalRoute b k) (μ : Measure σ) (c : WalkConvention) (ρ : ℝ) (m : ℕ) : ℝ :=
  (densityWalkerLaw b μ ρ (mixedWalkRangeSize hb R c m)).toReal

theorem original_probability_laws (hb : 2≤b) (R : σ→LocalRoute b k)
    (hR:∀ x A,Measurable (fun s=>(R s).terminal x A)) (μ : Measure σ) [IsProbabilityMeasure μ]
    (c : WalkConvention) {ρ : ℝ} (hρ:ρ∈Icc 0 1) :
    let D:=b^(k+1)
    let C:=VacancyMachine.initialCount b k
    let u:=leastVacancyRoot D (1-ρ)
    IsLeast {v∈Icc (0:ℝ) 1 | v=ρ+(1-ρ)*v^D} u ∧
    originalEscape (by omega) R μ c ρ=1-u^C ∧
    originalTrap (by omega) R μ c ρ=u^C ∧
    ∀ m,originalRangeMass (by omega) R μ c ρ m =
      (C:ℝ)/(C+D*m:ℕ)*((C+D*m).choose m:ℝ)*(1-ρ)^m*ρ^(C+(D-1)*m) := by
  let D:=b^(k+1)
  let C:=VacancyMachine.initialCount b k
  have hp:(1-ρ:ℝ)∈Icc 0 1:=⟨by linarith [hρ.2],by linarith [hρ.1]⟩
  have hr:=vacancy_least_root_actual (original_D_ge_two b k hb) hp
  have he : vacancyRootSet D (1-ρ)={v∈Icc (0:ℝ) 1 | v=ρ+(1-ρ)*v^D} := by
    ext v; simp only [vacancyRootSet,mem_setOf_eq]; rw [show (1:ℝ)-(1-ρ)=ρ by ring]
  change IsLeast _ (leastVacancyRoot D (1-ρ)) ∧ _
  rw [←he]
  refine ⟨hr,?_⟩
  have hh:=mixedWalk_probabilities hb R hR μ c (vacancyAtDensity ρ) (vacancyAtDensity_le ρ)
  change originalEscape (by omega) R μ c ρ=1-(leastVacancyRoot D (vacancyAtDensity ρ))^C ∧
    originalTrap (by omega) R μ c ρ=(leastVacancyRoot D (vacancyAtDensity ρ))^C ∧
    ∀ m,originalRangeMass (by omega) R μ c ρ m=rangeMass D C m (vacancyAtDensity ρ) at hh
  rw [vacancyAtDensity_exact hρ] at hh
  refine ⟨hh.1,hh.2.1,?_⟩
  intro m
  rw [hh.2.2 m,rangeMass,show (1:ℝ)-(1-ρ)=ρ by ring]

theorem original_escape_threshold (hb : 2≤b) (R : σ→LocalRoute b k)
    (hR:∀ x A,Measurable (fun s=>(R s).terminal x A)) (μ : Measure σ) [IsProbabilityMeasure μ]
    (c : WalkConvention) {ρ : ℝ} (hρ:ρ∈Icc 0 1) :
    0<originalEscape (by omega) R μ c ρ ↔ ρ<1-1/((b^(k+1):ℕ):ℝ) := by
  let D:=b^(k+1)
  have hd0:0<(D:ℝ):=by exact_mod_cast (show 0<D from (by have h:=original_D_ge_two b k hb; omega))
  rw [(original_probability_laws hb R hR μ c hρ).2.1]
  change 0<pushyEscapeMass D (VacancyMachine.initialCount b k) (1-ρ) ↔ _
  rw [pushy_scalar_escape_positive_iff (original_D_ge_two b k hb) (VacancyMachine.initialCount_pos b k)
    (show (1-ρ:ℝ)∈Icc 0 1 from ⟨by linarith [hρ.2],by linarith [hρ.1]⟩)]
  change 1<(D:ℝ)*(1-ρ) ↔ ρ<1-1/(D:ℝ)
  constructor
  · intro h
    have hh:1/(D:ℝ)<1-ρ := (div_lt_iff₀ hd0).mpr (by nlinarith only [h])
    linarith
  · intro h
    have hh:1/(D:ℝ)<1-ρ := by linarith
    have hhh:1<(1-ρ)*(D:ℝ) := (div_lt_iff₀ hd0).mp hh
    nlinarith only [hhh]

theorem original_actual_critical_slope (hb : 2≤b) (R : σ→LocalRoute b k)
    (hR:∀ x A,Measurable (fun s=>(R s).terminal x A)) (μ : Measure σ) [IsProbabilityMeasure μ]
    (c : WalkConvention) :
    let D:=b^(k+1)
    let ρc:ℝ:=1-1/(D:ℝ)
    ∃ K : ℝ,0≤K ∧ ∀ ρ∈Icc (0:ℝ) 1,ρ<ρc →
      |originalEscape (by omega) R μ c ρ-2*((b:ℝ)+1)*(D:ℝ)/((b:ℝ)-1)*(ρc-ρ)|
        ≤K*(ρc-ρ)^2 := by
  let D:=b^(k+1)
  have hd0:0<(D:ℝ):=by exact_mod_cast (show 0<D from (by have h:=original_D_ge_two b k hb; omega))
  obtain ⟨K,hK,h⟩:=original_critical_slope b k hb
  refine ⟨K,hK,?_⟩
  intro ρ hρ hlt
  have hp:(1-ρ:ℝ)∈Icc 0 1:=⟨by linarith [hρ.2],by linarith [hρ.1]⟩
  have hlt' : 1<(D:ℝ)*(1-ρ) := by
    change ρ<1-1/(D:ℝ) at hlt
    have hh:1/(D:ℝ)<1-ρ := by linarith
    exact (div_lt_iff₀ hd0).mp hh |>.trans_eq (mul_comm _ _)
  have hh:=h (1-ρ) hp hlt'
  rw [(original_probability_laws hb R hR μ c hρ).2.1]
  simpa only [pushyEscapeMass,show (1:ℝ)-(1-ρ)=ρ by ring] using hh

theorem original_actual_dilute (hb : 2≤b) (R : σ→LocalRoute b k)
    (hR:∀ x A,Measurable (fun s=>(R s).terminal x A)) (μ : Measure σ) [IsProbabilityMeasure μ]
    (c : WalkConvention) :
    Tendsto (fun ρ=>originalTrap (by omega) R μ c ρ/ρ^(VacancyMachine.initialCount b k)) (𝓝[>] 0) (𝓝 1) := by
  have hh:=vacancy_dilute_trapping_tendsto (original_D_ge_two b k hb) (VacancyMachine.initialCount b k)
  apply hh.congr'
  have h1 : ∀ᶠ ρ : ℝ in 𝓝[>] 0,0<ρ := eventually_mem_nhdsWithin
  have h2 : ∀ᶠ ρ : ℝ in 𝓝[>] 0,ρ<1 := (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds
  filter_upwards [h1,h2] with ρ hp hq
  rw [(original_probability_laws hb R hR μ c ⟨hp.le,hq.le⟩).2.2.1]

#print axioms original_probability_laws
#print axioms original_escape_threshold
#print axioms original_actual_critical_slope
#print axioms original_actual_dilute
end PushyBethe
