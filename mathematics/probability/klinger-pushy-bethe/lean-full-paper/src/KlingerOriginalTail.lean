import KlingerOriginalLaws
noncomputable section
open Set MeasureTheory Classical Filter Asymptotics
open scoped BigOperators ENNReal NNReal Topology
namespace PushyBethe
variable {b k : ℕ} {σ : Type*} [MeasurableSpace σ]

def originalAmplitude (D C : ℕ) (ρ : ℝ) : ℝ :=
  (C:ℝ)/D*Real.sqrt ((D:ℝ)/(2*Real.pi*((D:ℝ)-1)))*((D:ℝ)*ρ/((D:ℝ)-1))^C
def originalRate (D : ℕ) (ρ : ℝ) : ℝ :=
  (D:ℝ)^D/((D:ℝ)-1)^(D-1)*(1-ρ)*ρ^(D-1)

theorem original_actual_tail (hb : 2≤b) (R : σ→LocalRoute b k)
    (hR:∀ x A,Measurable (fun s=>(R s).terminal x A)) (μ : Measure σ) [IsProbabilityMeasure μ]
    (c : WalkConvention) {ρ : ℝ} (hρ:ρ∈Icc 0 1) :
    let D:=b^(k+1)
    let C:=VacancyMachine.initialCount b k
    (fun m=>originalRangeMass (by omega) R μ c ρ m) ~[atTop]
        (fun m=>originalAmplitude D C ρ / ((m:ℝ)*Real.sqrt (m:ℝ)) * originalRate D ρ^m) := by
  let D:=b^(k+1)
  let C:=VacancyMachine.initialCount b k
  have h := rangeMass_stirling D C (original_D_ge_two b k hb) (1-ρ)
  have he : (fun m=>rangeMass D C m (1-ρ))=fun m=>originalRangeMass (by omega) R μ c ρ m := by
    funext m
    rw [(original_probability_laws hb R hR μ c hρ).2.2.2 m,rangeMass,show (1:ℝ)-(1-ρ)=ρ by ring]
  rw [he] at h
  simpa only [rangeAmplitude,rangeRate,binomialCoefficient,binomialBase,originalAmplitude,originalRate,show (1:ℝ)-(1-ρ)=ρ by ring] using h

theorem original_rate_critical (b k : ℕ) (hb:2≤b) {ρ : ℝ} (hρ:ρ∈Icc 0 1) :
    let D:=b^(k+1)
    originalRate D ρ≤1 ∧ (originalRate D ρ=1 ↔ ρ=1-1/(D:ℝ)) := by
  let D:=b^(k+1)
  have hp:(1-ρ:ℝ)∈Icc 0 1:=⟨by linarith [hρ.2],by linarith [hρ.1]⟩
  have h:=rangeRate_le_one_unique D (original_D_ge_two b k hb) (1-ρ) hp
  have he : rangeRate D (1-ρ)=originalRate D ρ := by simp [rangeRate,binomialBase,originalRate]
  rw [he] at h
  refine ⟨h.1,?_⟩
  rw [h.2]
  constructor <;> intro hh <;> linarith

def originalConditionalMass (hb : 0<b) (R : σ→LocalRoute b k) (μ : Measure σ) (c : WalkConvention) (ρ : ℝ) (m : ℕ) : ℝ :=
  (densityWalkerLaw b μ ρ (mixedWalkRangeSize hb R c m ∩ mixedWalkFinite hb R c)).toReal /
  originalTrap hb R μ c ρ

theorem original_conditional_mass (hb : 2≤b) (R : σ→LocalRoute b k)
    (hR:∀ x A,Measurable (fun s=>(R s).terminal x A)) (μ : Measure σ) [IsProbabilityMeasure μ]
    (c : WalkConvention) {ρ : ℝ} (hρ:ρ∈Ioo 0 1) (m : ℕ) :
    let D:=b^(k+1)
    let C:=VacancyMachine.initialCount b k
    originalTrap (by omega) R μ c ρ>0 ∧
    originalConditionalMass (by omega) R μ c ρ m =
      originalRangeMass (by omega) R μ c ρ m/(leastVacancyRoot D (1-ρ))^C := by
  let D:=b^(k+1)
  let C:=VacancyMachine.initialCount b k
  have hp:(1-ρ:ℝ)∈Icc 0 1:=⟨by linarith [hρ.2],by linarith [hρ.1]⟩
  have hpos:=original_root_pos (original_D_ge_two b k hb) hp (by linarith [hρ.1])
  have he : mixedWalkRangeSize (by omega : 0<b) R c m⊆mixedWalkFinite (by omega : 0<b) R c := by
    rintro ⟨s,q⟩ ⟨S,hS,he⟩
    change (actualRange (by omega : 0<b) (R s) c q).Finite
    exact he.symm ▸ Finset.finite_toSet S
  have ht := (original_probability_laws hb R hR μ c ⟨hρ.1.le,hρ.2.le⟩).2.2.1
  refine ⟨by rw [ht]; positivity,?_⟩
  rw [originalConditionalMass,inter_eq_left.mpr he,ht]
  rfl

theorem original_conditional_tail (hb : 2≤b) (R : σ→LocalRoute b k)
    (hR:∀ x A,Measurable (fun s=>(R s).terminal x A)) (μ : Measure σ) [IsProbabilityMeasure μ]
    (c : WalkConvention) {ρ : ℝ} (hρ:ρ∈Ioo 0 1) :
    let D:=b^(k+1)
    let C:=VacancyMachine.initialCount b k
    (fun m=>originalConditionalMass (by omega) R μ c ρ m) ~[atTop]
      (fun m=> (originalAmplitude D C ρ / ((m:ℝ)*Real.sqrt (m:ℝ)) * originalRate D ρ^m)/
        (leastVacancyRoot D (1-ρ))^C) := by
  let D:=b^(k+1)
  let C:=VacancyMachine.initialCount b k
  have hh:=(original_actual_tail hb R hR μ c ⟨hρ.1.le,hρ.2.le⟩).div
    (IsEquivalent.refl : (fun _ : ℕ=>(leastVacancyRoot D (1-ρ))^C) ~[atTop] (fun _=>(leastVacancyRoot D (1-ρ))^C))
  have he : (fun m=>originalConditionalMass (by omega) R μ c ρ m)=
      (fun m=>originalRangeMass (by omega) R μ c ρ m/(leastVacancyRoot D (1-ρ))^C) := by
    funext m; exact (original_conditional_mass hb R hR μ c hρ m).2
  rw [he]
  exact hh

#print axioms original_actual_tail
#print axioms original_rate_critical
#print axioms original_conditional_mass
#print axioms original_conditional_tail
end PushyBethe
