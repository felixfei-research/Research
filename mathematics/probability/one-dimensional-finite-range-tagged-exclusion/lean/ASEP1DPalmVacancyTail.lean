import ASEP1DFinitePalmMarginal
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
theorem finiteVacancyMass (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ):
    palmMeasure ρ hρ hρ1 {η|∀x∈S,η x=false}=ENNReal.ofReal ((1-ρ)^S.card):=by
  rw [show {η:ℤ→Bool|∀x∈S,η x=false}=finiteRestriction S ⁻¹' {fun _=>false} from by
    ext η;simp only [Set.mem_setOf_eq,Set.mem_preimage,Set.mem_singleton_iff]
    constructor
    · intro h;funext x;exact h x x.2
    · intro h x hx;exact congrFun h ⟨x,hx⟩]
  rw [←Measure.map_apply (finiteRestriction_measurable S) (measurableSet_singleton _),finiteMarginal]
  simp [actualBernoulliProductWeight,actualBulkBernoulliWeight]
def rightBlock (k:ℤ) (n:ℕ):Finset ℤ:=(Finset.range n).map ⟨fun j:ℕ=>k+(j:ℤ),by intro a b h;change k+(a:ℤ)=k+(b:ℤ) at h;omega⟩
def leftBlock (k:ℤ) (n:ℕ):Finset ℤ:=(Finset.range n).map ⟨fun j:ℕ=>k-(j:ℤ),by intro a b h;change k-(a:ℤ)=k-(b:ℤ) at h;omega⟩
theorem rightVacancyTailZero (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (k:ℤ):
    palmMeasure ρ hρ hρ1 {η|∀x≥k,η x=false}=0:=by
  apply le_antisymm _ bot_le
  have hl:Tendsto (fun n:ℕ=>ENNReal.ofReal ((1-ρ)^n)) atTop (𝓝 0):=by
    simpa using ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith:0≤1-ρ) (by linarith:1-ρ<1))
  apply ge_of_tendsto hl
  apply Eventually.of_forall
  intro n
  rw [←show (rightBlock k n).card=n by simp [rightBlock],←finiteVacancyMass ρ hρ hρ1]
  apply measure_mono
  intro η h x hx
  obtain ⟨j,hj,rfl⟩:=Finset.mem_map.mp hx
  exact h _ (by change k≤k+(j:ℤ);omega)
theorem leftVacancyTailZero (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (k:ℤ):
    palmMeasure ρ hρ hρ1 {η|∀x≤k,η x=false}=0:=by
  apply le_antisymm _ bot_le
  have hl:Tendsto (fun n:ℕ=>ENNReal.ofReal ((1-ρ)^n)) atTop (𝓝 0):=by
    simpa using ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith:0≤1-ρ) (by linarith:1-ρ<1))
  apply ge_of_tendsto hl
  apply Eventually.of_forall
  intro n
  rw [←show (leftBlock k n).card=n by simp [leftBlock],←finiteVacancyMass ρ hρ hρ1]
  apply measure_mono
  intro η h x hx
  obtain ⟨j,hj,rfl⟩:=Finset.mem_map.mp hx
  exact h _ (by change k-(j:ℤ)≤k;omega)
#print axioms finiteVacancyMass
#print axioms rightVacancyTailZero
#print axioms leftVacancyTailZero
end
end ASEP1D
