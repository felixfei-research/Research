import ASEP1DLinePermutationDual
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 350000
def lineBernoulli (ρ:ℝ):Measure Bool:=ENNReal.ofReal ρ • Measure.dirac true+ENNReal.ofReal (1-ρ) • Measure.dirac false
theorem lineBernoulli_probability (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1):IsProbabilityMeasure (lineBernoulli ρ):=by
  constructor
  simp only [lineBernoulli,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply_of_mem (mem_univ _),smul_eq_mul,mul_one]
  rw [←ENNReal.ofReal_add hρ.le (by linarith:0≤1-ρ)]
  simp
theorem lineBernoulli_singleton (ρ:ℝ) (b:Bool):lineBernoulli ρ {b}=ENNReal.ofReal (actualBulkBernoulliWeight ρ b):=by
  cases b <;> simp [lineBernoulli,actualBulkBernoulliWeight,Measure.dirac_apply]
def linePalmProduct (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1):Measure (ℤ→Bool):=by
  letI:∀ i:ℤ,IsProbabilityMeasure ((fun _:ℤ=>lineBernoulli ρ) i):=fun _=>lineBernoulli_probability ρ hρ hρ1
  exact Measure.infinitePi (fun _:ℤ=>lineBernoulli ρ) (hμ:=fun _=>lineBernoulli_probability ρ hρ hρ1)
theorem linePalm_infinitePi (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1):
    palmMeasure ρ hρ hρ1=linePalmProduct ρ hρ hρ1:=by
  letI:∀ i:ℤ,IsProbabilityMeasure ((fun _:ℤ=>lineBernoulli ρ) i):=fun _=>lineBernoulli_probability ρ hρ hρ1
  let ν:Measure (ℤ→Bool):=linePalmProduct ρ hρ hρ1
  apply lineCylinderProbabilityExt (palmMeasure ρ hρ hρ1) ν
  intro A hA
  obtain ⟨V,hV⟩:=hA
  rw [lineCylinderSet_preimage A V hV,←Measure.map_apply (finiteRestriction_measurable V) MeasurableSet.of_discrete,←Measure.map_apply (finiteRestriction_measurable V) MeasurableSet.of_discrete]
  have hEq:Measure.map (finiteRestriction V) (palmMeasure ρ hρ hρ1)=Measure.map (finiteRestriction V) ν:=by
    apply Measure.ext_of_singleton
    intro b
    rw [finiteMarginal]
    change _=Measure.map V.restrict ν {b}
    rw [show Measure.map V.restrict ν=Measure.pi (fun _:V=>lineBernoulli ρ) from Measure.infinitePi_map_restrict (fun _:ℤ=>lineBernoulli ρ) (hμ:=fun _=>lineBernoulli_probability ρ hρ hρ1)]
    letI:IsProbabilityMeasure (lineBernoulli ρ):=lineBernoulli_probability ρ hρ hρ1
    letI:∀ _:V,SigmaFinite (lineBernoulli ρ):=fun _=>inferInstance
    rw [show {b}=(Set.univ:Set V).pi (fun i=>{b i}) from by
      ext y;simp only [Set.mem_singleton_iff,Set.mem_pi,Set.mem_univ,true_implies];exact funext_iff,Measure.pi_pi]
    simp_rw [lineBernoulli_singleton]
    unfold actualBernoulliProductWeight
    exact ENNReal.ofReal_prod_of_nonneg (fun i _=>by cases b i <;> simp [actualBulkBernoulliWeight] <;> linarith)
  rw [hEq]
theorem linePalm_iIndepFun (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1):
    iIndepFun (fun i:ℤ=>fun η:ℤ→Bool=>η i) (palmMeasure ρ hρ hρ1):=by
  rw [linePalm_infinitePi ρ hρ hρ1]
  letI:∀ i:ℤ,IsProbabilityMeasure ((fun _:ℤ=>lineBernoulli ρ) i):=fun _=>lineBernoulli_probability ρ hρ hρ1
  unfold linePalmProduct
  exact @iIndepFun_infinitePi ℤ (fun _=>Bool) (fun _=>inferInstance) (fun _=>Bool) (fun _=>inferInstance) (fun _=>lineBernoulli ρ) (fun _=>lineBernoulli_probability ρ hρ hρ1) (fun _=>id) (fun _=>measurable_id)
#print axioms lineBernoulli_probability
#print axioms lineBernoulli_singleton
#print axioms linePalm_infinitePi
#print axioms linePalm_iIndepFun
end
end ASEP1D
