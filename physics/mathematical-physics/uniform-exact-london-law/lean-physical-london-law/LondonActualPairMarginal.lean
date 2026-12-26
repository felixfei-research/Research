import LondonActualPairIntegralFactor
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*} [Fintype S] [DecidableEq S]

lemma actual_london_integrable_bounded_multiplier {X:Type*}[MeasurableSpace X]
    {ν:Measure X}(f T:X→ℝ)(hf:Integrable f ν)(hT:Measurable T){C:ℝ}(hC:0≤C)
    (hB:∀x,|T x|≤C):Integrable (fun x=>T x*f x) ν:=by
  apply (hf.norm.const_mul C).mono' (hT.aestronglyMeasurable.mul hf.1)
  apply Eventually.of_forall
  intro x
  change ‖T x*f x‖≤C*‖f x‖
  rw [norm_mul,Real.norm_eq_abs (T x)]
  exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)

def londonPairMarginalTest (ψ:E→E→ℝ)(i j k:S)(T:E→ℝ):ℝ:=
  if k=i then ∫p:E×E,T p.1*(ψ p.1 p.2)^2 ∂μ.prod μ
  else if k=j then ∫p:E×E,T p.2*(ψ p.1 p.2)^2 ∂μ.prod μ
  else 0

include μ in
/-- Pair-product single-site marginal identity, with actual pair
probability on the two involved sites and the unchanged ground
probability on every other site. No abstract marginal assumed. -/
theorem actual_london_pair_single_site_expectation
    (φ:S→E→ℝ)(hφ:∀i,MemLp (φ i) 2 μ)(hNorm:∀i,(∫x:E,(φ i x)^2 ∂μ)=1)
    (ψ:E→E→ℝ)(hψ:MemLp (fun p:E×E=>ψ p.1 p.2) 2 (μ.prod μ))
    (i j k:S)(hij:i≠j)(T:E→ℝ)(hT:Measurable T){C:ℝ}(hC:0≤C)(hB:∀x,|T x|≤C):
    Integrable (fun x:S→E=>T (x k)*(londonPairOrbitalProduct φ ψ i j x)^2) (Measure.pi (fun _:S=>μ)) ∧
    (∫x:S→E,T (x k)*(londonPairOrbitalProduct φ ψ i j x)^2 ∂Measure.pi (fun _:S=>μ))=
      if k=i∨k=j then londonPairMarginalTest μ ψ i j k T
      else (∫p:E×E,(ψ p.1 p.2)^2 ∂μ.prod μ)*(∫x:E,T x*(φ k x)^2 ∂μ):=by
  classical
  let f:=fun l:S=>fun x:E=>(φ l x)^2
  let η:=fun x z:E=>(ψ x z)^2
  let ν:=Measure.pi (fun _:S=>μ)
  have hf:∀l,Integrable (f l) μ:=fun l=>(hφ l).integrable_sq
  have hη:Integrable (fun z:E×E=>η z.1 z.2) (μ.prod μ):=hψ.integrable_sq
  have hSq:∀x:S→E,(londonPairOrbitalProduct φ ψ i j x)^2=londonPairOrbitalProduct f η i j x:=by
    intro x; unfold londonPairOrbitalProduct f η; rw [mul_pow,←Finset.prod_pow]
  have hProd:(∏l∈(Finset.univ.erase i).erase j,∫z:E,f l z ∂μ)=1:=Finset.prod_eq_one (fun l _=>hNorm l)
  by_cases hki:k=i
  · subst k
    let η' := fun x z:E=>T x*η x z
    have hη':Integrable (fun p:E×E=>η' p.1 p.2) (μ.prod μ):=
      actual_london_integrable_bounded_multiplier _ (fun p:E×E=>T p.1) hη (hT.comp measurable_fst) hC (fun p=>hB p.1)
    have H:=actual_london_pair_integral_factor μ f hf η' hη' i j hij
    have he:(fun x:S→E=>T (x i)*(londonPairOrbitalProduct φ ψ i j x)^2)=londonPairOrbitalProduct f η' i j:=by
      funext x; rw [hSq]; unfold londonPairOrbitalProduct η'; ring
    rw [he,if_pos (Or.inl rfl)]
    refine ⟨H.1,?_⟩
    rw [H.2,hProd,mul_one]
    simp [londonPairMarginalTest,η',η]
  · by_cases hkj:k=j
    · subst k
      let η' := fun x z:E=>T z*η x z
      have hη':Integrable (fun p:E×E=>η' p.1 p.2) (μ.prod μ):=
        actual_london_integrable_bounded_multiplier _ (fun p:E×E=>T p.2) hη (hT.comp measurable_snd) hC (fun p=>hB p.2)
      have H:=actual_london_pair_integral_factor μ f hf η' hη' i j hij
      have he:(fun x:S→E=>T (x j)*(londonPairOrbitalProduct φ ψ i j x)^2)=londonPairOrbitalProduct f η' i j:=by
        funext x; rw [hSq]; unfold londonPairOrbitalProduct η'; ring
      rw [he,if_pos (Or.inr rfl)]
      refine ⟨H.1,?_⟩
      rw [H.2,hProd,mul_one]
      simp [londonPairMarginalTest,η',η,hki]
    · let f':=fun l:S=>fun x:E=>if l=k then T x*f l x else f l x
      have hf':∀l,Integrable (f' l) μ:=by
        intro l
        by_cases h:l=k
        · subst l; simpa [f'] using actual_london_integrable_bounded_multiplier (f k) T (hf k) hT hC hB
        · simpa [f',h] using hf l
      let I:Finset S:=(Finset.univ.erase i).erase j
      have hk:k∈I:=by simp [I,hki,hkj]
      have H:=actual_london_pair_integral_factor μ f' hf' η hη i j hij
      have he:(fun x:S→E=>T (x k)*(londonPairOrbitalProduct φ ψ i j x)^2)=londonPairOrbitalProduct f' η i j:=by
        funext x
        rw [hSq]
        unfold londonPairOrbitalProduct
        change T (x k)*(η (x i) (x j)*∏l∈I,f l (x l))=η (x i) (x j)*∏l∈I,f' l (x l)
        rw [←Finset.prod_erase_mul I (fun l=>f l (x l)) hk,←Finset.prod_erase_mul I (fun l=>f' l (x l)) hk]
        have hh:(∏l∈I.erase k,f' l (x l))=∏l∈I.erase k,f l (x l):=Finset.prod_congr rfl (fun l hl=>by simp [f',(Finset.mem_erase.mp hl).1])
        rw [hh]
        simp only [f',if_pos rfl]
        ring
      rw [he,if_neg (not_or.mpr ⟨hki,hkj⟩)]
      refine ⟨H.1,?_⟩
      rw [H.2]
      congr 1
      change (∏l∈I,∫z:E,f' l z ∂μ)=_
      rw [←Finset.prod_erase_mul I (fun l=>∫z:E,f' l z ∂μ) hk]
      have hh:(∏l∈I.erase k,∫z:E,f' l z ∂μ)=1:=Finset.prod_eq_one (fun l hl=>by simpa [f',f,(Finset.mem_erase.mp hl).1] using hNorm l)
      rw [hh,one_mul]
      simp [f',f]

/-- Distinct physical two-site labels have an oddness mismatch outside
any one fixed tested site. This proves exactly why all off-diagonal
terms disappear from a one-site marginal. -/
lemma actual_london_pair_mismatch_off_test (i j a b k:S)(hij:i≠j)(hab:a≠b)
    (hDiff:({i,j}:Finset S)≠{a,b}):
    ∃t:S,t≠k ∧ (((i=t∨j=t)∧a≠t∧b≠t)∨((a=t∨b=t)∧i≠t∧j≠t)):=by
  classical
  let A:Finset S:={i,j}
  let B:Finset S:={a,b}
  by_contra H
  have hErase:A.erase k=B.erase k:=by
    ext t
    by_cases ht:t=k
    · subst t; simp
    · have hh:¬(((i=t∨j=t)∧a≠t∧b≠t)∨((a=t∨b=t)∧i≠t∧j≠t)):=fun h=>H ⟨t,ht,h⟩
      simp only [A,B,Finset.mem_erase,ht,true_and,Finset.mem_insert,Finset.mem_singleton]
      tauto
  have hAc:A.card=2:=by simp [A,hij]
  have hBc:B.card=2:=by simp [B,hab]
  have hMem:k∈A↔k∈B:=by
    constructor
    · intro hk
      by_contra hb
      have h1:=Finset.card_erase_of_mem hk
      rw [hAc] at h1
      rw [hErase,Finset.erase_eq_of_notMem hb,hBc] at h1
      omega
    · intro hk
      by_contra ha
      have h1:=Finset.card_erase_of_mem hk
      rw [hBc] at h1
      rw [←hErase,Finset.erase_eq_of_notMem ha,hAc] at h1
      omega
  apply hDiff
  ext t
  by_cases ht:t=k
  · subst t; exact hMem
  · have hh:=Finset.ext_iff.mp hErase t
    simpa [A,B,Finset.mem_erase,ht] using hh

include μ in
theorem actual_london_cross_pair_single_site_vanish
    (φ:S→E→ℝ)(he:∀i x,φ i (-x)=φ i x)
    (ψ η:E→E→ℝ)(hψL:∀x z,ψ (-x) z= -ψ x z)(hψR:∀x z,ψ x (-z)= -ψ x z)
    (hηL:∀x z,η (-x) z= -η x z)(hηR:∀x z,η x (-z)= -η x z)
    (i j a b k:S)(hij:i≠j)(hab:a≠b)(hd:({i,j}:Finset S)≠{a,b})(T:E→ℝ):
    (∫x:S→E,T (x k)*londonPairOrbitalProduct φ ψ i j x*londonPairOrbitalProduct φ η a b x ∂Measure.pi (fun _:S=>μ))=0:=by
  obtain ⟨t,ht,Ht⟩:=actual_london_pair_mismatch_off_test i j a b k hij hab hd
  apply actual_london_site_odd_integral μ t
  intro x
  rw [actual_london_site_reflection_apply,if_neg (Ne.symm ht),
    actual_london_pair_reflection φ he ψ hψL hψR i j t hij,actual_london_pair_reflection φ he η hηL hηR a b t hab]
  rcases Ht with ⟨h,ha,hb⟩|⟨h,hi,hj⟩
  · rw [if_pos h,if_neg (not_or.mpr ⟨ha,hb⟩),mul_neg,neg_mul]
  · rw [if_neg (not_or.mpr ⟨hi,hj⟩),if_pos h,mul_neg]

include μ in
theorem actual_london_ground_pair_single_site_vanish
    (φ:S→E→ℝ)(he:∀i x,φ i (-x)=φ i x)
    (ψ:E→E→ℝ)(hL:∀x z,ψ (-x) z= -ψ x z)(hR:∀x z,ψ x (-z)= -ψ x z)
    (i j k:S)(hij:i≠j)(T:E→ℝ):
    (∫x:S→E,T (x k)*londonGroundProduct φ x*londonPairOrbitalProduct φ ψ i j x ∂Measure.pi (fun _:S=>μ))=0:=by
  have H:∃t:S,t≠k∧(i=t∨j=t):=by
    by_cases h:i=k
    · exact ⟨j,fun hh=>hij (h.trans hh.symm),Or.inr rfl⟩
    · exact ⟨i,h,Or.inl rfl⟩
  obtain ⟨t,ht,Ht⟩:=H
  apply actual_london_site_odd_integral μ t
  intro x
  rw [actual_london_site_reflection_apply,if_neg (Ne.symm ht),
    actual_london_ground_reflection φ he,actual_london_pair_reflection φ he ψ hL hR i j t hij,if_pos Ht,mul_neg]

#print axioms actual_london_pair_single_site_expectation
#print axioms actual_london_cross_pair_single_site_vanish
#print axioms actual_london_ground_pair_single_site_vanish
end
end LondonLower
