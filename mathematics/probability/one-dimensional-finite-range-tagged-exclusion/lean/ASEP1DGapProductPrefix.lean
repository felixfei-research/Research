import ASEP1DActualRankMartingale
import Mathlib.Probability.Independence.InfinitePi
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
def geometricPalmMeasure (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1):Measure ℕ:=
  Measure.map (fun η=>rightGapSequence η 0) (palmMeasure ρ hρ hρ1)
instance geometricPalmMeasure_probability (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1):IsProbabilityMeasure (geometricPalmMeasure ρ hρ hρ1):=by
  unfold geometricPalmMeasure
  exact Measure.isProbabilityMeasure_map ((measurable_pi_apply 0).comp rightGapSequence_measurable).aemeasurable
theorem geometricPalmMeasure_atom (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (r:ℕ):
    geometricPalmMeasure ρ hρ hρ1 {r}=ENNReal.ofReal (ρ*(1-ρ)^r):=by
  unfold geometricPalmMeasure
  have hπ:Measurable (fun f:ℕ→ℕ=>f 0):=measurable_pi_apply 0
  have hm:Measurable (fun η=>rightGapSequence η 0):=hπ.comp rightGapSequence_measurable
  rw [Measure.map_apply hm (measurableSet_singleton _)]
  have H:=actualTwoSidedGapPrefixLaw ρ hρ hρ1 (fun _=>r) (fun _=>0) 1 0
  have he:{η|(∀i<1,rightGapSequence η i=r) ∧ (∀i<0,leftGapSequence η i=0)}=
    (fun η=>rightGapSequence η 0)⁻¹'{r}:=by
    ext η
    simp only [Set.mem_setOf_eq,Set.mem_preimage,Set.mem_singleton_iff]
    constructor
    · intro H;exact H.1 0 (by norm_num)
    · intro h
      refine ⟨fun i hi=>?_,fun i hi=>by omega⟩
      have hi':i=0:=by omega
      simpa only [hi'] using h
  rw [←he]
  simpa using H
def gapPair (η:ℤ→Bool):Sum ℕ ℕ→ℕ:=Sum.elim (rightGapSequence η) (leftGapSequence η)
theorem gapPair_measurable:Measurable gapPair:=by
  apply measurable_pi_iff.mpr
  intro i;cases i with
  | inl i=>exact (measurable_pi_apply i).comp rightGapSequence_measurable
  | inr i=>exact (measurable_pi_apply i).comp leftGapSequence_measurable
def gapPrefixEmbedding (m n:ℕ):Sum (Fin m) (Fin n) ↪ Sum ℕ ℕ where
  toFun:=Sum.map Fin.val Fin.val
  inj':=by intro a b;cases a <;> cases b <;> simp [Sum.map,Fin.ext_iff]
def gapPrefixProjection (m n:ℕ) (g:Sum ℕ ℕ→ℕ):Sum (Fin m) (Fin n)→ℕ:=fun i=>g (gapPrefixEmbedding m n i)
theorem gapPrefixProjection_measurable (m n:ℕ):Measurable (gapPrefixProjection m n):=
  measurable_pi_lambda _ fun _=>measurable_pi_apply _
theorem ofReal_prod_nonnegative {ι:Type*} (s:Finset ι) (f:ι→ℝ) (h:∀i∈s,0≤f i):
    ENNReal.ofReal (∏i∈s,f i)=∏i∈s,ENNReal.ofReal (f i):=by
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert i s hi ih=>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,ENNReal.ofReal_mul (h i (Finset.mem_insert_self _ _)),ih (fun j hj=>h j (Finset.mem_insert_of_mem hj))]
theorem gapPair_prefix_product (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (m n:ℕ):
    Measure.map (fun η=>gapPrefixProjection m n (gapPair η)) (palmMeasure ρ hρ hρ1)=
      Measure.pi (fun _ : Sum (Fin m) (Fin n)=>geometricPalmMeasure ρ hρ hρ1):=by
  apply Measure.ext_of_singleton
  intro x
  have hm:Measurable (fun η=>gapPrefixProjection m n (gapPair η)):=(gapPrefixProjection_measurable m n).comp gapPair_measurable
  rw [Measure.map_apply hm (measurableSet_singleton _)]
  let g:ℕ→ℕ:=fun i=>if hi:i<m then x (.inl ⟨i,hi⟩) else 0
  let h:ℕ→ℕ:=fun i=>if hi:i<n then x (.inr ⟨i,hi⟩) else 0
  have he:(fun η=>gapPrefixProjection m n (gapPair η))⁻¹'{x}=
    {η|(∀i<m,rightGapSequence η i=g i)∧(∀i<n,leftGapSequence η i=h i)}:=by
    ext η
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_setOf_eq]
    constructor
    · intro H
      refine ⟨fun i hi=>?_,fun i hi=>?_⟩
      · have HH:=congrFun H (Sum.inl (⟨i,hi⟩:Fin m));simpa [gapPrefixProjection,gapPrefixEmbedding,gapPair,g,hi] using HH
      · have HH:=congrFun H (Sum.inr (⟨i,hi⟩:Fin n));simpa [gapPrefixProjection,gapPrefixEmbedding,gapPair,h,hi] using HH
    · rintro ⟨H1,H2⟩
      funext i
      cases i with
      | inl i=>simpa [gapPrefixProjection,gapPrefixEmbedding,gapPair,g,i.2] using H1 i i.2
      | inr i=>simpa [gapPrefixProjection,gapPrefixEmbedding,gapPair,h,i.2] using H2 i i.2
  rw [he,actualTwoSidedGapPrefixLaw ρ hρ hρ1 g h m n]
  have hx:{x}=Set.univ.pi (fun i=>{x i}):=by
    ext y;simp only [Set.mem_singleton_iff,Set.mem_pi,Set.mem_univ,true_implies];exact funext_iff
  rw [hx,Measure.pi_pi,Fintype.prod_sum_type,ENNReal.ofReal_mul (Finset.prod_nonneg fun i _=>mul_nonneg hρ.le (pow_nonneg (by linarith) _)),
    ofReal_prod_nonnegative _ _ (fun i _=>mul_nonneg hρ.le (pow_nonneg (by linarith) _)),
    ofReal_prod_nonnegative _ _ (fun i _=>mul_nonneg hρ.le (pow_nonneg (by linarith) _))]
  simp_rw [geometricPalmMeasure_atom]
  have hg':(∏i∈Finset.range m,ENNReal.ofReal (ρ*(1-ρ)^(g i)))=
    ∏i:Fin m,ENNReal.ofReal (ρ*(1-ρ)^(x (Sum.inl i))):=by
    rw [←Fin.prod_univ_eq_prod_range (fun i=>ENNReal.ofReal (ρ*(1-ρ)^(g i)))]
    apply Finset.prod_congr rfl;intro i _;simp [g,i.2]
  have hh':(∏i∈Finset.range n,ENNReal.ofReal (ρ*(1-ρ)^(h i)))=
    ∏i:Fin n,ENNReal.ofReal (ρ*(1-ρ)^(x (Sum.inr i))):=by
    rw [←Fin.prod_univ_eq_prod_range (fun i=>ENNReal.ofReal (ρ*(1-ρ)^(h i)))]
    apply Finset.prod_congr rfl;intro i _;simp [h,i.2]
  rw [hg',hh']
#print axioms geometricPalmMeasure_atom
#print axioms gapPair_measurable
#print axioms gapPrefixProjection_measurable
#print axioms ofReal_prod_nonnegative
#print axioms gapPair_prefix_product
end
end ASEP1D
