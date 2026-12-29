import ASEPActualPalmDirectedPreserveCLM
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualHomogeneousTruncation (f:GlobalCloudL2) (S:Finset (Finset Site)):GlobalCloudL2:=∑A∈S,lp.single 2 A (f A)

theorem actualHomogeneousTruncationSupport (n:ℕ) (g:GlobalCloudL2) (hg:∀B,B.card≠n→g B=0) (S:Finset (Finset Site)):
    ∀B∉S.filter (fun B=>B.card=n),actualHomogeneousTruncation g S B=0:=by
  intro B hB
  unfold actualHomogeneousTruncation
  have hh:(∑A∈S,lp.single 2 A (g A):GlobalCloudL2) B=∑A∈S,(lp.single 2 A (g A):GlobalCloudL2) B:=by
    change actualPalmL2CoeffEval B (∑A∈S,lp.single 2 A (g A))=_
    rw [map_sum];rfl
  rw [hh]
  apply Finset.sum_eq_zero
  intro A hA
  by_cases he:A=B
  · subst A
    rw [lp.single_apply,Pi.single_eq_same]
    exact hg B (fun h=>hB (Finset.mem_filter.mpr ⟨hA,h⟩))
  · rw [lp.single_apply,Pi.single_eq_of_ne (Ne.symm he)]

def actualFlatBulkPreserveDiscrepancy (ρ:ℝ) (n:ℕ) (v:Site) (e:Site≃Site) (f g:GlobalCloudL2):ℂ:=
  -(2*(ρ:ℂ)-1)*inner ℂ g (actualDirectedPreserveCLM v n f)-(2*(ρ:ℂ)-1)*actualOrdinaryTranslationSkewPair e f g

theorem actualFlatBulkPreserveDiscrepancyExact (ρ:ℝ) (n:ℕ) (v:Site) (hv:neighbor (0,0) v) (hv0:v≠0)
    (e:Site≃Site) (f g:GlobalCloudL2) (hf:∀B,B.card≠n→f B=0) (hg:∀B,B.card≠n→g B=0):
    actualFlatBulkPreserveDiscrepancy ρ n v e f g=
      actualHomogeneousPureBulkPair ρ v g f+(1-(ρ:ℂ))*actualOrdinaryTranslationSkewPair e f g-(ρ:ℂ)*actualOrdinaryTranslationSkewPair e f g:=by
  rw [actualFlatBulkPreservingPairKernel ρ v hv hv0 n f g hf hg]
  unfold actualFlatBulkPreserveDiscrepancy
  have he:inner ℂ g (actualDirectedPreserveCLM v n f)=actualCylinderCoefficientInner g (actualDirectedPreserveKernel v n f):=actualGlobalCloudInnerExact _ _
  rw [he];ring

theorem actualFlatBulkPreserveDiscrepancyContinuous (ρ:ℝ) (n:ℕ) (v:Site) (e:Site≃Site):
    Continuous (fun z:GlobalCloudL2×GlobalCloudL2=>actualFlatBulkPreserveDiscrepancy ρ n v e z.1 z.2):=by
  unfold actualFlatBulkPreserveDiscrepancy actualOrdinaryTranslationSkewPair
  have hK:Continuous (fun z:GlobalCloudL2×GlobalCloudL2=>actualDirectedPreserveCLM v n z.1):=(actualDirectedPreserveCLM v n).continuous.comp continuous_fst
  have hT:Continuous (fun z:GlobalCloudL2×GlobalCloudL2=>actualCloudPermutationLp e z.1-actualCloudPermutationLp e.symm z.1):=
    ((actualCloudPermutationCLM e).continuous.comp continuous_fst).sub ((actualCloudPermutationCLM e.symm).continuous.comp continuous_fst)
  exact (continuous_const.mul (continuous_snd.inner hK)).sub (continuous_const.mul (continuous_snd.inner hT))

theorem actualHomogeneousTransportL2Closure (n:ℕ) (c:ℝ≥0∞) (hc:c≠⊤)
    (Q:GlobalCloudL2→GlobalCloudL2→ℂ)
    (hQ:Continuous (fun z:GlobalCloudL2×GlobalCloudL2=>Q z.1 z.2))
    (hB:∀(u w:GlobalCloudL2)(S:Finset (Finset Site)),(∀B∉S,u B=0)→(∀B∉S,w B=0)→
      (∀B∈S,B.card=n)→(∀B,B.card≠n→u B=0)→(∀B,B.card≠n→w B=0)→
      ENNReal.ofReal (‖Q u w‖^2)≤c*complexExchangeEnergy n u*complexExchangeEnergy n w)
    (f g:GlobalCloudL2) (hf:∀B,B.card≠n→f B=0) (hg:∀B,B.card≠n→g B=0):
    ENNReal.ofReal (‖Q f g‖^2)≤c*complexExchangeEnergy n f*complexExchangeEnergy n g:=by
  let F:=fun S:Finset (Finset Site)=>actualHomogeneousTruncation f S
  let G:=fun S:Finset (Finset Site)=>actualHomogeneousTruncation g S
  let E:=fun f:GlobalCloudL2=>complexExchangeEnergy n f
  have hF:Tendsto F atTop (𝓝 f):=lp.hasSum_single (by norm_num) f
  have hG:Tendsto G atTop (𝓝 g):=lp.hasSum_single (by norm_num) g
  have hP:Tendsto (fun S=>(F S,G S)) atTop (𝓝 (f,g)):=hF.prodMk_nhds hG
  have hQlim:Tendsto (fun S=>Q (F S) (G S)) atTop (𝓝 (Q f g)):=(hQ.tendsto (f,g)).comp hP
  have hleft:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hQlim.norm.pow 2)
  have hE:Continuous E:=actualPalmReferenceEnergyContinuous n
  have hEf:Tendsto (fun S=>c*E (F S)) atTop (𝓝 (c*E f)):=(((ENNReal.continuous_const_mul hc).comp hE).tendsto f).comp hF
  have hEg:Tendsto (fun S=>E (G S)) atTop (𝓝 (E g)):=(hE.tendsto g).comp hG
  have hright:=ENNReal.Tendsto.mul hEf (Or.inr (actualPalmReferenceEnergyFinite n g)) hEg (Or.inr (ENNReal.mul_ne_top hc (actualPalmReferenceEnergyFinite n f)))
  change ENNReal.ofReal (‖Q f g‖^2)≤c*E f*E g
  apply le_of_tendsto_of_tendsto' hleft hright
  intro S
  let T:=S.filter (fun B=>B.card=n)
  have hT:∀B∈T,B.card=n:=fun B hB=>(Finset.mem_filter.mp hB).2
  have hFS:∀B∉T,F S B=0:=actualHomogeneousTruncationSupport n f hf S
  have hGS:∀B∉T,G S B=0:=actualHomogeneousTruncationSupport n g hg S
  have hFc:∀B,B.card≠n→F S B=0:=fun B hb=>hFS B (fun ht=>hb (hT B ht))
  have hGc:∀B,B.card≠n→G S B=0:=fun B hb=>hGS B (fun ht=>hb (hT B ht))
  exact hB (F S) (G S) T hFS hGS hT hFc hGc

set_option maxHeartbeats 8000000 in
theorem actualFlatBulkPreserveDiscrepancyL2 (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (n:ℕ)
    (v:Site) (e:Site≃Site) (he:(e=tyEquiv∧v=(0,1))∨(e=horizontalShiftEquiv 1∧v=(1,0)))
    (f g:GlobalCloudL2) (hf:∀B,B.card≠n→f B=0) (hg:∀B,B.card≠n→g B=0):
    ENNReal.ofReal (‖actualFlatBulkPreserveDiscrepancy ρ n v e f g‖^2)≤
      ENNReal.ofReal (‖2*(ρ:ℂ)-1‖^2)*(4*(n:ℝ≥0∞)^2*complexExchangeEnergy n f*complexExchangeEnergy n g):=by
  rw [←mul_assoc,←mul_assoc]
  apply actualHomogeneousTransportL2Closure n _ (by finiteness)
    (actualFlatBulkPreserveDiscrepancy ρ n v e) (actualFlatBulkPreserveDiscrepancyContinuous ρ n v e) _ f g hf hg
  intro u w S hU hW hS hu hw
  have hv:neighbor (0,0) v:=by rcases he with ⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num [neighbor]
  have hv0:v≠0:=by rcases he with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  rw [actualFlatBulkPreserveDiscrepancyExact ρ n v hv hv0 e u w hu hw]
  simpa only [mul_assoc] using actualCombinedMeanTransportSector ρ hρ hρ1 n u w S hU hW hS hu e v he

#print axioms actualHomogeneousTruncationSupport
#print axioms actualFlatBulkPreserveDiscrepancyExact
#print axioms actualFlatBulkPreserveDiscrepancyContinuous
#print axioms actualHomogeneousTransportL2Closure
#print axioms actualFlatBulkPreserveDiscrepancyL2
end
end ASEPTwoPin
