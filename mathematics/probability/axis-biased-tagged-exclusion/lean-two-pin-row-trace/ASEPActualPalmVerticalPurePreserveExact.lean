import ASEPActualPalmHomogeneousBulkPreserveEdgePair
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualVDirectedSkewTermSum (f g:Finset Site→ℂ) (S:Finset (Finset Site)):
    actualVDirectedSkew f g S=∑B∈S,∑a∈B,latticeSkewTerm f g a (ty a) B:=by
  unfold actualVDirectedSkew actualVFormJ actualVDirectedList
  rw [star_sum,←Finset.sum_sub_distrib]
  unfold latticeSkewTerm
  have h:∀e∈(S.sigma id).filter (fun e=>ty e.2∉e.1),
    star (g e.1)*(f (swapSet e.2 (ty e.2) e.1)-f e.1)-
      star (star (f e.1)*(g (swapSet e.2 (ty e.2) e.1)-g e.1))=
      (if e.2∈e.1 ∧ ty e.2∉e.1 then star (g e.1)*f (swapSet e.2 (ty e.2) e.1)-
        star (g (swapSet e.2 (ty e.2) e.1))*f e.1 else 0):=by
    intro e he
    obtain ⟨h1,h2⟩:=Finset.mem_filter.mp he
    have ha: e.2∈e.1:=(Finset.mem_sigma.mp h1).2
    rw [if_pos ⟨ha,h2⟩,star_mul,star_star,star_sub]
    ring
  rw [Finset.sum_congr rfl h]
  rw [Finset.sum_filter]
  have he:(∑e∈S.sigma id,if e.2∈e.1 ∧ ty e.2∉e.1 then star (g e.1)*f (swapSet e.2 (ty e.2) e.1)-star (g (swapSet e.2 (ty e.2) e.1))*f e.1 else 0)=
    ∑B∈S,∑a∈B,if a∈B ∧ ty a∉B then star (g B)*f (swapSet a (ty a) B)-star (g (swapSet a (ty a) B))*f B else 0:=Finset.sum_sigma S id _
  rw [←he]
  apply Finset.sum_congr rfl;intro e he
  by_cases hb:ty e.2∈e.1 <;> simp [hb]

theorem actualVerticalPurePreserveExact (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (n:ℕ) (f g:GlobalCloudL2)
    (S:Finset (Finset Site)) (hf:∀B∉S,f B=0) (hg:∀B∉S,g B=0)
    (hc:∀B∈S,B.card=n) (hF:∀B,B.card≠n→f B=0):
    actualHomogeneousPureBulkPair ρ (0,1) g f=-(2*(ρ:ℂ)-1)*actualVDirectedSkew f g S:=by
  let W:=S.biUnion id
  have hW:∀B∈S,B⊆W:=fun B hB a ha=>Finset.mem_biUnion.mpr ⟨B,hB,ha⟩
  have hF':∀B,¬B⊆W→f B=0:=fun B hB=>hf B (fun hh=>hB (hW B hh))
  have hG':∀B,¬B⊆W→g B=0:=fun B hB=>hg B (fun hh=>hB (hW B hh))
  rw [actualHomogeneousPureBulkPairFinite ρ hρ hρ1 (0,1) W W g f hG' hF']
  simp only [Finset.union_self]
  let X:=W∪W.image (fun b=>b-((0,1):Site))
  change ∑a∈X,inner ℂ g (actualPureSkewConnectorLp ρ hρ hρ1 a (a+(0,1)) f)=_
  have hterm (a:Site):inner ℂ g (actualPureSkewConnectorLp ρ hρ hρ1 a (a+(0,1)) f)=
    -(2*(ρ:ℂ)-1)*latticeEdgeSkew f g S a (ty a):=by
    rw [actualGlobalCloudInnerExact]
    have he:((actualPureSkewConnectorLp ρ hρ hρ1 a (a+(0,1)) f:GlobalCloudL2):Finset Site→ℂ)=
      actualPureSkewConnector ρ a (a+(0,1)) f:=funext (actualPureSkewConnectorLpCoe ρ hρ hρ1 _ _ f)
    rw [he]
    have ht:a+((0,1):Site)=ty a:=by rcases a with ⟨x,y⟩;simp [ty]
    rw [←ht]
    exact actualPurePreserveEdgePair ρ a (a+(0,1)) n f g S hf hg hc hF
  simp_rw [hterm]
  rw [←Finset.mul_sum,actualVDirectedSkewTermSum]
  congr 1
  unfold latticeEdgeSkew
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro B hB
  symm
  apply Finset.sum_subset (fun a ha=>Finset.mem_union_left _ (hW B hB ha))
  intro a haX haB
  simp [latticeSkewTerm,haB]

theorem actualVerticalPurePreserveSectorDiscrepancy (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (n:ℕ) (f g:GlobalCloudL2)
    (S:Finset (Finset Site)) (hf:∀B∉S,f B=0) (hg:∀B∉S,g B=0)
    (hc:∀B∈S,B.card=n) (hF:∀B,B.card≠n→f B=0):
    ENNReal.ofReal (‖actualHomogeneousPureBulkPair ρ (0,1) g f+(2*(ρ:ℂ)-1)*actualVCollectiveSkew f g S‖^2)≤
      ENNReal.ofReal (‖2*(ρ:ℂ)-1‖^2)*(4*(n:ℝ≥0∞)^2*complexExchangeEnergy n f*complexExchangeEnergy n g):=by
  rw [actualVerticalPurePreserveExact ρ hρ hρ1 n f g S hf hg hc hF]
  have H:-(2*(ρ:ℂ)-1)*actualVDirectedSkew f g S+(2*(ρ:ℂ)-1)*actualVCollectiveSkew f g S=
    (2*(ρ:ℂ)-1)*(actualVCollectiveSkew f g S-actualVDirectedSkew f g S):=by ring
  rw [H,norm_mul,mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]
  exact mul_le_mul_left' (actualVDirectedSkewDiscrepancy n f g S hc hf hg) _

#print axioms actualVerticalPurePreserveExact
#print axioms actualVerticalPurePreserveSectorDiscrepancy
end
end ASEPTwoPin
