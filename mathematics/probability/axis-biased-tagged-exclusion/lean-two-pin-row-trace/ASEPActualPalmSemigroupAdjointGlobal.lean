import ASEPActualPalmSemigroupAdjointPairing
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 7000000

def actualPalmGraphFirstDomain (ρ:ℝ) (p:Fin 4→ℝ):Submodule ℂ GlobalCloudL2:=
  Submodule.map (LinearMap.fst ℂ GlobalCloudL2 GlobalCloudL2) (actualPalmCylinderGraph ρ p).topologicalClosure

theorem actualPalmGraphFirstDomainDense (ρ:ℝ) (p:Fin 4→ℝ):
    (actualPalmGraphFirstDomain ρ p).topologicalClosure=⊤:=by
  rw [Submodule.topologicalClosure_eq_top_iff]
  apply le_antisymm _ bot_le
  intro f hf
  rw [Submodule.mem_bot]
  apply lp.ext
  funext B
  let g:Finset Site→ℂ:=fun A=>if A=B then 1 else 0
  have hG:∀A,¬A⊆B→g A=0:=by intro A hA;unfold g;rw [if_neg (by intro e;subst A;exact hA (Finset.Subset.refl B))]
  have hmem:actualPalmCylinderLp B g hG∈actualPalmGraphFirstDomain ρ p:=by
    apply Submodule.mem_map.mpr
    exact ⟨(actualPalmCylinderLp B g hG,actualPalmCylinderGeneratorLp ρ p B g hG),
      (actualPalmCylinderGraph ρ p).le_topologicalClosure (Submodule.subset_span ⟨B,g,hG,rfl⟩),rfl⟩
  have H:inner ℂ f (actualPalmCylinderLp B g hG)=0:=by rw [←inner_conj_symm,hf _ hmem];simp
  rw [lp.inner_eq_tsum] at H
  have he:∀A,inner ℂ (f A) ((actualPalmCylinderLp B g hG) A)=if A=B then star (f B) else 0:=by
    intro A
    change inner ℂ (f A) (g A)=_
    unfold g
    split_ifs with hAB
    · subst A;simp [RCLike.inner_apply]
    · simp
  simp_rw [he,tsum_ite_eq] at H
  exact star_eq_zero.mp H

theorem actualPalmGraphFirstDomainIsDense (ρ:ℝ) (p:Fin 4→ℝ):DenseRange (actualPalmGraphFirstDomain ρ p).subtypeL:=by
  intro x
  have h:closure (↑(actualPalmGraphFirstDomain ρ p):Set GlobalCloudL2)=Set.univ:=by
    rw [←Submodule.topologicalClosure_coe,actualPalmGraphFirstDomainDense,Submodule.top_coe]
  have he:Set.range ((actualPalmGraphFirstDomain ρ p).subtypeL)=↑(actualPalmGraphFirstDomain ρ p):=by
    ext y;constructor
    · rintro ⟨z,rfl⟩;exact z.property
    · intro hy;exact ⟨⟨y,hy⟩,rfl⟩
  rw [he,h]
  exact Set.mem_univ x

theorem actualPalmSuppliedSemigroupAdjointGlobal (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (p:Fin 4→ℝ)
    (F:ActualPalmSuppliedSemigroup ρ p) (R:ActualPalmSuppliedSemigroup ρ (actualPalmReflectRate p))
    (u f:GlobalCloudL2) (t:ℝ) (ht:0≤t):
    inner ℂ u (F.P t f)=inner ℂ (R.P t u) f:=by
  have hF:=actualPalmSuppliedSemigroupCore ρ hρ hρ1 p F
  have hR:=actualPalmSuppliedSemigroupCore ρ hρ hρ1 _ R
  have hDer (p':Fin 4→ℝ) (S:ActualPalmSuppliedSemigroup ρ p') (hS:(actualPalmCylinderGraph ρ p').topologicalClosure=actualPalmIntegralGeneratorGraph S.P S.strongContinuous)
      (u:GlobalCloudL2) (hu:u∈actualPalmGraphFirstDomain ρ p'):∃v,HasDerivWithinAt (fun t=>S.P t u) v (Ici 0) 0:=by
    obtain ⟨z,hz,he⟩:=Submodule.mem_map.mp hu
    change z.1=u at he
    refine ⟨z.2,?_⟩
    rw [←he]
    exact (actualPalmIntegralGeneratorGraphDerivative S.P S.contract S.identity S.semigroup S.strongContinuous z).mp (hS ▸ hz)
  refine (actualPalmGraphFirstDomainIsDense ρ p).induction_on (p:=fun f=>inner ℂ u (F.P t f)=inner ℂ (R.P t u) f) f ?_ ?_
  · exact isClosed_eq (continuous_const.inner (F.P t).continuous) (continuous_const.inner continuous_id)
  · intro f'
    refine (actualPalmGraphFirstDomainIsDense ρ (actualPalmReflectRate p)).induction_on
      (p:=fun u=>inner ℂ u (F.P t f')=inner ℂ (R.P t u) f') u ?_ ?_
    · exact isClosed_eq (continuous_id.inner continuous_const) ((R.P t).continuous.inner continuous_const)
    · intro u'
      obtain ⟨v,hv⟩:=hDer _ R hR u' u'.property
      obtain ⟨g,hg⟩:=hDer p F hF f' f'.property
      exact actualPalmSuppliedSemigroupAdjointPairingCore ρ hρ hρ1 p F R u' v f' g hv hg t ht

theorem actualPalmConstructedSemigroupAdjointGlobal (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (u f:GlobalCloudL2) (t:ℝ) (ht:0≤t):
    inner ℂ u (actualPalmHilbertSemigroupReal ρ hρ hρ1 p hp t f)=
    inner ℂ (actualPalmHilbertSemigroupReal ρ hρ hρ1 (actualPalmReflectRate p) (actualPalmReflectRateNonneg p hp) t u) f:=
  actualPalmSuppliedSemigroupAdjointGlobal ρ hρ.le hρ1.le p
    (actualPalmConstructedHilbertSemigroup ρ hρ hρ1 p hp hpos)
    (actualPalmConstructedHilbertSemigroup ρ hρ hρ1 (actualPalmReflectRate p) (actualPalmReflectRateNonneg p hp) (actualPalmReflectRatePositiveSum p hp hpos)) u f t ht

#print axioms actualPalmGraphFirstDomainDense
#print axioms actualPalmGraphFirstDomainIsDense
#print axioms actualPalmSuppliedSemigroupAdjointGlobal
#print axioms actualPalmConstructedSemigroupAdjointGlobal
end
end ASEPTwoPin
