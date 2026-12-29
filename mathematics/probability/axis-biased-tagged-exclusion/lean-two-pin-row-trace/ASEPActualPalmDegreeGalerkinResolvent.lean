import ASEPActualPalmBallisticDegreeOnlyUniformZ
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualPalmDegreeGalerkinPair (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (m:ℕ) (lam:ℝ) (hlam:0<lam) (source:GlobalCloudL2):
    GlobalCloudL2×GlobalCloudL2:=(actualPalmFiniteFourierGapResolvent ρ hρ hρ1 p hp hpos m (-1) lam hlam source).choose

theorem actualPalmDegreeGalerkinPairSpec (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (m:ℕ) (lam:ℝ) (hlam:0<lam) (source:GlobalCloudL2):
    let a:=actualPalmDegreeGalerkinPair ρ hρ hρ1 p hp hpos m lam hlam source
    a∈(actualPalmDegreeGraph ρ p m).topologicalClosure∧actualDegreeAtMost m a.1∧
      ∀g:GlobalCloudL2,actualDegreeAtMost m g→(lam:ℂ)*inner ℂ g a.1-inner ℂ g a.2=inner ℂ g source:=by
  intro a
  have h:=(actualPalmFiniteFourierGapResolvent ρ hρ hρ1 p hp hpos m (-1) lam hlam source).choose_spec
  have he:=actualPalmNegativeGapSubmoduleExact m (-1) (by norm_num)
  have hA:a.1∈actualPalmFiniteFourierGapSubmodule m (-1):=h.2.1
  refine ⟨h.1,((actualPalmFiniteFourierGapSubmoduleMem m (-1) a.1).mp hA).1,?_⟩
  intro g hg
  apply h.2.2.1 g
  rw [he,actualPalmDegreeAtMostSubmoduleMem];exact hg

theorem actualPalmCylinderPairFiniteDegree (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (a:GlobalCloudL2×GlobalCloudL2)
    (ha:a∈actualPalmCylinderGraph ρ p):
    ∃m:ℕ,a∈actualPalmDegreeGraph ρ p m∧actualDegreeAtMost m a.1:=by
  obtain ⟨V,g,hG,rfl⟩:=actualPalmCylinderGraphExactPair ρ hρ hρ1 p hp hpos a ha
  have hD:actualDegreeAtMost V.card (actualPalmCylinderLp V g hG):=by
    intro B hB
    change g B=0
    exact hG B (fun h=>not_le_of_gt hB (Finset.card_le_card h))
  exact ⟨V.card,⟨ha,hD⟩,hD⟩

theorem actualPalmGalerkinWeakComparison (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (m:ℕ) (lam:ℝ) (hlam:0<lam) (source:GlobalCloudL2)
    (b:GlobalCloudL2×GlobalCloudL2) (hb:b∈(actualPalmDegreeGraph ρ p m).topologicalClosure) (hB:actualDegreeAtMost m b.1):
    let a:=actualPalmDegreeGalerkinPair ρ hρ hρ1 p hp hpos m lam hlam source
    lam*‖a.1-b.1‖≤‖source-actualPalmGraphResolventMap lam b‖:=by
  intro a
  obtain ⟨ha,hA,hEq⟩:=actualPalmDegreeGalerkinPairSpec ρ hρ hρ1 p hp hpos m lam hlam source
  let u:=a-b
  have hu:u∈(actualPalmCylinderGraph ρ p).topologicalClosure:=actualPalmDegreeGraphClosedSubset ρ p m (Submodule.sub_mem _ ha hb)
  have hU:actualDegreeAtMost m u.1:=by
    intro C hC
    change a.1 C-b.1 C=0
    rw [hA C hC,hB C hC,sub_self]
  have he:=hEq u.1 hU
  have heq:(lam:ℂ)*inner ℂ u.1 u.1-inner ℂ u.1 u.2=inner ℂ u.1 (source-actualPalmGraphResolventMap lam b):=by
    rw [actualPalmGraphResolventMap_apply,inner_sub_right,inner_sub_right,inner_smul_right]
    change (lam:ℂ)*inner ℂ u.1 (a.1-b.1)-inner ℂ u.1 (a.2-b.2)=_
    rw [inner_sub_right,inner_sub_right]
    linear_combination he
  have hr:=congrArg Complex.re heq
  rw [inner_self_eq_norm_sq_to_K] at hr
  change (((lam:ℂ)*((‖u.1‖:ℝ):ℂ)^2)-inner ℂ u.1 u.2).re=_ at hr
  rw [←Complex.ofReal_pow] at hr
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hr
  have hE:=actualPalmGraphEnergyNonneg ρ hρ hρ1 p hp hpos u hu
  have hN:lam*‖u.1‖^2≤‖u.1‖*‖source-actualPalmGraphResolventMap lam b‖:=by
    calc
      _≤lam*‖u.1‖^2+actualPalmGraphEnergy u:=le_add_of_nonneg_right hE
      _=(inner ℂ u.1 (source-actualPalmGraphResolventMap lam b)).re:=by unfold actualPalmGraphEnergy;linarith
      _≤_:=(Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  change lam*‖u.1‖≤_
  by_cases h0:‖u.1‖=0
  · simp [h0]
  · apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
    calc
      _=lam*‖u.1‖^2:=by ring
      _≤_:=hN.trans_eq (mul_comm _ _)

#print axioms actualPalmDegreeGalerkinPairSpec
#print axioms actualPalmCylinderPairFiniteDegree
#print axioms actualPalmGalerkinWeakComparison
end
end ASEPTwoPin
