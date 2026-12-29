import ASEPActualPalmLocalCenteringBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualGlobalCloudPairSummable (u v:GlobalCloudL2):
    Summable (fun B:Finset Site=>star (u B)*v B):=by
  have hu:Summable (fun B:Finset Site=>‖u B‖^2):=by simpa using (lp.memℓp u).summable (by norm_num)
  have hv:Summable (fun B:Finset Site=>‖v B‖^2):=by simpa using (lp.memℓp v).summable (by norm_num)
  exact (actualCountableComplexPairCauchy v u hv hu).1

theorem actualGlobalCloudInnerExact (u v:GlobalCloudL2):
    inner ℂ u v=actualCylinderCoefficientInner u v:=by
  rw [lp.inner_eq_tsum]
  unfold actualCylinderCoefficientInner
  apply tsum_congr
  intro B
  simp [RCLike.inner_apply,mul_comm]

theorem actualVacancyPackedLpSelfAdjoint (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (a:Site) (u v:GlobalCloudL2):
    inner ℂ u (actualVacancyPackedLp ρ hρ hρ1 a v)=inner ℂ (actualVacancyPackedLp ρ hρ hρ1 a u) v:=by
  rw [actualGlobalCloudInnerExact,actualGlobalCloudInnerExact]
  unfold actualCylinderCoefficientInner
  let e:=actualVacancyPairEquiv a
  let f:=fun B:Finset Site=>star (u B)*actualVacancyBlock ρ a v B
  let g:=fun B:Finset Site=>star (actualVacancyBlock ρ a u B)*v B
  have hf:Summable f:=actualGlobalCloudPairSummable u (actualVacancyPackedLp ρ hρ hρ1 a v)
  have hg:Summable g:=actualGlobalCloudPairSummable (actualVacancyPackedLp ρ hρ hρ1 a u) v
  change (∑'B,f B)=∑'B,g B
  rw [←(e.tsum_eq f),←(e.tsum_eq g)]
  change (∑'c,(f∘e) c)=∑'c,(g∘e) c
  rw [(e.summable_iff.mpr hf).tsum_prod,(e.summable_iff.mpr hg).tsum_prod]
  apply tsum_congr;intro B
  rw [tsum_bool,tsum_bool]
  change star (u B.val)*actualVacancyBlock ρ a v B.val+star (u (insert a B.val))*actualVacancyBlock ρ a v (insert a B.val)=
    star (actualVacancyBlock ρ a u B.val)*v B.val+star (actualVacancyBlock ρ a u (insert a B.val))*v (insert a B.val)
  rw [actualVacancyBlock_empty ρ a v _ B.property,actualVacancyBlock_empty ρ a u _ B.property,
    actualVacancyBlock_occ ρ a v _ (Finset.mem_insert_self _ _),actualVacancyBlock_occ ρ a u _ (Finset.mem_insert_self _ _),Finset.erase_insert B.property]
  simp only [Complex.star_def,map_sub,map_mul,map_one,Complex.conj_ofReal]
  ring

theorem actualCloudPermutationLpAdjoint (e:Site≃Site) (u v:GlobalCloudL2):
    inner ℂ u (actualCloudPermutationLp e v)=inner ℂ (actualCloudPermutationLp e.symm u) v:=by
  rw [actualGlobalCloudInnerExact,actualGlobalCloudInnerExact]
  exact actualCylinderCoefficientInnerPermutation e u v

theorem actualVacancyPermutationLpCovariant (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (e:Site≃Site) (a:Site) (g:GlobalCloudL2):
    actualVacancyPackedLp ρ hρ hρ1 a (actualCloudPermutationLp e g)=
      actualCloudPermutationLp e (actualVacancyPackedLp ρ hρ hρ1 (e.symm a) g):=by
  apply lp.ext;funext B
  exact actualVacancyCloudPermutationCovariant ρ e a g B

theorem actualPureSkewConnectorLpAdjoint (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (a b:Site) (u v:GlobalCloudL2):
    inner ℂ u (actualPureSkewConnectorLp ρ hρ hρ1 a b v)= -inner ℂ (actualPureSkewConnectorLp ρ hρ hρ1 a b u) v:=by
  unfold actualPureSkewConnectorLp
  rw [inner_sub_right,inner_sub_left,actualVacancyPackedLpSelfAdjoint,actualVacancyPackedLpSelfAdjoint,
    actualCloudPermutationLpAdjoint,actualCloudPermutationLpAdjoint,Equiv.symm_swap]
  rw [←show actualVacancyPackedLp ρ hρ hρ1 a (actualCloudPermutationLp (Equiv.swap a b) u)=
    actualCloudPermutationLp (Equiv.swap a b) (actualVacancyPackedLp ρ hρ hρ1 b u) by
      rw [actualVacancyPermutationLpCovariant,Equiv.symm_swap,Equiv.swap_apply_left],
    ←show actualVacancyPackedLp ρ hρ hρ1 b (actualCloudPermutationLp (Equiv.swap a b) u)=
    actualCloudPermutationLp (Equiv.swap a b) (actualVacancyPackedLp ρ hρ hρ1 a u) by
      rw [actualVacancyPermutationLpCovariant,Equiv.symm_swap,Equiv.swap_apply_right]]
  ring

#print axioms actualVacancyPackedLpSelfAdjoint
#print axioms actualPureSkewConnectorLpAdjoint
end
end ASEPTwoPin
