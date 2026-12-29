import ASEPActualDegreeOneTrueSingletonResidualLimit
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 2000000

def actualCloudDegreeLpRestriction (g:GlobalCloudL2) (n:ℕ):GlobalCloudL2:=
  ⟨actualCloudDegreeRestriction g n,memℓp_gen (by
    have hg:Summable (fun B:Finset Site=>‖g B‖^2):=by simpa using (lp.memℓp g).summable (by norm_num:0<(2:ℝ≥0∞).toReal)
    have h:Summable (fun B:Finset Site=>‖actualCloudDegreeRestriction g n B‖^2):=by
      apply Summable.of_nonneg_of_le (fun _=>sq_nonneg _) _ hg
      intro B
      unfold actualCloudDegreeRestriction
      split_ifs <;> simp
    simpa using h)⟩

def actualDegreeOneExtractSeq (g:GlobalCloudL2):JointOrbitSeq:=
  ⟨fun a=>g ((actualDegreeOneCloudEquiv a).val),memℓp_gen (by
    have hg:Summable (fun B:Finset Site=>‖g B‖^2):=by simpa using (lp.memℓp g).summable (by norm_num:0<(2:ℝ≥0∞).toReal)
    simpa [Function.comp_def] using hg.comp_injective (Subtype.val_injective.comp actualDegreeOneCloudEquiv.injective))⟩

theorem actualDegreeOneExtractExact (g:GlobalCloudL2):
    actualDegreeOneCloudLp (actualDegreeOneExtractSeq g)=actualCloudDegreeLpRestriction g 1:=by
  apply Subtype.ext
  funext B
  change actualDegreeOneCloudCoeff (actualDegreeOneExtractSeq g) B=actualCloudDegreeRestriction g 1 B
  by_cases h:B.card=1
  · simp only [actualDegreeOneCloudCoeff,dif_pos h,actualCloudDegreeRestriction,if_pos h]
    change g (actualDegreeOneCloudEquiv (actualDegreeOneCloudEquiv.symm ⟨B,h⟩)).val=g B
    rw [Equiv.apply_symm_apply]
  · simp [actualDegreeOneCloudCoeff,actualCloudDegreeRestriction,h]

theorem actualCloudDegreeLpRestrictionEnergy (g:GlobalCloudL2) (n:ℕ):
    complexExchangeEnergy n (actualCloudDegreeLpRestriction g n)=complexExchangeEnergy n g:=
  actualPalmReferenceEnergyDegreeRestriction n g

theorem actualPalmResidualEmptyZero (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (lam:ℝ) (k:Fin 2):
    actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos lam k ∅=0:=by
  let F:=actualPalmConstructedHilbertSemigroup ρ hρ hρ1 p hp hpos
  have hG:(actualPalmTaggedCorrectorCloudAllMass lam ρ p k,actualPalmTaggedCorrectorGenerator ρ hρ hρ1 p hp hpos lam k)∈
      (actualPalmCylinderGraph ρ p).topologicalClosure:=by
    rw [actualPalmSuppliedSemigroupCore ρ hρ.le hρ1.le p F]
    exact (actualPalmIntegralGeneratorGraphDerivative F.P F.contract F.identity F.semigroup F.strongContinuous _).mpr
      (actualPalmTaggedCorrectorGeneratorSpec ρ hρ hρ1 p hp hpos lam k).1
  have hzero:=actualPalmClosedGraphOutputCentered ρ hρ hρ1 p hp hpos _ hG
  change actualPalmTaggedCorrectorGenerator ρ hρ hρ1 p hp hpos lam k ∅-actualPalmTaggedReferenceGenerator lam ρ p k ∅=0
  rw [hzero]
  simp [actualPalmTaggedReferenceGenerator,actualDegreeOneCloudLp,actualDegreeOneCloudCoeff]

theorem actualDegreeTwoCenteredPairSplit (g r:GlobalCloudL2) (hr:actualDegreeAtMost 2 r) (hzero:r ∅=0):
    inner ℂ g r=inner ℂ (actualCloudDegreeLpRestriction g 1) r+
      inner ℂ (actualCloudDegreeLpRestriction g 2) r:=by
  let g1:=actualCloudDegreeLpRestriction g 1
  let g2:=actualCloudDegreeLpRestriction g 2
  rw [←inner_add_left]
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro B
  have h1:g1 B=if B.card=1 then g B else 0:=rfl
  have h2:g2 B=if B.card=2 then g B else 0:=rfl
  rw [lp.coeFn_add,Pi.add_apply,h1,h2]
  by_cases he:B.card=1
  · simp [he]
  by_cases h2e:B.card=2
  · simp [h2e]
  have hz:r B=0:=by
    by_cases hB:B.card=0
    · rw [Finset.card_eq_zero.mp hB,hzero]
    · exact hr B (by omega)
  simp [hz]

#print axioms actualDegreeOneExtractExact
#print axioms actualCloudDegreeLpRestrictionEnergy
#print axioms actualPalmResidualEmptyZero
#print axioms actualDegreeTwoCenteredPairSplit
end
end ASEPTwoPin
