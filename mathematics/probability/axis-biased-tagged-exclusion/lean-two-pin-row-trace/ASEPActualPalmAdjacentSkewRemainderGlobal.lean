import ASEPActualPalmSameDegreeSkewRemainderGlobal
import ASEPActualPalmAdjacentSkewCylinderRemainder
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem actualPalmAdjacentSkewRemainderGlobalExact (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (m n:ℕ) (hn:n+1≤m) (a:Site) (f g:GlobalCloudL2)
    (hf:∀B,B.card≠n→f B=0) (hg:∀B,B.card≠n+1→g B=0):
    actualPalmGraphSkewPair (actualPalmHomogeneousGeneratorPair ρ hρ hρ1 p hp hpos m (n+1) g hn)
      (actualPalmHomogeneousGeneratorPair ρ hρ hρ1 p hp hpos m n f (by omega))=
      actualPalmAdjacentNonStripForm ρ p a n f g+((actualPalmTaggedVelocity p 1:ℝ):ℂ)/2*actualStripCyclePair ρ hρ.le hρ1.le g f:=by
  have hn0:n≤m:=by omega
  let A:=fun w:GlobalCloudL2=>actualPalmHomogeneousGeneratorPair ρ hρ hρ1 p hp hpos m (n+1) w hn
  let B:=fun u:GlobalCloudL2=>actualPalmHomogeneousGeneratorPair ρ hρ hρ1 p hp hpos m n u hn0
  let P:=fun (u w:GlobalCloudL2)=>actualPalmGraphSkewPair (A w) (B u)
  have hA:Continuous (fun z:GlobalCloudL2×GlobalCloudL2=>A z.2):=(actualPalmHomogeneousGeneratorPairContinuous ρ hρ hρ1 p hp hpos m (n+1) hn).comp continuous_snd
  have hB:Continuous (fun z:GlobalCloudL2×GlobalCloudL2=>B z.1):=(actualPalmHomogeneousGeneratorPairContinuous ρ hρ hρ1 p hp hpos m n hn0).comp continuous_fst
  have hP:Continuous (fun z:GlobalCloudL2×GlobalCloudL2=>P z.1 z.2):=by
    unfold P actualPalmGraphSkewPair
    exact (((continuous_fst.comp hA).inner (continuous_snd.comp hB)).sub ((continuous_snd.comp hA).inner (continuous_fst.comp hB))).div_const _
  apply actualHomogeneousPairDensityEquality ρ hρ.le hρ1.le n (n+1) P (actualPalmAdjacentNonStripForm ρ p a n) _ hP
    (actualPalmAdjacentNonStripFormContinuous ρ p a n) _ f g hf hg
  intro V u w hu hw hU hW
  unfold P A B
  rw [actualPalmHomogeneousGraphCylinderExact ρ hρ hρ1 p hp hpos m n (by omega) V u hu hU,
    actualPalmHomogeneousGraphCylinderExact ρ hρ hρ1 p hp hpos m (n+1) hn V w hw hW]
  exact actualPalmAdjacentSkewCylinderExact ρ hρ hρ1 p a n V V u w hu hw hU hW

theorem actualPalmAdjacentSkewRemainderGlobalAdjoint (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (m n:ℕ) (hn:n+1≤m) (a:Site) (f g:GlobalCloudL2)
    (hf:∀B,B.card≠n→f B=0) (hg:∀B,B.card≠n+1→g B=0):
    actualPalmGraphSkewPair (actualPalmHomogeneousGeneratorPair ρ hρ hρ1 p hp hpos m n f (by omega))
      (actualPalmHomogeneousGeneratorPair ρ hρ hρ1 p hp hpos m (n+1) g hn)=
      -star (actualPalmAdjacentNonStripForm ρ p a n f g)+((actualPalmTaggedVelocity p 1:ℝ):ℂ)/2*actualStripCyclePair ρ hρ.le hρ1.le f g:=by
  rw [actualPalmGraphSkewPairConj,actualPalmAdjacentSkewRemainderGlobalExact ρ hρ hρ1 p hp hpos m n hn a f g hf hg]
  have hfE:=actualPalmGlobalReferenceFiniteDegreeFinite n f (fun B hB=>hf B (by omega))
  have hgE:=actualPalmGlobalReferenceFiniteDegreeFinite (n+1) g (fun B hB=>hg B (by omega))
  rw [star_add,star_mul]
  rw [actualStripCyclePairConj ρ hρ.le hρ1.le g f hgE hfE]
  simp only [star_neg,star_star]
  have he:star (((actualPalmTaggedVelocity p 1:ℝ):ℂ)/2)=((actualPalmTaggedVelocity p 1:ℝ):ℂ)/2:=by
    change (starRingEnd ℂ) (((actualPalmTaggedVelocity p 1:ℝ):ℂ)/2)=_
    rw [map_div₀,map_ofNat,Complex.conj_ofReal]
  rw [he]
  ring

#print axioms actualPalmAdjacentSkewRemainderGlobalExact
#print axioms actualPalmAdjacentSkewRemainderGlobalAdjoint
end
end ASEPTwoPin
