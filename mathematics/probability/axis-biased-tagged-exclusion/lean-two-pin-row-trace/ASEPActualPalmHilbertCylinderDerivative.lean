import ASEPActualPalmHilbertStrongContinuity
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 1000000

theorem actualPalmHilbertCylinderQuadratic (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (t:ℝ) (ht:0≤t):
    let s:=Real.sqrt (ρ*(1-ρ))
    let V1:=actualPalmCylinderSupport V
    let g1:=actualPalmCylinderGenerator ρ p V g
    let V2:=actualPalmCylinderSupport V1
    let g2:=actualPalmCylinderGenerator ρ p V1 g1
    ‖actualPalmHilbertSemigroup ρ hρ hρ1 p hp t ht (actualPalmCylinderLp V g hG)-actualPalmCylinderLp V g hG-
      t • actualPalmCylinderGeneratorLp ρ p V g hG‖≤actualPalmCylinderUniformBound ρ s V2 g2*t^2/2:=by
  dsimp only
  let s:=Real.sqrt (ρ*(1-ρ))
  let F:=actualPalmSupCylinderClosedVector ρ s V g
  let G:=actualPalmSupCylinderClosedVector ρ s (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)
  let J:=actualPalmSupClosureL2Map ρ hρ hρ1
  let T:=actualPalmInfiniteSupSemigroup ρ hρ hρ1 p hp t ht
  have hF:J F=actualPalmCylinderLp V g hG:=actualPalmSupCylinderClosedVectorL2 ρ hρ hρ1 V g hG
  have hG':J G=actualPalmCylinderGeneratorLp ρ p V g hG:=
    actualPalmSupCylinderClosedVectorL2 ρ hρ hρ1 _ _ (actualPalmCylinderGeneratorSupport ρ p V g hG)
  rw [←hF,←hG']
  change ‖actualPalmHilbertSemigroup ρ hρ hρ1 p hp t ht (J F)-J F-t • J G‖≤_
  rw [actualPalmHilbertSemigroupIntertwine]
  have hsmul:J (t • G)=t • J G:=(J.restrictScalars ℝ).map_smul t G
  rw [←hsmul,←map_sub,←map_sub]
  refine (actualPalmSupClosureL2MapContract ρ hρ hρ1 _).trans ?_
  rw [←Submodule.norm_coe]
  apply lp.norm_le_of_forall_le
  · have hM:=actualPalmCylinderUniformBoundEval ρ s (actualPalmCylinderSupport (actualPalmCylinderSupport V)) (actualPalmCylinderGenerator ρ p (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)) (fun _=>false)
    exact div_nonneg (mul_nonneg ((norm_nonneg _).trans hM) (sq_nonneg _)) (by norm_num)
  · intro η
    change ‖(T F:ActualPalmBoundedObservable) η-(F:ActualPalmBoundedObservable) η-
       (t:ℂ)*(G:ActualPalmBoundedObservable) η‖≤_
    rw [show (G:ActualPalmBoundedObservable) η=
      actualPalmPhysicalCylinderGenerator ρ s p V g η from actualPalmCylinderGeneratorEval ρ hρ hρ1 p V g hG η]
    exact actualPalmInfiniteSupFirstJump ρ hρ hρ1 p hp hpos F V g hG rfl t ht η

theorem actualPalmHilbertCylinderDerivative (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0):
    HasDerivWithinAt (fun t=>actualPalmHilbertSemigroupReal ρ hρ hρ1 p hp t (actualPalmCylinderLp V g hG))
      (actualPalmCylinderGeneratorLp ρ p V g hG) (Set.Ici 0) 0:=by
  let s:=Real.sqrt (ρ*(1-ρ))
  let V1:=actualPalmCylinderSupport V
  let g1:=actualPalmCylinderGenerator ρ p V g
  let V2:=actualPalmCylinderSupport V1
  let g2:=actualPalmCylinderGenerator ρ p V1 g1
  let M:=actualPalmCylinderUniformBound ρ s V2 g2
  have hM:0≤M:=(norm_nonneg _).trans (actualPalmCylinderUniformBoundEval ρ s V2 g2 (fun _=>false))
  apply hasDerivWithinAt_iff_tendsto.mpr
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro ε hε
  refine ⟨ε/(M+1),by positivity,?_⟩
  intro t ht hdist
  change 0≤t at ht
  rw [Real.dist_eq,sub_zero,abs_of_nonneg ht] at hdist
  rw [Real.dist_eq,sub_zero,sub_zero,Real.norm_eq_abs,abs_of_nonneg ht,actualPalmHilbertSemigroupRealEq ρ hρ hρ1 p hp t ht,
    actualPalmHilbertSemigroupRealEq ρ hρ hρ1 p hp 0 le_rfl,actualPalmHilbertSemigroupZero,ContinuousLinearMap.one_apply]
  rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr ht) (norm_nonneg _))]
  have hq:=actualPalmHilbertCylinderQuadratic ρ hρ hρ1 p hp hpos V g hG t ht
  dsimp only at hq
  by_cases hz:t=0
  · simp [hz,hε]
  · have htp:0<t:=lt_of_le_of_ne ht (Ne.symm hz)
    have he:t⁻¹*(M*t^2/2)=M*t/2:=by field_simp
    calc
      _≤t⁻¹*(M*t^2/2):=mul_le_mul_of_nonneg_left hq (inv_nonneg.mpr ht)
      _=M*t/2:=he
      _<ε:=by
        have hlt: t*(M+1)<ε:=(lt_div_iff₀ (by positivity)).mp hdist
        nlinarith

#print axioms actualPalmHilbertCylinderQuadratic
#print axioms actualPalmHilbertCylinderDerivative
end
end ASEPTwoPin
