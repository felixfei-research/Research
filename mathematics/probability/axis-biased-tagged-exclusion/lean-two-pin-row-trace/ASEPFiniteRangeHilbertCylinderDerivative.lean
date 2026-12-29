import ASEPFiniteRangeHilbertStrongContinuity
import ASEPActualPalmHilbertCylinderDerivative
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 1000000

def asepFiniteRangeCylinderGeneratorLp (ρ:ℝ) (D:Finset Site) (p:Site→ℝ) (V:Finset Site)
    (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0):GlobalCloudL2:=
  actualPalmCylinderLp _ _ (asepFiniteRangeCylinderGeneratorSupport ρ D p V g hG)

theorem asepFiniteRangeHilbertCylinderQuadratic (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (t:ℝ) (ht:0≤t):
    let s:=Real.sqrt (ρ*(1-ρ))
    let V1:=asepFiniteRangeCylinderSupport D V
    let g1:=asepFiniteRangeCylinderGenerator ρ D p V g
    let V2:=asepFiniteRangeCylinderSupport D V1
    let g2:=asepFiniteRangeCylinderGenerator ρ D p V1 g1
    ‖asepFiniteRangeHilbertSemigroup ρ hρ hρ1 D hD p hp t ht (actualPalmCylinderLp V g hG)-actualPalmCylinderLp V g hG-
      t • asepFiniteRangeCylinderGeneratorLp ρ D p V g hG‖≤actualPalmCylinderUniformBound ρ s V2 g2*t^2/2:=by
  dsimp only
  let s:=Real.sqrt (ρ*(1-ρ))
  let F:=actualPalmSupCylinderClosedVector ρ s V g
  let G:=actualPalmSupCylinderClosedVector ρ s (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)
  let J:=actualPalmSupClosureL2Map ρ hρ hρ1
  let T:=asepFiniteRangeInfiniteSupSemigroup ρ hρ hρ1 D p hp t ht
  have hF:J F=actualPalmCylinderLp V g hG:=actualPalmSupCylinderClosedVectorL2 ρ hρ hρ1 V g hG
  have hG':J G=asepFiniteRangeCylinderGeneratorLp ρ D p V g hG:=
    actualPalmSupCylinderClosedVectorL2 ρ hρ hρ1 _ _ (asepFiniteRangeCylinderGeneratorSupport ρ D p V g hG)
  rw [←hF,←hG']
  change ‖asepFiniteRangeHilbertSemigroup ρ hρ hρ1 D hD p hp t ht (J F)-J F-t • J G‖≤_
  rw [asepFiniteRangeHilbertSemigroupIntertwine]
  have hsmul:J (t • G)=t • J G:=(J.restrictScalars ℝ).map_smul t G
  rw [←hsmul,←map_sub,←map_sub]
  refine (actualPalmSupClosureL2MapContract ρ hρ hρ1 _).trans ?_
  rw [←Submodule.norm_coe]
  apply lp.norm_le_of_forall_le
  · have hM:=actualPalmCylinderUniformBoundEval ρ s (asepFiniteRangeCylinderSupport D (asepFiniteRangeCylinderSupport D V)) (asepFiniteRangeCylinderGenerator ρ D p (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)) (fun _=>false)
    exact div_nonneg (mul_nonneg ((norm_nonneg _).trans hM) (sq_nonneg _)) (by norm_num)
  · intro η
    change ‖(T F:ActualPalmBoundedObservable) η-(F:ActualPalmBoundedObservable) η-
       (t:ℂ)*(G:ActualPalmBoundedObservable) η‖≤_
    rw [show (G:ActualPalmBoundedObservable) η=
      asepFiniteRangePhysicalCylinderGenerator ρ s D p V g η from asepFiniteRangeCylinderGeneratorEval ρ hρ hρ1 D p V g hG η]
    exact asepFiniteRangeInfiniteSupFirstJump ρ hρ hρ1 D p hp hpos F V g hG rfl t ht η

theorem asepFiniteRangeHilbertCylinderDerivative (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0):
    HasDerivWithinAt (fun t=>asepFiniteRangeHilbertSemigroupReal ρ hρ hρ1 D hD p hp t (actualPalmCylinderLp V g hG))
      (asepFiniteRangeCylinderGeneratorLp ρ D p V g hG) (Set.Ici 0) 0:=by
  let s:=Real.sqrt (ρ*(1-ρ))
  let V1:=asepFiniteRangeCylinderSupport D V
  let g1:=asepFiniteRangeCylinderGenerator ρ D p V g
  let V2:=asepFiniteRangeCylinderSupport D V1
  let g2:=asepFiniteRangeCylinderGenerator ρ D p V1 g1
  let M:=actualPalmCylinderUniformBound ρ s V2 g2
  have hM:0≤M:=(norm_nonneg _).trans (actualPalmCylinderUniformBoundEval ρ s V2 g2 (fun _=>false))
  apply hasDerivWithinAt_iff_tendsto.mpr
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro ε hε
  refine ⟨ε/(M+1),by positivity,?_⟩
  intro t ht hdist
  change 0≤t at ht
  rw [Real.dist_eq,sub_zero,abs_of_nonneg ht] at hdist
  rw [Real.dist_eq,sub_zero,sub_zero,Real.norm_eq_abs,abs_of_nonneg ht,asepFiniteRangeHilbertSemigroupRealEq ρ hρ hρ1 D hD p hp t ht,
    asepFiniteRangeHilbertSemigroupRealEq ρ hρ hρ1 D hD p hp 0 le_rfl,asepFiniteRangeHilbertSemigroupZero,ContinuousLinearMap.one_apply]
  rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr ht) (norm_nonneg _))]
  have hq:=asepFiniteRangeHilbertCylinderQuadratic ρ hρ hρ1 D hD p hp hpos V g hG t ht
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

#print axioms asepFiniteRangeHilbertCylinderQuadratic
#print axioms asepFiniteRangeHilbertCylinderDerivative
end
end ASEPTwoPin
