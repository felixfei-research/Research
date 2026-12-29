import ASEPActualPalmMarkedBoundedOperator
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

local instance : IsScalarTower ℂ (ActualPalmMarkedBoundedObservable→L[ℂ]ActualPalmMarkedBoundedObservable) (ActualPalmMarkedBoundedObservable→L[ℂ]ActualPalmMarkedBoundedObservable) where
  smul_assoc c A B:=by
    ext F η
    rfl

local instance : SMulCommClass ℂ (ActualPalmMarkedBoundedObservable→L[ℂ]ActualPalmMarkedBoundedObservable) (ActualPalmMarkedBoundedObservable→L[ℂ]ActualPalmMarkedBoundedObservable) where
  smul_comm c A B:=by
    ext F η
    change (c • A (B F)) η = (A (c • B F)) η
    rw [map_smul]

def actualPalmMarkedBoundedFiniteSemigroup (p:Fin 4→ℝ) (hp:∀i,0≤p i) (S:Fin 4→Finset Site) (t:ℝ):
    ActualPalmMarkedBoundedObservable→L[ℂ]ActualPalmMarkedBoundedObservable:=
  (Real.exp (-(actualPalmFiniteArrowRate p S*t)):ℂ) • NormedSpace.exp ℂ ((t:ℂ) • actualPalmMarkedBoundedArrow p hp S)

theorem actualPalmMarkedBoundedFiniteSemigroupAdd (p:Fin 4→ℝ) (hp:∀i,0≤p i) (S:Fin 4→Finset Site) (t u:ℝ):
    actualPalmMarkedBoundedFiniteSemigroup p hp S (t+u)=
      actualPalmMarkedBoundedFiniteSemigroup p hp S t*actualPalmMarkedBoundedFiniteSemigroup p hp S u:=by
  let B:=actualPalmMarkedBoundedArrow p hp S
  let R:=actualPalmFiniteArrowRate p S
  have hc:Commute ((t:ℂ) • B) ((u:ℂ) • B):=(Commute.refl B).smul_left _ |>.smul_right _
  unfold actualPalmMarkedBoundedFiniteSemigroup
  change (Real.exp (-(R*(t+u))):ℂ) • NormedSpace.exp ℂ (((t+u:ℝ):ℂ) • B)=_
  rw [Complex.ofReal_add,show ((t:ℂ)+(u:ℂ)) • B=(t:ℂ) • B+(u:ℂ) • B from by ext F η;change ((t:ℂ)+(u:ℂ))*B F η=(t:ℂ)*B F η+(u:ℂ)*B F η;ring,NormedSpace.exp_add_of_commute hc,smul_mul_smul]
  rw [←Complex.ofReal_mul,←Real.exp_add]
  congr 2
  unfold R
  ring

theorem actualPalmMarkedBoundedFiniteSemigroupApply (p:Fin 4→ℝ) (hp:∀i,0≤p i) (S:Fin 4→Finset Site) (t:ℝ)
    (F:ActualPalmMarkedBoundedObservable) (η:ActualPalmMarkedState):
    actualPalmMarkedBoundedFiniteSemigroup p hp S t F η=actualPalmMarkedArrowPoisson p S F t η:=by
  let B:=actualPalmMarkedBoundedArrow p hp S
  let A:= (t:ℂ) • B
  let E:=ActualPalmMarkedBoundedObservable
  let φ: (E→L[ℂ]E)→L[ℂ]ℂ := (actualPalmMarkedBoundedEval η).comp ((ContinuousLinearMap.apply ℂ E) F)
  have hφ:∀T:E→L[ℂ]E,φ T=T F η:=fun T=>rfl
  have hs:Summable (fun n:ℕ=>(n.factorial:ℂ)⁻¹ • A^n):=by
    convert NormedSpace.expSeries_summable (𝕂:=ℂ) (𝔸:=E→L[ℂ]E) A using 1
    funext n
    simp [NormedSpace.expSeries]
  unfold actualPalmMarkedBoundedFiniteSemigroup actualPalmMarkedArrowPoisson
  change (Real.exp (-(actualPalmFiniteArrowRate p S*t)):ℂ)*φ (NormedSpace.exp ℂ A)=_
  rw [NormedSpace.exp_eq_tsum,φ.map_tsum hs]
  congr 1
  apply tsum_congr
  intro n
  rw [hφ,smul_pow]
  change (n.factorial:ℂ)⁻¹*((t:ℂ)^n*((B^n) F η))=_
  have h:=congrFun (actualPalmMarkedBoundedArrowPower p hp S F n) η
  change ((B^n) F) η=actualPalmMarkedArrowIterate p S F n η at h
  rw [h]
  push_cast
  ring

#print axioms actualPalmMarkedBoundedFiniteSemigroupAdd
#print axioms actualPalmMarkedBoundedFiniteSemigroupApply
end
end ASEPTwoPin
