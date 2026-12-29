import ASEPActualPalmResidualFixedSourceResolvent
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmSymmetricRate (p:Fin 4→ℝ):Fin 4→ℝ:=fun i=>(p i+actualPalmReflectRate p i)/2

theorem actualPalmSymmetricRateNonneg (p:Fin 4→ℝ) (hp:∀i,0≤p i):∀i,0≤actualPalmSymmetricRate p i:=by
  intro i
  exact div_nonneg (add_nonneg (hp i) (actualPalmReflectRateNonneg p hp i)) (by norm_num)

theorem actualPalmSymmetricRateReflect (p:Fin 4→ℝ):
    actualPalmReflectRate (actualPalmSymmetricRate p)=actualPalmSymmetricRate p:=by
  funext i
  fin_cases i <;> simp [actualPalmSymmetricRate,actualPalmReflectRate] <;> ring

theorem actualPalmSymmetricRateSum (p:Fin 4→ℝ):
    (∑i:Fin 4,actualPalmSymmetricRate p i)=∑i:Fin 4,p i:=by
  rw [Fin.sum_univ_four,Fin.sum_univ_four]
  simp [actualPalmSymmetricRate,actualPalmReflectRate]
  ring

theorem actualPalmCylinderSymmetricGeneratorAverage (ρ:ℝ) (p:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0):
    actualPalmCylinderGeneratorLp ρ (actualPalmSymmetricRate p) V g hg=
      (1/2:ℂ) • (actualPalmCylinderGeneratorLp ρ p V g hg+
        actualPalmCylinderGeneratorLp ρ (actualPalmReflectRate p) V g hg):=by
  apply lp.ext
  funext B
  change actualPalmCylinderGenerator ρ (actualPalmSymmetricRate p) V g B=
    (1/2:ℂ)*(actualPalmCylinderGenerator ρ p V g B+actualPalmCylinderGenerator ρ (actualPalmReflectRate p) V g B)
  unfold actualPalmCylinderGenerator actualPalmSymmetricRate
  rw [←Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

theorem actualPalmCylinderSymmetricTrueEnergy (ρ:ℝ) (p:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0):
    actualPalmGraphEnergy (actualPalmCylinderLp V g hg,actualPalmCylinderGeneratorLp ρ (actualPalmSymmetricRate p) V g hg)=
    actualPalmGraphEnergy (actualPalmCylinderLp V g hg,actualPalmCylinderGeneratorLp ρ p V g hg):=by
  let u:=actualPalmCylinderLp V g hg
  let v:=actualPalmCylinderGeneratorLp ρ p V g hg
  let w:=actualPalmCylinderGeneratorLp ρ (actualPalmReflectRate p) V g hg
  have hAdj:inner ℂ u v=inner ℂ w u:=actualPalmCylinderLpAdjoint ρ p V V g g hg hg
  have hRe:(inner ℂ u v).re=(inner ℂ u w).re:=by
    rw [hAdj]
    have h:=congrArg Complex.re (inner_conj_symm (𝕜:=ℂ) u w)
    change (star (inner ℂ w u)).re=(inner ℂ u w).re at h
    simpa only [Complex.star_def,Complex.conj_re] using h
  unfold actualPalmGraphEnergy
  rw [actualPalmCylinderSymmetricGeneratorAverage,inner_smul_right,inner_add_right]
  change -((1/2:ℂ)*(inner ℂ u v+inner ℂ u w)).re=-(inner ℂ u v).re
  simp [Complex.mul_re]
  linarith

theorem actualPalmSymmetricClosedGraphAdjoint (ρ:ℝ) (p:Fin 4→ℝ)
    (a b:GlobalCloudL2×GlobalCloudL2)
    (ha:a∈(actualPalmCylinderGraph ρ (actualPalmSymmetricRate p)).topologicalClosure)
    (hb:b∈(actualPalmCylinderGraph ρ (actualPalmSymmetricRate p)).topologicalClosure):
    inner ℂ a.1 b.2=inner ℂ a.2 b.1:=by
  apply actualPalmClosedCylinderGraphAdjointPair ρ (actualPalmSymmetricRate p) a b _ hb
  rwa [actualPalmSymmetricRateReflect]

#print axioms actualPalmSymmetricRateReflect
#print axioms actualPalmCylinderSymmetricGeneratorAverage
#print axioms actualPalmCylinderSymmetricTrueEnergy
#print axioms actualPalmSymmetricClosedGraphAdjoint
end
end ASEPTwoPin
