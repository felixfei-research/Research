import ASEPActualPalmGeneratorLinearDegreeNorm
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmReflectRate (p:Fin 4→ℝ) (i:Fin 4):ℝ:=
  if i=0 then p 1 else if i=1 then p 0 else if i=2 then p 3 else p 2

theorem actualPalmReflectRateAbsSum (p:Fin 4→ℝ):
    (∑i:Fin 4,|actualPalmReflectRate p i|)=∑i:Fin 4,|p i|:=by
  rw [Fin.sum_univ_four,Fin.sum_univ_four]
  change |p 1|+|p 0|+|p 3|+|p 2|=|p 0|+|p 1|+|p 2|+|p 3|
  ring

theorem actualPalmReflectedGeneratorRate (ρ:ℝ) (p:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ):
    actualPalmCylinderReflectedGenerator ρ p V g=actualPalmCylinderGenerator ρ (actualPalmReflectRate p) V g:=by
  funext B
  unfold actualPalmCylinderReflectedGenerator actualPalmCylinderGenerator
  rw [Fin.sum_univ_four,Fin.sum_univ_four]
  change (p 0:ℂ)*actualPalmDirectionGenerator ρ V .horizontalReverse g B+
    (p 1:ℂ)*actualPalmDirectionGenerator ρ V .horizontalForward g B+
    (p 2:ℂ)*actualPalmDirectionGenerator ρ V .verticalReverse g B+
    (p 3:ℂ)*actualPalmDirectionGenerator ρ V .verticalForward g B=
    (p 1:ℂ)*actualPalmDirectionGenerator ρ V .horizontalForward g B+
    (p 0:ℂ)*actualPalmDirectionGenerator ρ V .horizontalReverse g B+
    (p 3:ℂ)*actualPalmDirectionGenerator ρ V .verticalForward g B+
    (p 2:ℂ)*actualPalmDirectionGenerator ρ V .verticalReverse g B
  ring

theorem actualPalmReflectedGeneratorLinearDegreeNormSq (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (p:Fin 4→ℝ) (V:Finset Site)
    (m:ℕ) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (hm:actualDegreeAtMost m g):
    actualCylinderCoefficientNormSq (actualPalmCylinderReflectedGenerator ρ p V g)≤
      (26*((m+1:ℕ):ℝ)*(∑j:Fin 4,|p j|))^2*actualCylinderCoefficientNormSq g:=by
  rw [actualPalmReflectedGeneratorRate]
  simpa only [actualPalmReflectRateAbsSum] using actualPalmGeneratorLinearDegreeNormSq ρ hρ hρ1 (actualPalmReflectRate p) V m g hG hm

def actualPalmDegreeGrowthProduct (m:ℕ):ℕ→ℝ
  | 0=>1
  | k+1=>actualPalmDegreeGrowthProduct m k*((m+k+1:ℕ):ℝ)

theorem actualPalmDegreeGrowthProductFactorial (m k:ℕ):
    actualPalmDegreeGrowthProduct m k=((m+k).factorial:ℝ)/(m.factorial:ℝ):=by
  have hm:(m.factorial:ℝ)≠0:=by exact_mod_cast (Nat.factorial_ne_zero m)
  induction k with
  | zero=>simp [actualPalmDegreeGrowthProduct,hm]
  | succ k ih=>
    rw [actualPalmDegreeGrowthProduct,ih,show m+(k+1)=m+k+1 by omega,Nat.factorial_succ]
    push_cast
    field_simp

theorem actualPalmCylinderIteratedNormSq (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (p:Fin 4→ℝ) (V:Finset Site)
    (m:ℕ) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (hm:actualDegreeAtMost m g) (k:ℕ):
    actualCylinderCoefficientNormSq (actualPalmCylinderIterate ρ p V g k).2≤
      ((26*(∑j:Fin 4,|p j|))^k*actualPalmDegreeGrowthProduct m k)^2*actualCylinderCoefficientNormSq g:=by
  let C:ℝ:=26*(∑j:Fin 4,|p j|)
  induction k with
  | zero=>simp [actualPalmCylinderIterate,actualPalmDegreeGrowthProduct]
  | succ k ih=>
    let u:=actualPalmCylinderIterate ρ p V g k
    have hu:=actualPalmCylinderIterateSupportDegree ρ p V m g hG hm k
    change (∀B,¬B⊆u.1→u.2 B=0)∧actualDegreeAtMost (m+k) u.2 at hu
    change actualCylinderCoefficientNormSq (actualPalmCylinderGenerator ρ p u.1 u.2)≤
      (C^(k+1)*actualPalmDegreeGrowthProduct m (k+1))^2*actualCylinderCoefficientNormSq g
    calc
      _≤(26*((m+k+1:ℕ):ℝ)*(∑j:Fin 4,|p j|))^2*actualCylinderCoefficientNormSq u.2:=
        actualPalmGeneratorLinearDegreeNormSq ρ hρ hρ1 p u.1 (m+k) u.2 hu.1 hu.2
      _≤(26*((m+k+1:ℕ):ℝ)*(∑j:Fin 4,|p j|))^2*
        ((C^k*actualPalmDegreeGrowthProduct m k)^2*actualCylinderCoefficientNormSq g):=
          mul_le_mul_of_nonneg_left ih (sq_nonneg _)
      _=_:=by rw [pow_succ,actualPalmDegreeGrowthProduct];unfold C;ring

theorem actualPalmCylinderIteratedFactorialNormSq (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (p:Fin 4→ℝ) (V:Finset Site)
    (m:ℕ) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (hm:actualDegreeAtMost m g) (k:ℕ):
    actualCylinderCoefficientNormSq (actualPalmCylinderIterate ρ p V g k).2≤
      ((26*(∑j:Fin 4,|p j|))^k*((m+k).factorial:ℝ)/(m.factorial:ℝ))^2*actualCylinderCoefficientNormSq g:=by
  simpa only [actualPalmDegreeGrowthProductFactorial,mul_div_assoc] using actualPalmCylinderIteratedNormSq ρ hρ hρ1 p V m g hG hm k

#print axioms actualPalmReflectedGeneratorLinearDegreeNormSq
#print axioms actualPalmCylinderIteratedFactorialNormSq
end
end ASEPTwoPin
