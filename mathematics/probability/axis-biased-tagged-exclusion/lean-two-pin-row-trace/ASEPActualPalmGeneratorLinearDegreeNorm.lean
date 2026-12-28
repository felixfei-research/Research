import ASEPActualPalmGeneratorMatrixRepresentation
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualCylinderCoefficientNormSq (g:Finset Site→ℂ):ℝ:=∑'B:Finset Site,‖g B‖^2

theorem actualCylinderNormSqFiniteDegree (V:Finset Site) (m:ℕ) (g:Finset Site→ℂ)
    (hG:∀B,¬B⊆V→g B=0) (hm:actualDegreeAtMost m g):
    actualCylinderCoefficientNormSq g=∑B∈V.powerset.filter (fun B=>B.card≤m),‖g B‖^2:=by
  unfold actualCylinderCoefficientNormSq
  apply tsum_eq_sum
  intro B hB
  by_cases h:B⊆V
  · have h':¬B.card≤m:=fun hh=>hB (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h,hh⟩)
    rw [hm B (by omega),norm_zero,zero_pow (by norm_num)]
  · rw [hG B h,norm_zero,zero_pow (by norm_num)]

theorem actualPalmGeneratorLinearDegreeNormSq (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (p:Fin 4→ℝ) (V:Finset Site)
    (m:ℕ) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (hm:actualDegreeAtMost m g):
    actualCylinderCoefficientNormSq (actualPalmCylinderGenerator ρ p V g)≤
      (26*((m+1:ℕ):ℝ)*(∑j:Fin 4,|p j|))^2*actualCylinderCoefficientNormSq g:=by
  let U:=(actualPalmCylinderSupport V).powerset.filter (fun B=>B.card≤m+1)
  let W:=V.powerset.filter (fun B=>B.card≤m)
  let Λ:ℝ:=∑j:Fin 4,|p j|
  let L:ℝ:=26*((m+1:ℕ):ℝ)*Λ
  have hΛ:0≤Λ:=Finset.sum_nonneg (fun j _=>abs_nonneg _)
  have hL:0≤L:=by unfold L;positivity
  rw [actualCylinderNormSqFiniteDegree (actualPalmCylinderSupport V) (m+1) _
    (actualPalmCylinderGeneratorSupport ρ p V g hG) (actualPalmCylinderGeneratorDegreeBound ρ p V m g hm),
    actualCylinderNormSqFiniteDegree V m g hG hm]
  change (∑B∈U,‖actualPalmCylinderGenerator ρ p V g B‖^2)≤L^2*(∑C∈W,‖g C‖^2)
  simp_rw [actualPalmGeneratorMatrixRepresentationDegree ρ p V g hG m hm]
  have hrow:∀B∈U,∑C∈W,‖actualPalmGeneratorMatrix ρ p B C‖≤L:=by
    intro B hB
    have hcard:B.card≤m+1:=(Finset.mem_filter.mp hB).2
    have hc:(B.card:ℝ)≤((m+1:ℕ):ℝ):=by exact_mod_cast hcard
    have hm1:(1:ℝ)≤((m+1:ℕ):ℝ):=by exact_mod_cast (Nat.succ_pos m)
    exact (actualPalmGeneratorMatrixRowBound ρ hρ hρ1 p W B).trans (mul_le_mul_of_nonneg_right (by linarith) hΛ)
  have hcol:∀C∈W,∑B∈U,‖actualPalmGeneratorMatrix ρ p B C‖≤L:=by
    intro C hC
    have hcard:C.card≤m:=(Finset.mem_filter.mp hC).2
    have hc:(C.card:ℝ)≤((m+1:ℕ):ℝ):=by exact_mod_cast (hcard.trans (Nat.le_succ m))
    have hm1:(1:ℝ)≤((m+1:ℕ):ℝ):=by exact_mod_cast (Nat.succ_pos m)
    exact (actualPalmGeneratorMatrixColumnBound ρ hρ hρ1 p U C).trans (mul_le_mul_of_nonneg_right (by linarith) hΛ)
  simpa [pow_two] using actualFiniteComplexSchur U W (actualPalmGeneratorMatrix ρ p) g L L hL hL hrow hcol

#print axioms actualPalmGeneratorLinearDegreeNormSq
end
end ASEPTwoPin
