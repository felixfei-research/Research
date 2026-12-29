import ASEPFiniteRangeGeneratorMatrixRepresentation
import ASEPActualPalmGeneratorLinearDegreeNorm
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem asepFiniteRangeGeneratorLinearDegreeNormSq (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (S:Finset Site) (hS:∀z∈S,z≠0) (p:Site→ℝ) (V:Finset Site)
    (m:ℕ) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (hm:actualDegreeAtMost m g):
    actualCylinderCoefficientNormSq (asepFiniteRangeCylinderGenerator ρ S p V g)≤
      (26*((m+1:ℕ):ℝ)*(∑j∈S,|p j|))^2*actualCylinderCoefficientNormSq g:=by
  let U:=(asepFiniteRangeCylinderSupport S V).powerset.filter (fun B=>B.card≤m+1)
  let W:=V.powerset.filter (fun B=>B.card≤m)
  let Λ:ℝ:=∑j∈S,|p j|
  let L:ℝ:=26*((m+1:ℕ):ℝ)*Λ
  have hΛ:0≤Λ:=Finset.sum_nonneg (fun j _=>abs_nonneg _)
  have hL:0≤L:=by unfold L;positivity
  rw [actualCylinderNormSqFiniteDegree (asepFiniteRangeCylinderSupport S V) (m+1) _
    (asepFiniteRangeCylinderGeneratorSupport ρ S p V g hG) (asepFiniteRangeCylinderGeneratorDegreeBound ρ S hS p V m g hm),
    actualCylinderNormSqFiniteDegree V m g hG hm]
  change (∑B∈U,‖asepFiniteRangeCylinderGenerator ρ S p V g B‖^2)≤L^2*(∑C∈W,‖g C‖^2)
  simp_rw [asepFiniteRangeGeneratorMatrixRepresentationDegree ρ S hS p V g hG m hm]
  have hrow:∀B∈U,∑C∈W,‖asepFiniteRangeGeneratorMatrix ρ S p B C‖≤L:=by
    intro B hB
    have hcard:B.card≤m+1:=(Finset.mem_filter.mp hB).2
    have hc:(B.card:ℝ)≤((m+1:ℕ):ℝ):=by exact_mod_cast hcard
    have hm1:(1:ℝ)≤((m+1:ℕ):ℝ):=by exact_mod_cast (Nat.succ_pos m)
    exact (asepFiniteRangeGeneratorMatrixRowBound ρ hρ hρ1 S hS p W B).trans (mul_le_mul_of_nonneg_right (by linarith) hΛ)
  have hcol:∀C∈W,∑B∈U,‖asepFiniteRangeGeneratorMatrix ρ S p B C‖≤L:=by
    intro C hC
    have hcard:C.card≤m:=(Finset.mem_filter.mp hC).2
    have hc:(C.card:ℝ)≤((m+1:ℕ):ℝ):=by exact_mod_cast (hcard.trans (Nat.le_succ m))
    have hm1:(1:ℝ)≤((m+1:ℕ):ℝ):=by exact_mod_cast (Nat.succ_pos m)
    exact (asepFiniteRangeGeneratorMatrixColumnBound ρ hρ hρ1 S hS p U C).trans (mul_le_mul_of_nonneg_right (by linarith) hΛ)
  simpa [pow_two] using actualFiniteComplexSchur U W (asepFiniteRangeGeneratorMatrix ρ S p) g L L hL hL hrow hcol

#print axioms asepFiniteRangeGeneratorLinearDegreeNormSq
end
end ASEPTwoPin
