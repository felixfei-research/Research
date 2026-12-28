import ASEPActualPalmScalarAnalyticRange
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmCylinderLp (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0):GlobalCloudL2:=
  ⟨g,memℓp_gen (by
    simpa using (summable_of_ne_finset_zero (s:=V.powerset) (f:=fun B=>‖g B‖^2) (by
      intro B hB; change ‖g B‖^2=0;rw [hG B (fun h=>hB (Finset.mem_powerset.mpr h)),norm_zero];norm_num)))⟩

theorem actualPalmCylinderLpNormSq (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0):
    ‖actualPalmCylinderLp V g hG‖^2=actualCylinderCoefficientNormSq g:=by
  simpa [actualCylinderCoefficientNormSq,actualPalmCylinderLp] using lp.norm_rpow_eq_tsum
    (by norm_num:0<(2:ℝ≥0∞).toReal) (actualPalmCylinderLp V g hG)

def actualPalmCylinderIterateLp (ρ:ℝ) (p:Fin 4→ℝ) (V:Finset Site)
    (m:ℕ) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (hm:actualDegreeAtMost m g) (k:ℕ):GlobalCloudL2:=
  actualPalmCylinderLp _ _ (actualPalmCylinderIterateSupportDegree ρ p V m g hG hm k).1

theorem actualPalmCylinderIterateLpFactorialNorm (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (p:Fin 4→ℝ) (V:Finset Site)
    (m:ℕ) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (hm:actualDegreeAtMost m g) (k:ℕ):
    ‖actualPalmCylinderIterateLp ρ p V m g hG hm k‖≤
      ((26*(∑j:Fin 4,|p j|))^k*((m+k).factorial:ℝ)/(m.factorial:ℝ))*‖actualPalmCylinderLp V g hG‖:=by
  have h:=actualPalmCylinderIteratedFactorialNormSq ρ hρ hρ1 p V m g hG hm k
  rw [←actualPalmCylinderLpNormSq V g hG,←actualPalmCylinderLpNormSq _ _ (actualPalmCylinderIterateSupportDegree ρ p V m g hG hm k).1] at h
  unfold actualPalmCylinderIterateLp
  have hR:0≤((26*(∑j:Fin 4,|p j|))^k*((m+k).factorial:ℝ)/(m.factorial:ℝ))*‖actualPalmCylinderLp V g hG‖:=by
    have hs:0≤∑j:Fin 4,|p j|:=Finset.sum_nonneg (fun j _=>abs_nonneg _)
    positivity
  apply nonneg_le_nonneg_of_sq_le_sq hR
  have h2:=h
  nlinarith [h2]

#print axioms actualPalmCylinderLpNormSq
#print axioms actualPalmCylinderIterateLpFactorialNorm
end
end ASEPTwoPin
