import ASEPActualPalmTrueHilbertCylinderUpper
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmReferenceEnergyFinite (n:ℕ) (f:GlobalCloudL2):complexExchangeEnergy n f≠⊤:=by
  have hf:Summable fun B:Finset Site=>‖f B‖^2:=by simpa using (lp.memℓp f).summable (by norm_num:0<(2:ℝ≥0∞).toReal)
  have hM:homogeneousSqMass n f≤ENNReal.ofReal (‖f‖^2):=by
    rw [show ‖f‖^2=∑'B:Finset Site,‖f B‖^2 by simpa using lp.norm_rpow_eq_tsum (by norm_num:0<(2:ℝ≥0∞).toReal) f,
      ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hf]
    unfold homogeneousSqMass;apply ENNReal.tsum_le_tsum;intro B;split_ifs <;> simp
  have h:complexExchangeEnergy n f≤(32*n:ℕ)*ENNReal.ofReal (‖f‖^2):=
    (actualReferenceEnergy_le_mass n f).trans (mul_le_mul_left' hM _)
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) h

theorem actualPalmReferenceEnergyDegreeRestriction (n:ℕ) (g:Finset Site→ℂ):
    complexExchangeEnergy n (actualCloudDegreeRestriction g n)=complexExchangeEnergy n g:=by
  unfold complexExchangeEnergy
  apply tsum_congr;intro e
  split_ifs with he
  · simp [actualCloudDegreeRestriction,he.2,swapSet_card]
  · rfl

theorem actualPalmReferenceEnergyContinuous (n:ℕ):
    Continuous (fun f:GlobalCloudL2=>complexExchangeEnergy n f):=by
  have he: (fun f:GlobalCloudL2=>complexExchangeEnergy n f)=
      (fun f:GlobalCloudL2=>ENNReal.ofReal (2*(inner ℂ f (actualReferenceQ0Operator n f)).re)):=by
    funext f
    change _=ENNReal.ofReal (2*(inner ℂ f (actualReferenceQ0Vec n f)).re)
    rw [actualReferenceQ0Inner_energy,ENNReal.ofReal_toReal (actualPalmReferenceEnergyFinite n f)]
  rw [he]
  exact ENNReal.continuous_ofReal.comp (continuous_const.mul (Complex.continuous_re.comp (continuous_id.inner (actualReferenceQ0Operator n).continuous)))

def actualPalmFiniteDegreeWeightedReference (m:ℕ) (g:Finset Site→ℂ):ℝ≥0∞:=
  ∑n∈Finset.range (m+1),((n+1:ℕ):ℝ≥0∞)*complexExchangeEnergy n g

theorem actualPalmFiniteDegreeWeightedReferenceEq (m:ℕ) (g:Finset Site→ℂ) (hg:actualDegreeAtMost m g):
    actualPalmFiniteDegreeWeightedReference m g=
      ∑'n:ℕ,((n+1:ℕ):ℝ≥0∞)*complexExchangeEnergy n (actualCloudDegreeRestriction g n):=by
  unfold actualPalmFiniteDegreeWeightedReference
  simp_rw [actualPalmReferenceEnergyDegreeRestriction]
  symm
  apply tsum_eq_sum
  intro n hn
  have hnm:m<n:=by simpa only [Finset.mem_range,not_lt] using hn
  have hz:complexExchangeEnergy n g=0:=by
    unfold complexExchangeEnergy
    simp_rw [show (fun e:(Site×Site)×Finset Site=>if neighbor e.1.1 e.1.2 ∧ e.2.card=n then
      ENNReal.ofReal (‖g e.2-g (swapSet e.1.1 e.1.2 e.2)‖^2) else 0)=(fun _=>0) from funext (fun e=>by
        split_ifs with he
        · rw [hg e.2 (he.2.symm ▸ hnm),hg (swapSet e.1.1 e.1.2 e.2) (by rw [swapSet_card,he.2];exact hnm),sub_self,norm_zero];norm_num
        · rfl)]
    simp
  rw [hz,mul_zero]

theorem actualPalmFiniteDegreeWeightedReferenceContinuous (m:ℕ):
    Continuous (fun f:GlobalCloudL2=>actualPalmFiniteDegreeWeightedReference m f):=by
  unfold actualPalmFiniteDegreeWeightedReference
  apply continuous_finset_sum;intro n _
  exact (ENNReal.continuous_const_mul (ENNReal.natCast_ne_top (n+1))).comp (actualPalmReferenceEnergyContinuous n)

#print axioms actualPalmReferenceEnergyContinuous
#print axioms actualPalmFiniteDegreeWeightedReferenceEq
#print axioms actualPalmFiniteDegreeWeightedReferenceContinuous
end
end ASEPTwoPin
