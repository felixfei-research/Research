import ASEPActualPalmCylinderRealProjection
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section

def actualPalmRealLp {ι:Type*} (f:lp (fun _:ι=>ℂ) 2):lp (fun _:ι=>ℂ) 2:=
  ⟨actualPalmRealCoeffMap∘f,memℓp_gen (by
    have hs:Summable fun i=>‖f i‖^2:=by simpa using (lp.memℓp f).summable (by norm_num:0<(2:ℝ≥0∞).toReal)
    apply Summable.of_nonneg_of_le (fun _=>by positivity) _ hs
    intro i
    simpa [actualPalmRealCoeffMap,Complex.norm_real,Real.norm_eq_abs,ENNReal.toReal_ofNat,Real.rpow_two] using
      (sq_le_sq₀ (abs_nonneg (f i).re) (norm_nonneg _)).mpr (Complex.abs_re_le_norm (f i)))⟩

theorem actualPalmRealLpNormLE {ι:Type*} (f:lp (fun _:ι=>ℂ) 2):‖actualPalmRealLp f‖≤‖f‖:=by
  have hs:Summable fun i=>‖f i‖^2:=by simpa using (lp.memℓp f).summable (by norm_num:0<(2:ℝ≥0∞).toReal)
  have ht:Summable fun i=>‖actualPalmRealLp f i‖^2:=by simpa using (lp.memℓp (actualPalmRealLp f)).summable (by norm_num:0<(2:ℝ≥0∞).toReal)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [show ‖actualPalmRealLp f‖^2=∑'i,‖actualPalmRealLp f i‖^2 by simpa using lp.norm_rpow_eq_tsum (by norm_num:0<(2:ℝ≥0∞).toReal) (actualPalmRealLp f),
      show ‖f‖^2=∑'i,‖f i‖^2 by simpa using lp.norm_rpow_eq_tsum (by norm_num:0<(2:ℝ≥0∞).toReal) f]
  apply ht.tsum_le_tsum _ hs
  intro i
  change ‖actualPalmRealCoeffMap (f i)‖^2≤‖f i‖^2
  simpa [actualPalmRealCoeffMap,Complex.norm_real,Real.norm_eq_abs] using
    (sq_le_sq₀ (abs_nonneg (f i).re) (norm_nonneg _)).mpr (Complex.abs_re_le_norm (f i))

theorem actualPalmRealLpSub {ι:Type*} (f g:lp (fun _:ι=>ℂ) 2):
    actualPalmRealLp (f-g)=actualPalmRealLp f-actualPalmRealLp g:=by
  apply lp.ext
  funext i
  rw [lp.coeFn_sub,Pi.sub_apply]
  change actualPalmRealCoeffMap ((f-g) i)=actualPalmRealCoeffMap (f i)-actualPalmRealCoeffMap (g i)
  rw [lp.coeFn_sub,Pi.sub_apply]
  simp [actualPalmRealCoeffMap,Complex.sub_re]

theorem actualPalmRealLpLipschitz {ι:Type*}:LipschitzWith 1 (actualPalmRealLp (ι:=ι)):=by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm,←actualPalmRealLpSub]
  exact actualPalmRealLpNormLE _

theorem actualPalmRealLpCylinder (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0):
    actualPalmRealLp (actualPalmCylinderLp V g hg)=actualPalmCylinderLp V (actualPalmRealCoeffMap∘g) (actualPalmCylinderRealCoeffSupport V g hg):=by
  apply lp.ext;rfl

theorem actualPalmRealLpCylinderGenerator (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (V:Finset Site)
    (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0):
    actualPalmRealLp (actualPalmCylinderGeneratorLp ρ p V g hg)=
      actualPalmCylinderGeneratorLp ρ p V (actualPalmRealCoeffMap∘g) (actualPalmCylinderRealCoeffSupport V g hg):=by
  apply lp.ext
  change actualPalmRealCoeffMap∘actualPalmCylinderGenerator ρ p V g=actualPalmCylinderGenerator ρ p V (actualPalmRealCoeffMap∘g)
  exact (actualPalmCylinderRealCoeffGenerator ρ hρ hρ1 p V g hg).symm

#print axioms actualPalmRealLp
#print axioms actualPalmRealLpNormLE
#print axioms actualPalmRealLpSub
#print axioms actualPalmRealLpLipschitz
#print axioms actualPalmRealLpCylinder
#print axioms actualPalmRealLpCylinderGenerator
end
end ASEPTwoPin
