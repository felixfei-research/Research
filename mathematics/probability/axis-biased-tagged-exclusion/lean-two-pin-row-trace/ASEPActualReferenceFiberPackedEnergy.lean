import ASEPActualReferenceFiberInnerExact
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

abbrev ActualReferenceFiberEnergyLp (n:ℕ):=lp (fun _:(JointDegreeRep n ⊕ ActualReferenceFiberBase n)=>ℂ) 2

def actualReferenceFiberPackedCoeff (n:ℕ) (lam a:ℝ) (f:Finset Site→ℂ):
    JointDegreeRep n ⊕ ActualReferenceFiberBase n→ℂ:=
  Sum.elim (fun A=>(Real.sqrt lam:ℂ)*f A.val.val.val)
    (fun e=>(Real.sqrt (a/2):ℂ)*(f e.val.val.2-f (swapSet e.val.val.1.1 e.val.val.1.2 e.val.val.2)))

theorem actualReferenceFiberMass_summable (n:ℕ) (f:Finset Site→ℂ) (hf:actualFiberMass n f≠⊤):
    Summable fun A:JointDegreeRep n=>‖f A.val.val.val‖^2:=by
  have h:=ENNReal.summable_toReal hf
  unfold actualFiberMass at hf
  have h':Summable fun A:JointDegreeRep n=>(ENNReal.ofReal (‖f A.val.val.val‖^2)).toReal:=ENNReal.summable_toReal hf
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using h'

theorem actualReferenceFiberGradient_summable (n:ℕ) (f:Finset Site→ℂ) (hf:actualFiberEnergy n f≠⊤):
    Summable fun e:ActualReferenceFiberBase n=>‖f e.val.val.2-f (swapSet e.val.val.1.1 e.val.val.1.2 e.val.val.2)‖^2:=by
  rw [←actualReferenceFiberBaseGradient] at hf
  have h:=ENNReal.summable_toReal hf
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using h

theorem actualReferenceFiberPackedCoeff_summable (n:ℕ) (lam a:ℝ) (f:Finset Site→ℂ)
    (hfM:actualFiberMass n f≠⊤) (hfE:actualFiberEnergy n f≠⊤):
    Summable fun i=>‖actualReferenceFiberPackedCoeff n lam a f i‖^2:=by
  apply Summable.sum
  · change Summable fun A:JointDegreeRep n=>‖(Real.sqrt lam:ℂ)*f A.val.val.val‖^2
    simp_rw [norm_mul,mul_pow]
    exact (actualReferenceFiberMass_summable n f hfM).mul_left _
  · change Summable fun e:ActualReferenceFiberBase n=>‖(Real.sqrt (a/2):ℂ)*(f e.val.val.2-f (swapSet e.val.val.1.1 e.val.val.1.2 e.val.val.2))‖^2
    simp_rw [norm_mul,mul_pow]
    exact (actualReferenceFiberGradient_summable n f hfE).mul_left _

def actualReferenceFiberPacked (n:ℕ) (lam a:ℝ) (f:Finset Site→ℂ) (hfM:actualFiberMass n f≠⊤) (hfE:actualFiberEnergy n f≠⊤):
    ActualReferenceFiberEnergyLp n:=
  ⟨actualReferenceFiberPackedCoeff n lam a f,memℓp_gen (by simpa using actualReferenceFiberPackedCoeff_summable n lam a f hfM hfE)⟩

theorem actualReferenceFiberPackedNorm_sq (n:ℕ) (lam a:ℝ) (hlam:0≤lam) (ha:0≤a) (f:Finset Site→ℂ)
    (hfM:actualFiberMass n f≠⊤) (hfE:actualFiberEnergy n f≠⊤):
    ‖actualReferenceFiberPacked n lam a f hfM hfE‖^2=lam*(actualFiberMass n f).toReal+(a/2)*(actualFiberEnergy n f).toReal:=by
  let F:=actualReferenceFiberPacked n lam a f hfM hfE
  have hnorm:‖F‖^2=∑'i:JointDegreeRep n ⊕ ActualReferenceFiberBase n,‖F i‖^2:=by
    simpa using lp.norm_rpow_eq_tsum (by norm_num:0<(2:ℝ≥0∞).toReal) F
  have hM:=actualReferenceFiberMass_summable n f hfM
  have hE:=actualReferenceFiberGradient_summable n f hfE
  have hp:Summable (fun A:JointDegreeRep n=>‖(Real.sqrt lam:ℂ)*f A.val.val.val‖^2):=by
    simp_rw [norm_mul,mul_pow]; exact hM.mul_left _
  have hq:Summable (fun e:ActualReferenceFiberBase n=>‖(Real.sqrt (a/2):ℂ)*(f e.val.val.2-f (swapSet e.val.val.1.1 e.val.val.1.2 e.val.val.2))‖^2):=by
    simp_rw [norm_mul,mul_pow];exact hE.mul_left _
  change ‖F‖^2=_
  rw [hnorm,tsum_sum (f:=fun i=>‖F i‖^2) hp hq]
  change (∑'A:JointDegreeRep n,‖(Real.sqrt lam:ℂ)*f A.val.val.val‖^2)+
    (∑'e:ActualReferenceFiberBase n,‖(Real.sqrt (a/2):ℂ)*(f e.val.val.2-f (swapSet e.val.val.1.1 e.val.val.1.2 e.val.val.2))‖^2)=_
  simp_rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hlam,Real.sq_sqrt (by positivity:0≤a/2)]
  rw [tsum_mul_left,tsum_mul_left]
  have hm:(actualFiberMass n f).toReal=∑'A:JointDegreeRep n,‖f A.val.val.val‖^2:=by
    unfold actualFiberMass
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hM,ENNReal.toReal_ofReal (tsum_nonneg (fun _=>sq_nonneg _))]
  have he:(actualFiberEnergy n f).toReal=∑'e:ActualReferenceFiberBase n,‖f e.val.val.2-f (swapSet e.val.val.1.1 e.val.val.1.2 e.val.val.2)‖^2:=by
    rw [←actualReferenceFiberBaseGradient,←ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hE,ENNReal.toReal_ofReal (tsum_nonneg (fun _=>sq_nonneg _))]
  rw [hm,he]

#print axioms actualReferenceFiberPackedNorm_sq
end
end ASEPTwoPin
