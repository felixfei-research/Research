import ASEPActualBulkCutoffScalarBound
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualBulkCutoffFiberBound (χ1 χ2:ℝ→ℝ) (M1 M2 γ c C R:ℝ)
    (hR:0<R) (hM1:0≤M1) (hM2:0≤M2) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C)
    (hχ1:∀x,0≤χ1 x∧χ1 x≤1) (hχ2:∀x,0≤χ2 x∧χ2 x≤1)
    (hLip1:∀x y,|χ1 x-χ1 y|≤M1*|x-y|) (hLip2:∀x y,|χ2 x-χ2 y|≤M2*|x-y|)
    (n:ℕ) (hn:0<n) (K:ℝ×ℝ) (u:JointDegreeRep (n+1)→ℂ)
    (hK0:|K.1|≤Real.pi) (hK1:|K.2|≤Real.pi) (hK:0<K.1^2+K.2^2)
    (f:Finset Site→ℂ) (hf:actualFiberEnergy n f≠⊤)
    (v:Site) (hv:v≠(0,0)) (hvN:neighbor (0,0) v)
    (hM:actualFiberMass (n+1) (actualCovariantFiber (n+1) (by omega) (fun p=>mFourier p (realToUnitTorus K)) u)≠⊤)
    (hE:actualFiberEnergy (n+1) (actualCovariantFiber (n+1) (by omega) (fun p=>mFourier p (realToUnitTorus K)) u)≠⊤):
    let g:=actualCovariantFiber (n+1) (by omega) (fun p=>mFourier p (realToUnitTorus K)) u
    let r:=√(K.1^2+K.2^2)
    let L:=Real.log (C/r)/c
    let d:=actualDoubleLogCutoff χ1 χ2 γ L R (n+1)-actualDoubleLogCutoff χ1 χ2 γ L R n
    ENNReal.ofReal (‖(d:ℂ)*actualBulkFiberPair n v f g‖^2)≤
      ENNReal.ofReal (8800*(Real.log 3+1/γ+c+|Real.log C|+1)*((M1/2+M2)/R)^2)*
        actualFiberEnergy (n+1) g*actualFiberEnergy n f:=by
  intro g r L d
  have hr:0<r:=Real.sqrt_pos.2 hK
  let A:=actualBulkFiberPair n v f g
  let X:=((n+1:ℕ):ℝ)*Real.log (2+((n+1:ℕ):ℝ)/r)
  let D:=Real.log 3+1/γ+c+|Real.log C|+1
  let W:=(M1/2+M2)/R
  have hA:ENNReal.ofReal (‖A‖^2)≤ENNReal.ofReal (4400*X)*actualFiberEnergy (n+1) g*actualFiberEnergy n f:=by
    have h:=actualBulkPhysicalFiberLog n K u hK0 hK1 hK f hf v hv hvN hM hE
    change ENNReal.ofReal (‖A‖^2)≤_ at h
    have he:4400*((n+1:ℕ):ℝ)*Real.log (2+((n+1:ℕ):ℝ)/r)=4400*X:=by unfold X;ring
    rwa [he] at h
  have hscalar:|d|^2*X≤2*D*W^2:=actualBulkCutoffScalarBound χ1 χ2 M1 M2 γ c C R r hR hM1 hM2 hγ hγ1 hc hC hr hχ1 hχ2 hLip1 hLip2 n hn
  change ENNReal.ofReal (‖(d:ℂ)*A‖^2)≤ENNReal.ofReal (8800*D*W^2)*actualFiberEnergy (n+1) g*actualFiberEnergy n f
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]
  apply (mul_le_mul_left' hA _).trans
  calc
    _=ENNReal.ofReal (|d|^2*(4400*X))*actualFiberEnergy (n+1) g*actualFiberEnergy n f:=by rw [ENNReal.ofReal_mul (sq_nonneg _)];ring
    _≤_:=by
      apply mul_le_mul_right'
      apply mul_le_mul_right'
      apply ENNReal.ofReal_le_ofReal
      nlinarith

#print axioms actualBulkCutoffFiberBound
end
end ASEPTwoPin
