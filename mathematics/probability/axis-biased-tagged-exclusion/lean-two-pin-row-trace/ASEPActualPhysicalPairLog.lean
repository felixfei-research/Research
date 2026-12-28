import ASEPActualFiberGreenLogFactor
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualPhysicalPairLog (n:ℕ) (hn:0<n) (K:ℝ×ℝ) (u:JointDegreeRep n→ℂ)
    (hK0:|K.1|≤Real.pi) (hK1:|K.2|≤Real.pi) (hK:0<K.1^2+K.2^2)
    (hM:actualFiberMass n (actualCovariantFiber n hn (fun p=>mFourier p (realToUnitTorus K)) u)≠⊤)
    (hE:actualFiberEnergy n (actualCovariantFiber n hn (fun p=>mFourier p (realToUnitTorus K)) u)≠⊤)
    (v:Site) (hv:v≠(0,0)):
    actualFiberPairSq n (actualCovariantFiber n hn (fun p=>mFourier p (realToUnitTorus K)) u) v
      ≤ENNReal.ofReal (4400*(n:ℝ)*Real.log (2+(n:ℝ)/√(K.1^2+K.2^2)))*
        actualFiberEnergy n (actualCovariantFiber n hn (fun p=>mFourier p (realToUnitTorus K)) u):=by
  let χ:=fun p:Fin 2→ℤ=>mFourier p (realToUnitTorus K)
  let f:=actualCovariantFiber n hn χ u
  let M:=actualFiberMass n f
  let E:=actualFiberEnergy n f
  let b:=√(K.1^2+K.2^2)
  let lam:=b^2/(n:ℝ)^2
  have hn':0<(n:ℝ):=by exact_mod_cast hn
  have hb:0<b:=Real.sqrt_pos.2 hK
  have hlam:0<lam:=by unfold lam;positivity
  have hb2:b^2=K.1^2+K.2^2:=Real.sq_sqrt hK.le
  have hχ:χ 0=1:=by simp [χ,mFourier_zero]
  have hcov:=actualCovariantFiber_covariant n hn χ u (fun p q=>mFourier_add)
  have hc:∀ k,‖χ k‖=1:=fun p=>mFourier_point_norm p _
  have hgap:=actualPhysicalFiberEuclideanGap n hn K u hK0 hK1
  rw [←actualCovariantFiber_mass n hn χ u hχ,←hb2] at hgap
  change ENNReal.ofReal (4/Real.pi^2*b^2)*M≤2*(n:ℝ≥0∞)*E at hgap
  have hgapR:=ENNReal.toReal_mono (ENNReal.mul_ne_top (by finiteness) hE) hgap
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofNat,ENNReal.toReal_natCast] at hgapR
  have hG:4*b^2*M.toReal≤2*(n:ℝ)*E.toReal*Real.pi^2:=by
    have hh:=mul_le_mul_of_nonneg_right hgapR (sq_nonneg Real.pi)
    convert hh using 1
    field_simp [Real.pi_ne_zero]
  have hpi:Real.pi^2≤16:=by nlinarith [Real.pi_le_four,Real.pi_pos]
  have hNE:0≤(n:ℝ)*E.toReal:=by positivity
  have hG':b^2*M.toReal≤8*(n:ℝ)*E.toReal:=by
    have hh:=mul_le_mul_of_nonneg_left hpi (show 0≤2*(n:ℝ)*E.toReal by positivity)
    nlinarith
  have hR:lam*2*((n*(n-1):ℕ):ℝ)*M.toReal+1026*((n-1:ℕ):ℝ)*E.toReal≤1100*(n:ℝ)*E.toReal:=by
    have hN:((n*(n-1):ℕ):ℝ)≤(n:ℝ)^2:=by
      rw [pow_two];exact_mod_cast (Nat.mul_le_mul_left n (Nat.sub_le n 1))
    have hN':((n-1:ℕ):ℝ)≤(n:ℝ):=by exact_mod_cast Nat.sub_le n 1
    have hL:lam*(n:ℝ)^2=b^2:=by unfold lam;field_simp
    calc
      _ ≤ lam*2*(n:ℝ)^2*M.toReal+1026*(n:ℝ)*E.toReal:=by gcongr
      _ = 2*b^2*M.toReal+1026*(n:ℝ)*E.toReal:=by rw [show lam*2*(n:ℝ)^2=2*(lam*(n:ℝ)^2) by ring,hL]
      _ ≤ _ :=by nlinarith
  have hh:=actualFiberFilledMarginalLogBound n hn χ f hcov hc hM hE lam hlam v hv
  change actualFiberPairSq n f v≤ENNReal.ofReal (greenLogFactor lam)*
    (ENNReal.ofReal lam*2*((n*(n-1):ℕ):ℝ≥0∞)*M+1026*((n-1:ℕ):ℝ≥0∞)*E) at hh
  apply hh.trans
  have hB:ENNReal.ofReal lam*2*((n*(n-1):ℕ):ℝ≥0∞)*M+1026*((n-1:ℕ):ℝ≥0∞)*E≤ENNReal.ofReal (1100*(n:ℝ))*E:=by
    have hM':M≠⊤:=hM
    have he:E≠⊤:=hE
    rw [←ENNReal.ofReal_toReal hM',←ENNReal.ofReal_toReal he]
    simp_rw [←ENNReal.ofReal_natCast]
    rw [←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_ofNat (n:=1026)]
    rw [←ENNReal.ofReal_mul hlam.le,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),
      ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity),
      ←ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hR
  have hlog:greenLogFactor lam≤4*Real.log (2+(n:ℝ)/b):=greenLogFactor_ratio _ _ hn' hb
  have hnb:0≤(n:ℝ)/b:=div_nonneg hn'.le hb.le
  have hlog0:0≤Real.log (2+(n:ℝ)/b):=Real.log_nonneg (by linarith)
  calc
    _ ≤ ENNReal.ofReal (4*Real.log (2+(n:ℝ)/b))*(ENNReal.ofReal (1100*(n:ℝ))*E):=
      mul_le_mul' (ENNReal.ofReal_le_ofReal hlog) hB
    _ = _ :=by
      rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity)]
      congr 2;ring

#print axioms actualPhysicalPairLog
end
end ASEPTwoPin
