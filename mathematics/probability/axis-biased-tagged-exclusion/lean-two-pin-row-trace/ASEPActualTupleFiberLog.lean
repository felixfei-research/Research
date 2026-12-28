import ASEPActualTupleCollisionSum
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualPhysicalTupleFiberLog (n:ℕ) (hn:0<n) (K:ℝ×ℝ) (u:JointDegreeRep n→ℂ)
    (hK0:|K.1|≤Real.pi) (hK1:|K.2|≤Real.pi) (hK:0<K.1^2+K.2^2)
    (hM:actualFiberMass n (actualCovariantFiber n hn (fun p=>mFourier p (realToUnitTorus K)) u)≠⊤)
    (hE:actualFiberEnergy n (actualCovariantFiber n hn (fun p=>mFourier p (realToUnitTorus K)) u)≠⊤):
    (∑' m:ActualTupleMove n,actualTupleMoveMass (actualCovariantFiber n hn (fun p=>mFourier p (realToUnitTorus K)) u) m)≤
      ENNReal.ofReal (36000*(n:ℝ)*Real.log (2+(n:ℝ)/√(K.1^2+K.2^2)))*
        actualFiberEnergy n (actualCovariantFiber n hn (fun p=>mFourier p (realToUnitTorus K)) u):=by
  let χ:=fun p:Fin 2→ℤ=>mFourier p (realToUnitTorus K)
  let f:=actualCovariantFiber n hn χ u
  let E:=actualFiberEnergy n f
  let L:=Real.log (2+(n:ℝ)/√(K.1^2+K.2^2))
  have hn':(1:ℝ)≤n:=by exact_mod_cast hn
  have hL:1/2≤L:=by
    have hnn:0≤(n:ℝ)/√(K.1^2+K.2^2):=by positivity
    exact log_two_half.trans (Real.log_le_log (by norm_num) (by linarith))
  have hL0:0≤L:=by linarith
  have hcov:=actualCovariantFiber_covariant n hn χ u (fun p q=>mFourier_add)
  have hc:∀ k,‖χ k‖=1:=fun p=>mFourier_point_norm p _
  apply (actualTupleFiberEnergyBound n χ f hcov hc).trans
  have hcBound:(∑ v∈neighborSites (0,0),actualFiberPairSq n f v)≤
      4*(ENNReal.ofReal (4400*(n:ℝ)*L)*E):=by
    apply le_trans _ (show ((neighborSites (0,0)).card:ℝ≥0∞)*(ENNReal.ofReal (4400*(n:ℝ)*L)*E)≤_ by
      apply mul_le_mul_right'
      have h:(neighborSites (0,0)).card≤4:=Finset.card_image_le.trans (by simp)
      exact_mod_cast h)
    calc
      _ ≤ ∑ _v∈neighborSites (0,0),ENNReal.ofReal (4400*(n:ℝ)*L)*E:=by
        apply Finset.sum_le_sum
        intro v hv
        have hnv:neighbor (0,0) v:=by
          obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
          fin_cases i
          · change neighbor (0,0) (1,0);norm_num [neighbor]
          · change neighbor (0,0) (-1,0);norm_num [neighbor]
          · change neighbor (0,0) (0,1);norm_num [neighbor]
          · change neighbor (0,0) (0,-1);norm_num [neighbor]
        exact actualPhysicalPairLog n hn K u hK0 hK1 hK hM hE v (tupleAnchoredNeighbor_nonzero v hnv)
      _ = _ :=by rw [Finset.sum_const,nsmul_eq_mul]
  apply le_trans _ (show 2*(E+4*(ENNReal.ofReal (4400*(n:ℝ)*L)*E))≤ENNReal.ofReal (36000*(n:ℝ)*L)*E by
    rw [show 2*(E+4*(ENNReal.ofReal (4400*(n:ℝ)*L)*E))=(2*(1+4*ENNReal.ofReal (4400*(n:ℝ)*L)))*E by ring]
    rw [←ENNReal.ofReal_ofNat (n:=4),←ENNReal.ofReal_mul (by norm_num),←ENNReal.ofReal_one,←ENNReal.ofReal_add (by norm_num) (by positivity),
      ←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_mul (by norm_num)]
    apply mul_le_mul_right'
    apply ENNReal.ofReal_le_ofReal
    have hNL:1/2≤(n:ℝ)*L:=by nlinarith
    nlinarith)
  exact mul_le_mul_left' (add_le_add_left hcBound E) _

#print axioms actualPhysicalTupleFiberLog
end
end ASEPTwoPin
