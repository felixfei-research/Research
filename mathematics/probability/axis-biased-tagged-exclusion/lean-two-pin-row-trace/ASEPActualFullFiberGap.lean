import ASEPActualFiberAxisFlip
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualTwoAxisFiberGap (n:ℕ) (χ:(Fin 2→ℤ)→ℂ) (f:Finset Site→ℂ)
    (hf:actualFiberCovariant χ f) (hc:∀ k,‖χ k‖=1):
    (ENNReal.ofReal (‖χ (jointIndex 1 0)-1‖^2)+ENNReal.ofReal (‖χ (jointIndex 0 1)-1‖^2))*
      actualFiberMass n f≤2*(n:ℝ≥0∞)*actualFiberEnergy n f:=by
  rw [add_mul]
  have h:=add_le_add (actualHorizontalFiberGap n χ f hf hc) (actualVerticalFiberGap n χ f hf hc)
  convert h using 1
  ring

theorem actualPhysicalTwoAxisFiberGap (n:ℕ) (hn:0<n) (z:UnitTorus2) (u:JointDegreeRep n→ℂ):
    (ENNReal.ofReal (‖mFourier (jointIndex 1 0) z-1‖^2)+ENNReal.ofReal (‖mFourier (jointIndex 0 1) z-1‖^2))*
      (∑' A:JointDegreeRep n,ENNReal.ofReal (‖u A‖^2))≤
      2*(n:ℝ≥0∞)*actualFiberEnergy n (actualCovariantFiber n hn (fun p=>mFourier p z) u):=by
  let χ:=fun p:Fin 2→ℤ=>mFourier p z
  have hχ:χ 0=1:=by simp [χ,mFourier_zero]
  have hcov:=actualCovariantFiber_covariant n hn χ u (fun p q=>mFourier_add)
  have hh:=actualTwoAxisFiberGap n χ (actualCovariantFiber n hn χ u) hcov (fun p=>mFourier_point_norm p z)
  rw [actualCovariantFiber_mass n hn χ u hχ] at hh
  exact hh

#print axioms actualPhysicalTwoAxisFiberGap
end
end ASEPTwoPin
