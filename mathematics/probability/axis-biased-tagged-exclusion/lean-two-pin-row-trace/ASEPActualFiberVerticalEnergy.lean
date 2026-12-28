import ASEPActualFiberVerticalGeometry
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualFiberCovariant (χ:(Fin 2→ℤ)→ℂ) (f:Finset Site→ℂ):Prop:=
  ∀ k B,f (jointShiftCloud k B)=χ k*f B

def actualFiberEnergy (n:ℕ) (f:Finset Site→ℂ):ℝ≥0∞:=
  ∑' e:JointMarkedBase,fullMarkedMass n f e.val

def actualFiberMass (n:ℕ) (f:Finset Site→ℂ):ℝ≥0∞:=
  ∑' A:JointDegreeRep n,ENNReal.ofReal (‖f A.val.val.val‖^2)

theorem fullMarkedMass_covariant (n:ℕ) (χ:(Fin 2→ℤ)→ℂ) (f:Finset Site→ℂ)
    (hf:actualFiberCovariant χ f) (hc:∀ k,‖χ k‖=1) (e:MarkedEdge) (k:Fin 2→ℤ):
    fullMarkedMass n f (jointMarkedShift k e)=fullMarkedMass n f e:=by
  classical
  unfold fullMarkedMass
  rw [if_congr (fullJointMarkedCondition n e k) rfl rfl]
  split_ifs
  · unfold markedNorm
    change ENNReal.ofReal (‖f (jointShiftCloud k e.2)-f (swapSet (jointShiftSite k e.1.1) (jointShiftSite k e.1.2) (jointShiftCloud k e.2))‖^2)=_
    rw [←jointShiftCloud_swap,hf,hf,←mul_sub,norm_mul,hc,one_mul]
  · rfl

theorem actualVerticalFiberCutEnergy (n:ℕ) (χ:(Fin 2→ℤ)→ℂ) (f:Finset Site→ℂ)
    (hf:actualFiberCovariant χ f) (hc:∀ k,‖χ k‖=1):
    (∑' a:ActualVerticalFiberMove n,ENNReal.ofReal (‖vDiff f a.1.val.val.val a.2.val‖^2))≤actualFiberEnergy n f:=by
  classical
  unfold actualFiberEnergy
  apply le_trans _ (ENNReal.tsum_comp_le_tsum_of_injective (actualVerticalFiberMarked_inj n) _)
  apply ENNReal.tsum_le_tsum
  intro a
  let e:MarkedEdge:=((a.2.val,ty a.2.val),vCloudCut a.2.val a.1.val.val.val)
  change ENNReal.ofReal (‖vDiff f a.1.val.val.val a.2.val‖^2)≤fullMarkedMass n f (jointMarkedShift (-jointMarkedOffset e) e)
  rw [fullMarkedMass_covariant n χ f hf hc]
  have he:neighbor a.2.val (ty a.2.val):=by simp [neighbor,ty]
  have hcard:e.2.card=n:=(vCloudCut_card _ _).trans a.1.val.property
  unfold fullMarkedMass
  change ENNReal.ofReal (‖vDiff f a.1.val.val.val a.2.val‖^2) ≤ (if neighbor a.2.val (ty a.2.val)∧e.2.card=n then ENNReal.ofReal (markedNorm f e) else 0)
  rw [if_pos ⟨he,hcard⟩]
  unfold markedNorm vDiff
  rw [vCloudCut_step]
  change ENNReal.ofReal (‖f (swapSet a.2.val (ty a.2.val) e.2)-f e.2‖^2)≤ENNReal.ofReal (‖f e.2-f (swapSet a.2.val (ty a.2.val) e.2)‖^2)
  rw [norm_sub_rev]

theorem tyCloud_joint (B:Finset Site):tyCloud B=jointShiftCloud (jointIndex 0 1) B:=by
  unfold jointShiftCloud
  change tyCloud B=verticalShiftCloud 1 (horizontalShiftCloud 0 B)
  rw [horizontalShiftCloud_zero]
  rfl

theorem actualVerticalFiberGap (n:ℕ) (χ:(Fin 2→ℤ)→ℂ) (f:Finset Site→ℂ)
    (hf:actualFiberCovariant χ f) (hc:∀ k,‖χ k‖=1):
    ENNReal.ofReal (‖χ (jointIndex 0 1)-1‖^2)*actualFiberMass n f≤(n:ℝ≥0∞)*actualFiberEnergy n f:=by
  apply le_trans _ (mul_le_mul_left' (actualVerticalFiberCutEnergy n χ f hf hc) _)
  unfold actualFiberMass
  rw [←ENNReal.tsum_mul_left,ENNReal.tsum_sigma (f:=fun (A:JointDegreeRep n) (p:{p:Site//p∈A.val.val.val})=>ENNReal.ofReal (‖vDiff f A.val.val.val p.val‖^2)),←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro A
  have H:=actualVCloudShiftBound n f A.val.val.val A.val.property
  rw [tyCloud_joint,hf,show χ (jointIndex 0 1)*f A.val.val.val-f A.val.val.val=(χ (jointIndex 0 1)-1)*f A.val.val.val by ring,norm_mul,mul_pow] at H
  have H':ENNReal.ofReal (‖χ (jointIndex 0 1)-1‖^2*‖f A.val.val.val‖^2)≤
      ENNReal.ofReal ((n:ℝ)*(∑ p∈A.val.val.val,‖vDiff f A.val.val.val p‖^2)):=ENNReal.ofReal_le_ofReal H
  rw [ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _)] at H'
  rw [tsum_fintype]
  rw [←Finset.sum_subtype A.val.val.val (fun _=>Iff.rfl) (fun p=>ENNReal.ofReal (‖vDiff f A.val.val.val p‖^2))]
  exact H'

#print axioms actualVerticalFiberGap
end
end ASEPTwoPin
