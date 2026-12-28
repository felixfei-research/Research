import ASEPActualCutoffExchangeEnergy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 800000

theorem actualPhysicalBoundedMultiplierEnergyStrong (n:ℕ) (hn:0<n) (p:ℕ→UnitTorus2→ℝ) (hp:∀i,Measurable (p i))
    (hb:∀i z,0≤p i z∧p i z≤1) (hlim:∀ᵐ z:UnitTorus2 ∂volume,Tendsto (fun i=>p i z) atTop (𝓝 1))
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (hE:complexExchangeEnergy n g≠⊤):
    Tendsto (fun i=>complexExchangeEnergy n (fun B=>actualPhysicalBoundedMultiplier n hn (p i) (hp i) (hb i) g hg B-g B)) atTop (𝓝 0):=by
  classical
  let U:=fun A:JointMarkedBase=>if he:neighbor A.val.1.1 A.val.1.2∧A.val.2.card=n
    then jointMarkedGradientSeq n hn A.val.2 he.2 A.val.1.1 A.val.1.2 g hg else 0
  let V:=fun i A=>actualBoundedJointMultiplier (p i) (hp i) (hb i) (U A)
  have hU:(∑' A:JointMarkedBase,ENNReal.ofReal (‖U A‖^2))≠⊤:=by
    have hEq:complexExchangeEnergy n g=∑' A:JointMarkedBase,ENNReal.ofReal (‖U A‖^2):=by
      change (∑'e:MarkedEdge,fullMarkedMass n g e)=_
      rw [actualJointMarkedOrbitTsum]
      apply tsum_congr
      intro A
      by_cases he:neighbor A.val.1.1 A.val.1.2∧A.val.2.card=n
      · have hfull:∀k:Fin 2→ℤ,fullMarkedMass n g (jointMarkedShift k A.val)=ENNReal.ofReal (‖U A k‖^2):=by
          intro k
          unfold fullMarkedMass
          rw [if_pos ((fullJointMarkedCondition n A.val k).2 he)]
          unfold markedNorm U
          rw [dif_pos he,jointMarkedGradient_val]
          rfl
        simp_rw [hfull]
        rw [actualJointOrbitNormSquare,ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) (jointSeq_sq_summable (U A))]
      · have h0:∀k:Fin 2→ℤ,fullMarkedMass n g (jointMarkedShift k A.val)=0:=by
          intro k;unfold fullMarkedMass;rw [if_neg fun h=>he ((fullJointMarkedCondition n A.val k).1 h)]
        simp [h0,U,he]
    rwa [←hEq]
  have hS:Summable fun A:JointMarkedBase=>‖U A‖^2:=by
    simpa [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal hU
  let F:=fun i (A:JointMarkedBase)=>‖V i A-U A‖^2
  let G:=fun A:JointMarkedBase=>4*‖U A‖^2
  have hFG:∀i A,F i A≤G A:=by
    intro i A
    have h1:‖V i A-U A‖≤2*‖U A‖:=(norm_sub_le _ _).trans (by linarith [actualBoundedJointMultiplierNorm (p i) (hp i) (hb i) (U A)])
    have h2:‖V i A-U A‖^2≤(2*‖U A‖)^2:=(sq_le_sq₀ (norm_nonneg _) (by positivity)).2 h1
    dsimp [F,G];nlinarith
  have hlimF:∀A,Tendsto (fun i=>F i A) atTop (𝓝 0):=by
    intro A
    have hV:=actualBoundedJointMultiplierStrong p hp hb hlim (U A)
    have h0:Tendsto (fun i=>V i A-U A) atTop (𝓝 0):=by simpa [V] using hV.sub (tendsto_const_nhds (x:=U A))
    simpa [F] using h0.norm.pow 2
  letI:Countable JointMarkedBase:=Function.Injective.countable (f:=fun A:JointMarkedBase=>A.val) Subtype.val_injective
  have h:=actualSummableDominatedCount F G (hS.mul_left 4) (fun x=>by dsimp [G];positivity) (fun i x=>by dsimp [F];positivity) hFG hlimF
  have hEq:∀i,complexExchangeEnergy n (fun B=>actualPhysicalBoundedMultiplier n hn (p i) (hp i) (hb i) g hg B-g B)=ENNReal.ofReal (∑'A,F i A):=by
    intro i
    change (∑'e:MarkedEdge,fullMarkedMass n (fun B=>actualPhysicalBoundedMultiplier n hn (p i) (hp i) (hb i) g hg B-g B) e)=_
    rw [actualJointMarkedOrbitTsum]
    have hSi:Summable (F i):=Summable.of_nonneg_of_le (fun _=>sq_nonneg _) (hFG i) (hS.mul_left 4)
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hSi]
    apply tsum_congr
    intro A
    by_cases he:neighbor A.val.1.1 A.val.1.2∧A.val.2.card=n
    · have hh:∀k:Fin 2→ℤ,fullMarkedMass n (fun B=>actualPhysicalBoundedMultiplier n hn (p i) (hp i) (hb i) g hg B-g B) (jointMarkedShift k A.val)=ENNReal.ofReal (‖(V i A-U A) k‖^2):=by
        intro k
        unfold fullMarkedMass
        rw [if_pos ((fullJointMarkedCondition n A.val k).2 he)]
        unfold markedNorm
        rw [lp.coeFn_sub]
        change ENNReal.ofReal (‖(actualPhysicalBoundedMultiplier n hn (p i) (hp i) (hb i) g hg (jointShiftCloud k A.val.2)-g (jointShiftCloud k A.val.2))-
          (actualPhysicalBoundedMultiplier n hn (p i) (hp i) (hb i) g hg (swapSet (jointShiftSite k A.val.1.1) (jointShiftSite k A.val.1.2) (jointShiftCloud k A.val.2))-g (swapSet (jointShiftSite k A.val.1.1) (jointShiftSite k A.val.1.2) (jointShiftCloud k A.val.2)))‖^2)=ENNReal.ofReal (‖V i A k-U A k‖^2)
        unfold V U
        rw [dif_pos he,actualBoundedMarkedGradient,jointMarkedGradient_val]
        congr 2
        ring_nf
      simp_rw [hh]
      change (∑'k:Fin 2→ℤ,ENNReal.ofReal (‖(V i A-U A) k‖^2))=ENNReal.ofReal (‖V i A-U A‖^2)
      rw [actualJointOrbitNormSquare,ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) (jointSeq_sq_summable (V i A-U A))]
    · have hz:∀k:Fin 2→ℤ,fullMarkedMass n (fun B=>actualPhysicalBoundedMultiplier n hn (p i) (hp i) (hb i) g hg B-g B) (jointMarkedShift k A.val)=0:=by
        intro k;unfold fullMarkedMass;rw [if_neg fun h=>he ((fullJointMarkedCondition n A.val k).1 h)]
      have hzero:V i A=0:=by
        have ht:‖V i A‖≤0:=by simpa [U,he,V] using actualBoundedJointMultiplierNorm (p i) (hp i) (hb i) (U A)
        exact norm_eq_zero.mp (le_antisymm ht (norm_nonneg _))
      simp [hz,hzero,U,he]
  simp_rw [hEq]
  simpa using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h

#print axioms actualPhysicalBoundedMultiplierEnergyStrong
end
end ASEPTwoPin
