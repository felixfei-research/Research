import ASEPActualCutoffMarkedGradient
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualBoundedMarkedOrbitEnergy (n:ℕ) (hn:0<n) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (A:JointMarkedBase):
    (∑' k:Fin 2→ℤ,fullMarkedMass n (actualPhysicalBoundedMultiplier n hn p hp hb g hg) (jointMarkedShift k A.val))≤
      ∑' k:Fin 2→ℤ,fullMarkedMass n g (jointMarkedShift k A.val):=by
  by_cases he:neighbor A.val.1.1 A.val.1.2∧A.val.2.card=n
  · let u:=jointMarkedGradientSeq n hn A.val.2 he.2 A.val.1.1 A.val.1.2 g hg
    let v:=actualBoundedJointMultiplier p hp hb u
    have hfull:∀ k:Fin 2→ℤ,fullMarkedMass n g (jointMarkedShift k A.val)=ENNReal.ofReal (‖u k‖^2):=by
      intro k
      unfold fullMarkedMass
      rw [if_pos ((fullJointMarkedCondition n A.val k).2 he)]
      unfold markedNorm
      rw [jointMarkedGradient_val]
      rfl
    have hproj:∀ k:Fin 2→ℤ,fullMarkedMass n (actualPhysicalBoundedMultiplier n hn p hp hb g hg) (jointMarkedShift k A.val)=ENNReal.ofReal (‖v k‖^2):=by
      intro k
      unfold fullMarkedMass
      rw [if_pos ((fullJointMarkedCondition n A.val k).2 he)]
      unfold markedNorm
      rw [actualBoundedMarkedGradient]
      rfl
    simp_rw [hfull,hproj]
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) (jointSeq_sq_summable v),
        ←ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) (jointSeq_sq_summable u),
        ←actualJointOrbitNormSquare,←actualJointOrbitNormSquare]
    exact ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (actualBoundedJointMultiplierNorm p hp hb u))
  · have hz:∀ k:Fin 2→ℤ,fullMarkedMass n (actualPhysicalBoundedMultiplier n hn p hp hb g hg) (jointMarkedShift k A.val)=0:=by
      intro k;unfold fullMarkedMass;rw [if_neg fun h=>he ((fullJointMarkedCondition n A.val k).1 h)]
    simp_rw [hz,tsum_zero]
    exact zero_le _

theorem actualPhysicalBoundedMultiplierEnergy (n:ℕ) (hn:0<n) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    complexExchangeEnergy n (actualPhysicalBoundedMultiplier n hn p hp hb g hg)≤complexExchangeEnergy n g:=by
  change (∑' e:MarkedEdge,fullMarkedMass n (actualPhysicalBoundedMultiplier n hn p hp hb g hg) e)≤∑'e:MarkedEdge,fullMarkedMass n g e
  rw [actualJointMarkedOrbitTsum,actualJointMarkedOrbitTsum]
  exact ENNReal.tsum_le_tsum (actualBoundedMarkedOrbitEnergy n hn p hp hb g hg)

#print axioms actualBoundedMarkedOrbitEnergy
#print axioms actualPhysicalBoundedMultiplierEnergy
end
end ASEPTwoPin
