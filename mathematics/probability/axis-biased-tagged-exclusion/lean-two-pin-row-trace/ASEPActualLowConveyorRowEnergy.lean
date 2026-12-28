import ASEPActualMarkedEdgeOrbit
open Finset BigOperators ENNReal MeasureTheory Set
namespace ASEPTwoPin
noncomputable section

def markedNorm (g:Finset Site→ℂ) (e:MarkedEdge):ℝ := ‖g e.2-g (swapSet e.1.1 e.1.2 e.2)‖^2
def fullMarkedMass (n:ℕ) (g:Finset Site→ℂ) (e:MarkedEdge):ℝ≥0∞:=by
  classical exact if neighbor e.1.1 e.1.2 ∧ e.2.card=n then ENNReal.ofReal (markedNorm g e) else 0
def rowMarkedMass (n:ℕ) (g:Finset Site→ℂ) (e:MarkedEdge):ℝ≥0∞:=by
  classical exact if rowBond e.1.1 e.1.2 ∧ e.2.card=n then ENNReal.ofReal (markedNorm g e) else 0

theorem fullMarkedCondition (n:ℕ) (e:MarkedEdge) (k:ℤ):
    (neighbor (markedEdgeShift k e).1.1 (markedEdgeShift k e).1.2 ∧ (markedEdgeShift k e).2.card=n) ↔
      (neighbor e.1.1 e.1.2 ∧ e.2.card=n):=by
  simp only [markedEdgeShift,neighbor_verticalShift,verticalShiftCloud_card]

theorem markedNorm_projectedCoeff (n:ℕ) (hn:0<n) (δ:ℝ) (g:Finset Site→ℂ)
    (hg:Summable fun B=>‖g B‖^2) (e:MarkedEdge) (hc:e.2.card=n) (k:ℤ):
    markedNorm (actualCloudMomentumProjection n hn δ g hg) (markedEdgeShift k e)=
      ‖actualOrbitMomentumProjection δ (markedGradientSeq n e.2 hc hn e.1.1 e.1.2 g hg) k‖^2:=by
  rw [actualProjectedMarkedGradient]
  rfl

theorem markedOrbit_lowEnergy (n:ℕ) (hn:0<n) (δ:ℝ) (hd0:0≤δ) (hd:δ<Real.pi)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (A:BaseMarkedEdge):
    (∑' k:ℤ,rowMarkedMass n (actualCloudMomentumProjection n hn δ g hg) (markedEdgeShift k A.val))≤
      ENNReal.ofReal (2*(δ/Real.pi))*(∑' k:ℤ,fullMarkedMass n g (markedEdgeShift k A.val)):=by
  classical
  by_cases he:neighbor A.val.1.1 A.val.1.2 ∧ A.val.2.card=n
  · let u:=markedGradientSeq n A.val.2 he.2 hn A.val.1.1 A.val.1.2 g hg
    have hfull:∀ k:ℤ,fullMarkedMass n g (markedEdgeShift k A.val)=ENNReal.ofReal (‖u k‖^2):=by
      intro k;unfold fullMarkedMass
      rw [if_pos ((fullMarkedCondition n A.val k).mpr he)]
      unfold markedNorm
      change ENNReal.ofReal (‖g (verticalShiftCloud k A.val.2)-g (swapSet (verticalShiftSite k A.val.1.1) (verticalShiftSite k A.val.1.2) (verticalShiftCloud k A.val.2))‖^2)=_
      rw [markedGradientSeq_val]
    have hrow:∀ k:ℤ,rowMarkedMass n (actualCloudMomentumProjection n hn δ g hg) (markedEdgeShift k A.val)≤
      if k∈({-1,0}:Finset ℤ) then ENNReal.ofReal (‖actualOrbitMomentumProjection δ u k‖^2) else 0:=by
      intro k;unfold rowMarkedMass
      split_ifs with hk hkr hkr
      · rw [markedNorm_projectedCoeff n hn δ g hg A.val he.2]
      · exact (hkr (baseRowShift A k hk.1)).elim
      · exact zero_le _
      · exact le_rfl
    apply (ENNReal.tsum_le_tsum hrow).trans
    simp_rw [hfull]
    rw [tsum_eq_sum (s:=({-1,0}:Finset ℤ)) (by intro k hk;simp [hk])]
    simp only [Finset.sum_ite_mem]
    have hs:Summable (fun k:ℤ=>‖u k‖^2):=by simpa using (lp.memℓp u).summable (by norm_num)
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hs,←ENNReal.ofReal_mul (by positivity)]
    rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ∑ _k∈({-1,0}:Finset ℤ), (δ/Real.pi)*(∑' j:ℤ,‖u j‖^2):=
        Finset.sum_le_sum fun k _=>actualProjectedCoeffSq δ hd0 hd u k
      _ = _ := by norm_num;ring
  · have hz:∀ k:ℤ,rowMarkedMass n (actualCloudMomentumProjection n hn δ g hg) (markedEdgeShift k A.val)=0:=by
      intro k;unfold rowMarkedMass
      apply if_neg
      intro h;exact he ((fullMarkedCondition n A.val k).mp ⟨h.1.1,h.2⟩)
    simp_rw [hz,tsum_zero]
    exact zero_le _

theorem actualProjectedConveyorRowEnergy (n:ℕ) (hn:0<n) (δ:ℝ) (hd0:0≤δ) (hd:δ<Real.pi)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    conveyorRowsEnergy n (actualCloudMomentumProjection n hn δ g hg)≤
      ENNReal.ofReal (2*(δ/Real.pi))*complexExchangeEnergy n g:=by
  change (∑' e,rowMarkedMass n (actualCloudMomentumProjection n hn δ g hg) e)≤
    ENNReal.ofReal (2*(δ/Real.pi))*(∑' e,fullMarkedMass n g e)
  rw [actualMarkedEdgeOrbitTsum,actualMarkedEdgeOrbitTsum,←ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum (markedOrbit_lowEnergy n hn δ hd0 hd g hg)

#print axioms actualProjectedConveyorRowEnergy
end
end ASEPTwoPin
