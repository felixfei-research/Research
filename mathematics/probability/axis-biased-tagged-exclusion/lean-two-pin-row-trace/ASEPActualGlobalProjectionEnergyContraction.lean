import ASEPActualProjectionContractions
open Finset BigOperators ENNReal MeasureTheory Set
namespace ASEPTwoPin
noncomputable section

theorem orbitSeq_sq_summable (u:OrbitSeq):Summable fun k:ℤ=>‖u k‖^2:=by
  simpa using (lp.memℓp u).summable (by norm_num)

theorem actualProjectedMarkedOrbitContraction (n:ℕ) (hn:0<n) (δ:ℝ)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (A:BaseMarkedEdge):
    (∑' k:ℤ,fullMarkedMass n (actualCloudMomentumProjection n hn δ g hg) (markedEdgeShift k A.val))≤
      (∑' k:ℤ,fullMarkedMass n g (markedEdgeShift k A.val)):=by
  classical
  by_cases he:neighbor A.val.1.1 A.val.1.2 ∧ A.val.2.card=n
  · let u:=markedGradientSeq n A.val.2 he.2 hn A.val.1.1 A.val.1.2 g hg
    have hfull:∀ k:ℤ,fullMarkedMass n g (markedEdgeShift k A.val)=ENNReal.ofReal (‖u k‖^2):=by
      intro k;unfold fullMarkedMass
      rw [if_pos ((fullMarkedCondition n A.val k).mpr he)]
      unfold markedNorm
      change ENNReal.ofReal (‖g (verticalShiftCloud k A.val.2)-g (swapSet (verticalShiftSite k A.val.1.1) (verticalShiftSite k A.val.1.2) (verticalShiftCloud k A.val.2))‖^2)=_
      rw [markedGradientSeq_val]
    have hp:∀ k:ℤ,fullMarkedMass n (actualCloudMomentumProjection n hn δ g hg) (markedEdgeShift k A.val)=ENNReal.ofReal (‖actualOrbitMomentumProjection δ u k‖^2):=by
      intro k;unfold fullMarkedMass
      rw [if_pos ((fullMarkedCondition n A.val k).mpr he),markedNorm_projectedCoeff n hn δ g hg A.val he.2]
    simp_rw [hfull,hp]
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) (orbitSeq_sq_summable _),
      ←ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) (orbitSeq_sq_summable _)]
    exact ENNReal.ofReal_le_ofReal (actualOrbitProjectionContraction δ u)
  · have hz (f:Finset Site→ℂ):∀ k:ℤ,fullMarkedMass n f (markedEdgeShift k A.val)=0:=by
      intro k;unfold fullMarkedMass
      rw [if_neg (fun h=>he ((fullMarkedCondition n A.val k).mp h))]
    simp_rw [hz,tsum_zero];exact le_rfl

theorem actualProjectedEnergyContraction (n:ℕ) (hn:0<n) (δ:ℝ)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    complexExchangeEnergy n (actualCloudMomentumProjection n hn δ g hg)≤complexExchangeEnergy n g:=by
  change (∑' e,fullMarkedMass n (actualCloudMomentumProjection n hn δ g hg) e)≤∑' e,fullMarkedMass n g e
  rw [actualMarkedEdgeOrbitTsum,actualMarkedEdgeOrbitTsum]
  exact ENNReal.tsum_le_tsum (actualProjectedMarkedOrbitContraction n hn δ g hg)

theorem actualProjectedMassContraction (n:ℕ) (hn:0<n) (δ:ℝ)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    homogeneousSqMass n (actualCloudMomentumProjection n hn δ g hg)≤homogeneousSqMass n g:=by
  rw [homogeneousSqMass_orbit n hn,homogeneousSqMass_orbit n hn]
  apply ENNReal.tsum_le_tsum;intro A
  simp_rw [actualCloudProjection_orbit n hn δ g hg]
  have h1:=orbitSeq_sq_summable (actualOrbitMomentumProjection δ (physicalOrbitSeq n g hg A))
  have h2:=orbitSeq_sq_summable (physicalOrbitSeq n g hg A)
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) h1]
  change _≤ ∑' k:ℤ,ENNReal.ofReal (‖physicalOrbitSeq n g hg A k‖^2)
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) h2]
  exact ENNReal.ofReal_le_ofReal (actualOrbitProjectionContraction δ (physicalOrbitSeq n g hg A))

#print axioms actualProjectedEnergyContraction
#print axioms actualProjectedMassContraction
end
end ASEPTwoPin
