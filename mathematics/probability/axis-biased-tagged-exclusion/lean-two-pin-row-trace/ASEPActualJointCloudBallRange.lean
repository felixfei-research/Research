import ASEPActualJointPhysicalBall
open Finset BigOperators ENNReal MeasureTheory Set Filter UnitAddTorus
namespace ASEPTwoPin
noncomputable section

def jointCloudIndexEquiv (n:ℕ) (hn:0<n):{B:Finset Site//B.card=n}≃JointDegreeRep n×(Fin 2→ℤ):=
  (actualDegreeCloudEquiv n hn).trans ((actualJointOrbitEquiv n).trans (Equiv.prodCongr (Equiv.refl _) jointIndexEquiv.symm))

theorem actualJointCloudTsum (n:ℕ) (hn:0<n) (f:Finset Site→ℝ≥0∞):
    (∑' B:{B:Finset Site//B.card=n},f B.val)=∑' A:JointDegreeRep n,∑' p:Fin 2→ℤ,f (jointPhysicalShift A p):=by
  trans ∑' q:JointDegreeRep n×(Fin 2→ℤ),f (jointPhysicalShift q.1 q.2)
  · exact ((jointCloudIndexEquiv n hn).symm.tsum_eq (fun B:{B:Finset Site//B.card=n}=>f B.val)).symm
  · exact ENNReal.tsum_prod (f:=fun (A:JointDegreeRep n) (p:Fin 2→ℤ)=>f (jointPhysicalShift A p))

theorem homogeneousSqMass_joint (n:ℕ) (hn:0<n) (g:Finset Site→ℂ):
    homogeneousSqMass n g=∑' A:JointDegreeRep n, ∑' p:Fin 2→ℤ,ENNReal.ofReal (‖g (jointPhysicalShift A p)‖^2):=by
  let f:Finset Site→ℝ≥0∞:=fun B=>if B.card=n then ENNReal.ofReal (‖g B‖^2) else 0
  have hsub:Function.support f⊆{B:Finset Site|B.card=n}:=by
    intro B hB;by_contra he
    have hh:B.card≠n:=he;exact hB (by simp [f,hh])
  unfold homogeneousSqMass
  change (∑' B,f B)=_
  rw [←tsum_subtype_eq_of_support_subset hsub]
  change (∑' B:{B:Finset Site // B.card=n},f B.val)=_
  rw [actualJointCloudTsum n hn f]
  apply tsum_congr;intro A;apply tsum_congr;intro p
  simp [f,jointPhysicalShift,verticalShiftCloud_card,horizontalShiftCloud_card,A.val.property]

theorem jointSeq_sq_summable (u:JointOrbitSeq):Summable fun p:Fin 2→ℤ=>‖u p‖^2:=by
  simpa using (lp.memℓp u).summable (by norm_num)

theorem actualPhysicalBallMassContraction (n:ℕ) (hn:0<n) (δ:ℝ) (g:Finset Site→ℂ)
    (hg:Summable fun B=>‖g B‖^2):
    homogeneousSqMass n (actualPhysicalBallProjection n hn δ g hg)≤homogeneousSqMass n g:=by
  rw [homogeneousSqMass_joint n hn,homogeneousSqMass_joint n hn]
  apply ENNReal.tsum_le_tsum;intro A
  simp_rw [actualPhysicalBallProjection_orbit n hn δ g hg]
  have h1:=jointSeq_sq_summable (actualJointBallProjection δ (physicalJointSeq n g hg A))
  have h2:=jointSeq_sq_summable (physicalJointSeq n g hg A)
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) h1]
  change _≤∑' p:Fin 2→ℤ,ENNReal.ofReal (‖physicalJointSeq n g hg A p‖^2)
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) h2]
  exact ENNReal.ofReal_le_ofReal (jointBallContraction δ (physicalJointSeq n g hg A))

theorem actualPhysicalBallL2 (n:ℕ) (hn:0<n) (δ:ℝ) (g:Finset Site→ℂ)
    (hg:Summable fun B=>‖g B‖^2):
    Summable fun B=>‖actualPhysicalBallProjection n hn δ g hg B‖^2:=by
  have hm:homogeneousSqMass n g≤ENNReal.ofReal (∑' B,‖g B‖^2):=by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hg]
    unfold homogeneousSqMass
    apply ENNReal.tsum_le_tsum;intro B;split_ifs <;> simp
  have ht:homogeneousSqMass n (actualPhysicalBallProjection n hn δ g hg)≠⊤:=
    ne_of_lt ((actualPhysicalBallMassContraction n hn δ g hg).trans_lt (hm.trans_lt ENNReal.ofReal_lt_top))
  have hs:(∑' B,ENNReal.ofReal (‖actualPhysicalBallProjection n hn δ g hg B‖^2))≠⊤:=by
    have he: (∑' B,ENNReal.ofReal (‖actualPhysicalBallProjection n hn δ g hg B‖^2))=homogeneousSqMass n (actualPhysicalBallProjection n hn δ g hg):=by
      unfold homogeneousSqMass
      apply tsum_congr;intro B;split_ifs with hc
      · rfl
      · simp [actualPhysicalBallProjection_homogeneous n hn δ g hg B hc]
    rw [he];exact ht
  simpa [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal hs

theorem physicalBallVerticalOrbit (n:ℕ) (hn:0<n) (δ:ℝ) (g:Finset Site→ℂ)
    (hg:Summable fun B=>‖g B‖^2) (A:BottomDegreeCloud n):
    physicalOrbitSeq n (actualPhysicalBallProjection n hn δ g hg) (actualPhysicalBallL2 n hn δ g hg) A=
      spectrumToOrbit (partialMomentumLp (jointHorizontalCoords n A).2 (ballSpectrum δ
        (jointMomentumSpectrum (physicalJointSeq n g hg (jointHorizontalCoords n A).1)))):=by
  let q:=jointHorizontalCoords n A
  have he:horizontalShiftCloud q.2 q.1.val.val.val=A.val.val:=
    congrArg (fun B:BottomDegreeCloud n=>B.val.val) (jointHorizontalAssemble_coords n A)
  apply lp.ext;funext k
  change actualPhysicalBallProjection n hn δ g hg (verticalShiftCloud k A.val.val)=_
  rw [←he]
  change actualPhysicalBallProjection n hn δ g hg (jointPhysicalShift q.1 (jointIndex q.2 k))=_
  rw [actualPhysicalBallProjection_orbit, jointBallProjection_slice]

theorem actualBallVerticalStripInclusion (n:ℕ) (hn:0<n) (δ:ℝ) (g:Finset Site→ℂ)
    (hg:Summable fun B=>‖g B‖^2):
    actualCloudMomentumProjection n hn δ (actualPhysicalBallProjection n hn δ g hg) (actualPhysicalBallL2 n hn δ g hg)
      =actualPhysicalBallProjection n hn δ g hg:=by
  funext B;by_cases hc:B.card=n
  · let C:DegreeCloud n:=⟨⟨B,Finset.card_pos.mp (by rw [hc];exact hn)⟩,hc⟩
    let q:=degreeCoords n C
    have he:verticalShiftCloud q.2 q.1.val.val=B:=congrArg (fun C:DegreeCloud n=>C.val.val) (degreeAssemble_coords n C)
    rw [←he,actualCloudProjection_orbit]
    have hfix:actualOrbitMomentumProjection δ (physicalOrbitSeq n (actualPhysicalBallProjection n hn δ g hg) (actualPhysicalBallL2 n hn δ g hg) q.1)=
       physicalOrbitSeq n (actualPhysicalBallProjection n hn δ g hg) (actualPhysicalBallL2 n hn δ g hg) q.1:=by
      rw [physicalBallVerticalOrbit]
      exact actualBallSliceFixed δ _ _
    rw [hfix]
    rfl
  · rw [actualProjection_homogeneous _ _ _ _ _ _ hc,actualPhysicalBallProjection_homogeneous _ _ _ _ _ _ hc]

#print axioms actualPhysicalBallL2
#print axioms actualBallVerticalStripInclusion
end
end ASEPTwoPin
