import ASEPActualDegreeOneBulkStripPlaquetteBounds
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualStripSingleGradient (u:JointOrbitSeq) (a b:Site) (hn:neighbor a b)
    (hU:complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)≠⊤):
    ‖u (actualPalmSiteIndex a)-u (actualPalmSiteIndex b)‖^2≤(complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)).toReal:=by
  simpa using actualStripSingletonGradientReal ({0}:Finset ℕ) u (fun _=>a) (fun _=>b)
    (by intro i hi j hj h; simp at hi hj; exact hi.trans hj.symm) (by intros;exact hn) hU

theorem actualStripPairValue (g:Finset Site→ℂ) (S:Finset (Finset Site))
    (hc:∀B∈S,B.card=2) (hs:∀B∉S,g B=0) (a b:Site) (hab:a≠b) (hG:complexExchangeEnergy 2 g≠⊤):
    ‖g {a,b}‖^2≤12*(complexExchangeEnergy 2 g).toReal:=by
  have h:=actualComplexTwoPinFiniteSupport 2 g S hc hs a b hab
  have hx:ENNReal.ofReal (‖g {a,b}‖^2)≤complexPinMass 2 g a b:=by
    unfold complexPinMass
    apply le_trans _ (ENNReal.le_tsum ({a,b}:Finset Site))
    simp [hab,Finset.card_insert_of_notMem]
  have h' := hx.trans h
  norm_num at h'
  have ht:(12:ℝ≥0∞)*complexExchangeEnergy 2 g≠⊤:=ENNReal.mul_ne_top (by norm_num) hG
  have hh:=ENNReal.toReal_mono ht h'
  simpa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _)] using hh

theorem actualStripPathSquare (a b c:ℂ): ‖a-c‖^2≤2*(‖a-b‖^2+‖b-c‖^2):=by
  simpa using actualStripFiniteSquarePath ({0}:Finset ℕ) (fun _=>a) (fun _=>b) (fun _=>c)

theorem actualStripPairEdgeSquared (u:JointOrbitSeq) (g:Finset Site→ℂ) (S:Finset (Finset Site))
    (hc:∀B∈S,B.card=2) (hs:∀B∉S,g B=0)
    (a b:Site) (hab:a≠b) (hU:complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)≠⊤)
    (hG:complexExchangeEnergy 2 g≠⊤) (C:ℝ) (hC:0≤C)
    (hpath:‖u (actualPalmSiteIndex b)-u (actualPalmSiteIndex a)‖^2≤C*(complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)).toReal):
    ‖actualDegreeOneBulkEdgeRaising (fun x=>u (actualPalmSiteIndex x)) g a b‖^2≤
      12*C*(complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)).toReal*(complexExchangeEnergy 2 g).toReal:=by
  unfold actualDegreeOneBulkEdgeRaising
  rw [norm_mul,norm_star,mul_pow]
  have hg:=actualStripPairValue g S hc hs a b hab hG
  calc
    _≤(12*(complexExchangeEnergy 2 g).toReal)*(C*(complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)).toReal):=
      mul_le_mul hg hpath (sq_nonneg _) (by positivity)
    _=_:=by ring

#print axioms actualStripSingleGradient
#print axioms actualStripPairValue
#print axioms actualStripPairEdgeSquared
end
end ASEPTwoPin
