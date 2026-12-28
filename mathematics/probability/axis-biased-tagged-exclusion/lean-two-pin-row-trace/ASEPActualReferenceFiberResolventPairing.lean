import ASEPActualReferenceFiberPackedInner
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1500000

theorem actualReferenceFiberQMass_le (n:ℕ) (hn:0<n) (χ:(Fin 2→ℤ)→ℂ) (f:Finset Site→ℂ)
    (hf:actualFiberCovariant χ f) (hχ:∀p,‖χ p‖=1):
    actualFiberMass n (actualReferenceQ0 n f)≤(8*n:ℕ)*actualFiberEnergy n f:=by
  unfold actualFiberMass
  apply (ENNReal.tsum_le_tsum (fun A:JointDegreeRep n=>actualReferenceQ0_point n f A.val.val.val)).trans_eq
  rw [ENNReal.tsum_mul_left,actualReferenceFiberEnergyExact n hn χ f hf hχ]
  apply congrArg (fun x:ℝ≥0∞=>(8*n:ℕ)*x)
  apply tsum_congr;intro A
  rw [if_pos A.val.property]

def actualReferenceFiberRepLp (n:ℕ) (f:Finset Site→ℂ) (hfM:actualFiberMass n f≠⊤):lp (fun _:JointDegreeRep n=>ℂ) 2:=
  ⟨fun A=>f A.val.val.val,memℓp_gen (by simpa using actualReferenceFiberMass_summable n f hfM)⟩

theorem actualReferenceFiberMassInner_summable (n:ℕ) (f g:Finset Site→ℂ) (hfM:actualFiberMass n f≠⊤) (hgM:actualFiberMass n g≠⊤):
    Summable fun A:JointDegreeRep n=>star (f A.val.val.val)*g A.val.val.val:=by
  have hterm:∀A:JointDegreeRep n,ENNReal.ofReal (‖star (f A.val.val.val)*g A.val.val.val‖)≤
    ENNReal.ofReal (‖f A.val.val.val‖^2)+ENNReal.ofReal (‖g A.val.val.val‖^2):=by
    intro A
    rw [norm_mul,norm_star,←ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (‖f A.val.val.val‖-‖g A.val.val.val‖)])
  have hfin:(∑' A:JointDegreeRep n,ENNReal.ofReal (‖star (f A.val.val.val)*g A.val.val.val‖))≠⊤:=by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hterm)
    rw [ENNReal.tsum_add]
    exact ENNReal.add_ne_top.mpr ⟨hfM,hgM⟩
  apply Summable.of_norm
  have hs:=ENNReal.summable_toReal hfin
  simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using hs

theorem actualReferenceFiberMassInner_diag (n:ℕ) (f:Finset Site→ℂ) (hfM:actualFiberMass n f≠⊤):
    actualReferenceFiberMassInner n f f=((actualFiberMass n f).toReal:ℂ):=by
  unfold actualReferenceFiberMassInner actualFiberMass
  have hs:=actualReferenceFiberMass_summable n f hfM
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hs,ENNReal.toReal_ofReal (tsum_nonneg (fun _=>sq_nonneg _)),Complex.ofReal_tsum]
  apply tsum_congr;intro A
  rw [Complex.sq_norm,Complex.normSq_apply]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

theorem actualReferenceFiberResolventInner_eq (n:ℕ) (hn:0<n) (lam a:ℝ) (χ:(Fin 2→ℤ)→ℂ)
    (f g h:Finset Site→ℂ) (hg:actualFiberCovariant χ g) (hχ:∀p,‖χ p‖=1)
    (hfM:actualFiberMass n f≠⊤) (hgM:actualFiberMass n g≠⊤) (hgE:actualFiberEnergy n g≠⊤)
    (he:∀B:Finset Site,B.card=n→h B=(lam:ℂ)*g B+(a:ℂ)*actualReferenceQ0 n g B):
    actualReferenceFiberResolventInner n lam a f g=actualReferenceFiberMassInner n f h:=by
  have hQ:actualFiberMass n (actualReferenceQ0 n g)≠⊤:=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by finiteness) hgE) (actualReferenceFiberQMass_le n hn χ g hg hχ)
  have hs:=actualReferenceFiberMassInner_summable n f g hfM hgM
  have hqs:=actualReferenceFiberMassInner_summable n f (actualReferenceQ0 n g) hfM hQ
  unfold actualReferenceFiberResolventInner actualReferenceFiberMassInner actualReferenceFiberQInner
  rw [←tsum_mul_left,←tsum_mul_left,←(hs.mul_left (lam:ℂ)).tsum_add (hqs.mul_left (a:ℂ))]
  apply tsum_congr;intro A
  rw [he _ A.val.property]
  ring

#print axioms actualReferenceFiberQMass_le
#print axioms actualReferenceFiberResolventInner_eq
end
end ASEPTwoPin
