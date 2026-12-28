import ASEPActualPalmDirectedSquareCoefficient
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmDirectionBondSum (z:Site) (g:Finset Site→ℂ):ℝ≥0∞:=
  ∑'x:Site,if x=0 ∨ x= -z then 0 else ∑'n:ℕ,actualBondEnergy n g (squeezeSite x) (squeezeSite (x+z))

theorem actualPalmDirectionBondReverse (z:Site) (g:Finset Site→ℂ):
    actualPalmDirectionBondSum (-z) g=actualPalmDirectionBondSum z g:=by
  unfold actualPalmDirectionBondSum
  rw [←(Equiv.addRight z).tsum_eq]
  apply tsum_congr
  intro x
  change (if x+z=0 ∨ x+z= - -z then 0 else ∑'n:ℕ,actualBondEnergy n g (squeezeSite (x+z)) (squeezeSite (x+z+ -z)))=_
  have he:x+z=0↔x= -z:=⟨eq_neg_of_add_eq_zero_left,fun h=>by simp [h]⟩
  have he':x+z= - -z↔x=0:=by simp
  simp only [he,he',or_comm]
  split_ifs
  · rfl
  · simp only [add_neg_cancel_right]
    apply tsum_congr;intro n
    exact actualBondEnergy_symm n g _ _

theorem actualPalmDirectionBondSqueeze (z:Site) (g:Finset Site→ℂ):
    actualPalmDirectionBondSum z g=
      ∑'a:Site,if unSqueezeSite a + z=0 then 0 else
        ∑'n:ℕ,actualBondEnergy n g a (squeezeSite (unSqueezeSite a+z)):=by
  unfold actualPalmDirectionBondSum
  let F:=fun x:Site=>if x=0 ∨ x= -z then 0 else ∑'n:ℕ,actualBondEnergy n g (squeezeSite x) (squeezeSite (x+z))
  have hsupport:Function.support F⊆{x:Site|x≠0}:=by
    intro x hx
    intro he
    subst x
    exact hx (by simp [F])
  change (∑'x:Site,F x)=_
  rw [←tsum_subtype_eq_of_support_subset hsupport]
  change (∑'x:{a:Site//a≠(0,0)},F x.val)=_
  rw [←(actualSqueezeEquiv.tsum_eq (fun x=>F x.val))]
  apply tsum_congr
  intro a
  have ha:unSqueezeSite a≠0:=unSqueezeSite_nonzero a
  have he:unSqueezeSite a= -z↔unSqueezeSite a+z=0:=⟨fun h=>by simp [h],eq_neg_of_add_eq_zero_left⟩
  change F (unSqueezeSite a)=_
  simp [F,ha,he,squeeze_unSqueeze]

theorem actualPalmBulkDirectionSquareCoefficient (ρ s:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (hs:0<s) (hχ:s^2=ρ*(1-ρ))
    (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (z:Site) (hz:z≠0):
    ENNReal.ofReal (∑'x:Site,actualPalmBulkDirectedSiteSquare ρ s V g z x)=
      (1/2:ℝ≥0∞)*actualPalmDirectionBondSum z g:=by
  rw [ENNReal.ofReal_tsum_of_nonneg (actualPalmBulkSiteSquareNonneg ρ s hρ hρ1 V g z)
    (summable_of_ne_finset_zero (s:=actualPalmBulkAffectedSites V z) (fun x hx=>(actualPalmBulkSiteSupport ρ s V g hG z hz x hx).2.1))]
  unfold actualPalmDirectionBondSum
  rw [←ENNReal.tsum_mul_left]
  apply tsum_congr;intro x
  rw [actualPalmBulkSiteSquareCoefficient ρ s hs hχ V g hG z hz x]
  split_ifs <;> simp

#print axioms actualPalmDirectionBondReverse
#print axioms actualPalmDirectionBondSqueeze
#print axioms actualPalmBulkDirectionSquareCoefficient
end
end ASEPTwoPin
