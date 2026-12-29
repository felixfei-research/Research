import ASEPFiniteRangeDetourGradientCancellation
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def asepFiniteRangeRawTagArrowCoeff (ρ:ℝ) (D:Finset Site) (p:Site→ℝ) (k:Fin 2) (e:ASEPFiniteRangeArrowIndex D):ℂ:=
  match e.2.1 with
  | Sum.inl _=>0
  | Sum.inr _=>(Real.sqrt (p e.1.val):ℂ)*(actualPalmSiteAxis k (e.1.val):ℂ)*
      (if e.2.2=∅ then (1-ρ:ℝ) else if e.2.2={squeezeSite e.1.val} then -Real.sqrt (ρ*(1-ρ)) else 0)

def asepFiniteRangeRawTagArrowSupport (D:Finset Site):Finset (ASEPFiniteRangeArrowIndex D):=
  Finset.univ.biUnion (fun i:{z:Site // z∈D}=>{(i,Sum.inr (),∅),(i,Sum.inr (),{squeezeSite i.val})})

theorem asepFiniteRangeRawTagArrowSupportExact (ρ:ℝ) (D:Finset Site) (p:Site→ℝ) (k:Fin 2) (e:ASEPFiniteRangeArrowIndex D)
    (he:e∉asepFiniteRangeRawTagArrowSupport D):
    asepFiniteRangeRawTagArrowCoeff ρ D p k e=0:=by
  rcases e with ⟨i,m,B⟩
  cases m with
  | inl x=>rfl
  | inr u=>
    cases u
    have h0:B≠∅:=by intro h;subst B;apply he; simp [asepFiniteRangeRawTagArrowSupport]
    have h1:B≠{squeezeSite i.val}:=by intro h;subst B;apply he;simp [asepFiniteRangeRawTagArrowSupport]
    simp [asepFiniteRangeRawTagArrowCoeff,h0,h1]

def asepFiniteRangeRawTagArrowField (ρ:ℝ) (D:Finset Site) (p:Site→ℝ) (k:Fin 2):ASEPFiniteRangeArrowL2 D:=
  ⟨asepFiniteRangeRawTagArrowCoeff ρ D p k,memℓp_gen (summable_of_ne_finset_zero (s:=asepFiniteRangeRawTagArrowSupport D) (fun e he=>by rw [asepFiniteRangeRawTagArrowSupportExact ρ D p k e he];simp))⟩

theorem asepFiniteRangeRawTagArrowVacancyEval (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (p:Site→ℝ) (k:Fin 2) (i:{z:Site // z∈D}) (η:Site→Bool):
    actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) {squeezeSite i.val}
      (fun B=>asepFiniteRangeRawTagArrowCoeff ρ D p k (i,Sum.inr (),B)) η=
      ((Real.sqrt (p i.val)*(actualPalmSiteAxis k (i.val):ℝ)*
        (1-actualBulkOccupancy (η (squeezeSite i.val))):ℝ):ℂ):=by
  let a:=squeezeSite i.val
  let s:=Real.sqrt (ρ*(1-ρ))
  have hs:0<s:=Real.sqrt_pos.mpr (mul_pos hρ (sub_pos.mpr hρ1))
  unfold actualCylinderEval asepFiniteRangeRawTagArrowCoeff
  have hpow:({squeezeSite i.val}:Finset Site).powerset={∅,{squeezeSite i.val}}:=by
    ext B
    simp [Finset.mem_powerset,Finset.subset_singleton_iff]
  rw [hpow,Finset.sum_insert (by rw [Finset.mem_singleton];exact Ne.symm (Finset.singleton_ne_empty _)),Finset.sum_singleton]
  simp only [Finset.prod_empty,Finset.prod_singleton,if_neg (by simp:({squeezeSite i.val}:Finset Site)≠∅),mul_one]
  unfold actualBulkCentered
  push_cast
  have hsC:(s:ℂ)≠0:=by exact_mod_cast hs.ne'
  change (Real.sqrt (p i.val):ℂ)*(actualPalmSiteAxis k (i.val):ℂ)*(1-(ρ:ℂ))+
    (Real.sqrt (p i.val):ℂ)*(actualPalmSiteAxis k (i.val):ℂ)*(-(s:ℂ))*
      ((((actualBulkOccupancy (η a):ℝ):ℂ)-(ρ:ℂ))/(s:ℂ))=_
  field_simp
  <;> ring

#print axioms asepFiniteRangeRawTagArrowSupportExact
#print axioms asepFiniteRangeRawTagArrowField
#print axioms asepFiniteRangeRawTagArrowVacancyEval
end
end ASEPTwoPin
