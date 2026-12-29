import ASEPActualPalmCorrectorArrowGradientLimit
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmRawTagArrowCoeff (ρ:ℝ) (p:Fin 4→ℝ) (k:Fin 2) (e:ActualPalmArrowIndex):ℂ:=
  match e.2.1 with
  | Sum.inl _=>0
  | Sum.inr _=>(Real.sqrt (p e.1):ℂ)*(actualPalmSiteAxis k (actualPalmDirection (actualNearestTagKind e.1)):ℂ)*
      (if e.2.2=∅ then (1-ρ:ℝ) else if e.2.2={actualNearestLanding e.1} then -Real.sqrt (ρ*(1-ρ)) else 0)

def actualPalmRawTagArrowSupport:Finset ActualPalmArrowIndex:=
  Finset.univ.biUnion (fun i:Fin 4=>{(i,Sum.inr (),∅),(i,Sum.inr (),{actualNearestLanding i})})

theorem actualPalmRawTagArrowSupportExact (ρ:ℝ) (p:Fin 4→ℝ) (k:Fin 2) (e:ActualPalmArrowIndex)
    (he:e∉actualPalmRawTagArrowSupport):
    actualPalmRawTagArrowCoeff ρ p k e=0:=by
  rcases e with ⟨i,m,B⟩
  cases m with
  | inl x=>rfl
  | inr u=>
    cases u
    have h0:B≠∅:=by intro h;subst B;apply he; simp [actualPalmRawTagArrowSupport]
    have h1:B≠{actualNearestLanding i}:=by intro h;subst B;apply he;simp [actualPalmRawTagArrowSupport]
    simp [actualPalmRawTagArrowCoeff,h0,h1]

def actualPalmRawTagArrowField (ρ:ℝ) (p:Fin 4→ℝ) (k:Fin 2):ActualPalmArrowL2:=
  ⟨actualPalmRawTagArrowCoeff ρ p k,memℓp_gen (summable_of_ne_finset_zero (s:=actualPalmRawTagArrowSupport) (fun e he=>by rw [actualPalmRawTagArrowSupportExact ρ p k e he];simp))⟩

theorem actualPalmRawTagArrowVacancyEval (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (k:Fin 2) (i:Fin 4) (η:Site→Bool):
    actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) {actualNearestLanding i}
      (fun B=>actualPalmRawTagArrowCoeff ρ p k (i,Sum.inr (),B)) η=
      ((Real.sqrt (p i)*(actualPalmSiteAxis k (actualPalmDirection (actualNearestTagKind i)):ℝ)*
        (1-actualBulkOccupancy (η (actualNearestLanding i))):ℝ):ℂ):=by
  let a:=actualNearestLanding i
  let s:=Real.sqrt (ρ*(1-ρ))
  have hs:0<s:=Real.sqrt_pos.mpr (mul_pos hρ (sub_pos.mpr hρ1))
  unfold actualCylinderEval actualPalmRawTagArrowCoeff
  have hpow:({actualNearestLanding i}:Finset Site).powerset={∅,{actualNearestLanding i}}:=by
    ext B
    simp [Finset.mem_powerset,Finset.subset_singleton_iff]
  rw [hpow,Finset.sum_insert (by rw [Finset.mem_singleton];exact Ne.symm (Finset.singleton_ne_empty _)),Finset.sum_singleton]
  simp only [Finset.prod_empty,Finset.prod_singleton,if_neg (by simp:({actualNearestLanding i}:Finset Site)≠∅),mul_one]
  unfold actualBulkCentered
  push_cast
  have hsC:(s:ℂ)≠0:=by exact_mod_cast hs.ne'
  change (Real.sqrt (p i):ℂ)*(actualPalmSiteAxis k (actualPalmDirection (actualNearestTagKind i)):ℂ)*(1-(ρ:ℂ))+
    (Real.sqrt (p i):ℂ)*(actualPalmSiteAxis k (actualPalmDirection (actualNearestTagKind i)):ℂ)*(-(s:ℂ))*
      ((((actualBulkOccupancy (η a):ℝ):ℂ)-(ρ:ℂ))/(s:ℂ))=_
  field_simp
  <;> ring

theorem actualPalmRawTagArrowCovariance (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (k l:Fin 2):
    (inner ℂ (actualPalmRawTagArrowField ρ p k) (actualPalmRawTagArrowField ρ p l)).re=
      (1-ρ)*∑i:Fin 4,p i*(actualPalmSiteAxis k (actualPalmDirection (actualNearestTagKind i)):ℝ)*
        (actualPalmSiteAxis l (actualPalmDirection (actualNearestTagKind i)):ℝ):=by
  rw [lp.inner_eq_tsum]
  change (∑' e:ActualPalmArrowIndex,inner ℂ (actualPalmRawTagArrowCoeff ρ p k e) (actualPalmRawTagArrowCoeff ρ p l e)).re=_
  rw [tsum_eq_sum (s:=actualPalmRawTagArrowSupport) (fun e he=>by rw [actualPalmRawTagArrowSupportExact ρ p k e he];simp)]
  unfold actualPalmRawTagArrowSupport
  rw [Finset.sum_biUnion]
  · rw [Complex.re_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_insert (by intro h;exact (Finset.singleton_ne_empty _) (congrArg (fun e:ActualPalmArrowIndex=>e.2.2) (Finset.mem_singleton.mp h)).symm),Finset.sum_singleton]
    simp [actualPalmRawTagArrowCoeff,RCLike.inner_apply,Complex.mul_re]
    calc
      _=(Real.sqrt (p i))^2*(actualPalmSiteAxis k (actualPalmDirection (actualNearestTagKind i)):ℝ)*
        (actualPalmSiteAxis l (actualPalmDirection (actualNearestTagKind i)):ℝ)*
          ((1-ρ)^2+(Real.sqrt (ρ*(1-ρ)))^2):=by ring
      _=_:=by rw [Real.sq_sqrt (hp i),Real.sq_sqrt (mul_nonneg hρ (sub_nonneg.mpr hρ1))];ring

  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro e hi hj
    have h1:e.1=i:=by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl <;> rfl
    have h2:e.1=j:=by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hj
      rcases hj with rfl|rfl <;> rfl
    exact hij (h1.symm.trans h2)

#print axioms actualPalmRawTagArrowVacancyEval
#print axioms actualPalmRawTagArrowCovariance
end
end ASEPTwoPin
