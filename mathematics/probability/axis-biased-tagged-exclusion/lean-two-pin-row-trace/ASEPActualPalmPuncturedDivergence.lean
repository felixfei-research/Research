import ASEPActualPalmLocalMean
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPuncturedDifference (z:Site) (f:Site→ℂ) (x:Site):ℂ:=
  if x=0 ∨ x= -z then 0 else f (x+z)-f x

theorem actualPuncturedDivergence (z:Site) (hz:z≠0) (f:Site→ℂ) (hf:Summable f) (hf0:f 0=0):
    (∑'x:Site,actualPuncturedDifference z f x)=f (-z)-f z:=by
  let e:=Equiv.addRight z
  have hft:Summable (fun x:Site=>f (x+z)):=(e.summable_iff).mpr hf
  have hfull:(∑'x:Site,(f (x+z)-f x))=0:=by
    rw [hft.tsum_sub hf]
    exact sub_eq_zero.mpr (e.tsum_eq f)
  have h1:Summable (fun x:Site=>if x=0 then f z else 0):=
    summable_of_ne_finset_zero (s:={0}) (by intro x hx; simp_all)
  have h2:Summable (fun x:Site=>if x= -z then f (-z) else 0):=
    summable_of_ne_finset_zero (s:={-z}) (by intro x hx; simp_all)
  have hneq:(-z:Site)≠0:=neg_ne_zero.mpr hz
  have hpoint:∀x:Site,actualPuncturedDifference z f x=
      (f (x+z)-f x)-(if x=0 then f z else 0)+(if x= -z then f (-z) else 0):=by
    intro x
    by_cases hx:x=0
    · subst x
      simp [actualPuncturedDifference,hf0,hneq,Ne.symm hneq]
    · by_cases h:x= -z
      · subst x
        simp [actualPuncturedDifference,hf0,hneq]
      · simp [actualPuncturedDifference,hx,h]
  simp_rw [hpoint]
  rw [(((hft.sub hf).sub h1).tsum_add h2),((hft.sub hf).tsum_sub h1),hfull,tsum_ite_eq,tsum_ite_eq]
  ring

def actualPuncturedSingletonCoefficient (g:Finset Site→ℂ) (x:Site):ℂ:=
  if x=0 then 0 else g {squeezeSite x}

theorem actualPuncturedSingletonSummable (V:Finset Site) (g:Finset Site→ℂ)
    (hG:∀B,¬B⊆V→g B=0):Summable (actualPuncturedSingletonCoefficient g):=by
  apply summable_of_ne_finset_zero (s:=V.image unSqueezeSite)
  intro x hx
  unfold actualPuncturedSingletonCoefficient
  split_ifs with h
  · rfl
  · apply hG
    intro hsub
    apply hx
    apply Finset.mem_image.mpr
    refine ⟨squeezeSite x,hsub (Finset.mem_singleton_self _),?_⟩
    exact unSqueeze_squeeze x h

#print axioms actualPuncturedDivergence
#print axioms actualPuncturedSingletonSummable
end
end ASEPTwoPin
