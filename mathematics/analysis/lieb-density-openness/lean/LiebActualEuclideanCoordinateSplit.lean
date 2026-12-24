import LiebActualMultiMarginalWeakPartial

/-! The actual Euclidean retained coordinate split is not an
assumed measure model. Insertion/removal is a two-sided continuous
coordinate permutation, measure preserving for Lebesgue product
volume by the exact finite-Pi and product-swap identities. -/
set_option maxHeartbeats 2000000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal
namespace LiebFiniteSpinSewing
variable {n : ℕ}
def actualRetainedCoordinateSplit (j : Fin (n+1)) : ((Fin n→ℝ)×ℝ) ≃ᵐ (Fin (n+1)→ℝ) :=
  MeasurableEquiv.prodComm.trans (MeasurableEquiv.piFinSuccAbove (fun _=>ℝ) j).symm

theorem actualRetainedCoordinateSplit_apply (j : Fin (n+1)) (z : Fin n→ℝ) (t : ℝ) :
    actualRetainedCoordinateSplit j (z,t)=j.insertNth t z := by
  rw [actualRetainedCoordinateSplit,MeasurableEquiv.trans_apply,MeasurableEquiv.piFinSuccAbove_symm_apply]
  rfl

theorem actualRetainedCoordinateSplit_symm_apply (j : Fin (n+1)) (x : Fin (n+1)→ℝ) :
    (actualRetainedCoordinateSplit j).symm x=(j.removeNth x,x j) := by
  unfold actualRetainedCoordinateSplit
  change Prod.swap (MeasurableEquiv.piFinSuccAbove (fun _=>ℝ) j x)=_
  rw [MeasurableEquiv.piFinSuccAbove_apply,Fin.insertNthEquiv_symm_apply]
  rfl

theorem actualRetainedCoordinateSplit_continuous (j : Fin (n+1)) :
    Continuous (actualRetainedCoordinateSplit j) := by
  apply continuous_pi
  intro i
  by_cases he : i=j
  · subst i
    have heq (p : (Fin n→ℝ)×ℝ) : actualRetainedCoordinateSplit j p j=p.2 := by
      rcases p with ⟨z,t⟩
      rw [actualRetainedCoordinateSplit_apply,Fin.insertNth_apply_same]
    simpa only [heq] using (continuous_snd : Continuous (fun p : (Fin n→ℝ)×ℝ=>p.2))
  · obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq he
    rw [←hk]
    have heq (p : (Fin n→ℝ)×ℝ) : actualRetainedCoordinateSplit j p (j.succAbove k)=p.1 k := by
      rcases p with ⟨z,t⟩
      rw [actualRetainedCoordinateSplit_apply,Fin.insertNth_apply_succAbove]
    simpa only [heq] using ((continuous_apply k).comp continuous_fst :
      Continuous (fun p : (Fin n→ℝ)×ℝ=>p.1 k))

theorem actualRetainedCoordinateSplit_symm_continuous (j : Fin (n+1)) :
    Continuous (actualRetainedCoordinateSplit j).symm := by
  have heq (x : Fin (n+1)→ℝ) := actualRetainedCoordinateSplit_symm_apply j x
  have h : Continuous (fun x : Fin (n+1)→ℝ=>(j.removeNth x,x j)) :=
    (continuous_pi fun k=>continuous_apply (j.succAbove k)).prodMk (continuous_apply j)
  convert h using 1

theorem actualRetainedCoordinateSplit_measure (j : Fin (n+1)) :
    MeasurePreserving (actualRetainedCoordinateSplit j) ((volume : Measure (Fin n→ℝ)).prod (volume : Measure ℝ))
      (volume : Measure (Fin (n+1)→ℝ)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _=>ℝ) j
  have h : MeasurePreserving e (volume : Measure (Fin (n+1)→ℝ)) ((volume : Measure ℝ).prod (volume : Measure (Fin n→ℝ))) :=
    volume_preserving_piFinSuccAbove (fun _=>ℝ) j
  exact (h.symm e).comp (Measure.measurePreserving_swap (μ:=(volume : Measure (Fin n→ℝ))) (ν:=(volume : Measure ℝ)))

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y]
variable (ν : Measure Y) [SFinite ν]

def actualFullCoordinateSplit (j : Fin (n+1)) :
    (Fin n→ℝ)×(ℝ×Y) ≃ᵐ (Fin (n+1)→ℝ)×Y :=
  MeasurableEquiv.prodAssoc.symm.trans ((actualRetainedCoordinateSplit j).prodCongr (MeasurableEquiv.refl Y))

theorem actualFullCoordinateSplit_apply (j : Fin (n+1)) (z : Fin n→ℝ) (t : ℝ) (y : Y) :
    actualFullCoordinateSplit j (z,(t,y))=(j.insertNth t z,y) := by
  change (actualRetainedCoordinateSplit j (z,t),y)=_
  rw [actualRetainedCoordinateSplit_apply]

theorem actualFullCoordinateSplit_continuous (j : Fin (n+1)) :
    Continuous (actualFullCoordinateSplit (Y:=Y) j) := by
  change Continuous (fun p : (Fin n→ℝ)×(ℝ×Y)=>(actualRetainedCoordinateSplit j (p.1,p.2.1),p.2.2))
  exact ((actualRetainedCoordinateSplit_continuous j).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
    (continuous_snd.comp continuous_snd)

theorem actualFullCoordinateSplit_symm_continuous (j : Fin (n+1)) :
    Continuous (actualFullCoordinateSplit (Y:=Y) j).symm := by
  change Continuous (fun p : (Fin (n+1)→ℝ)×Y=>(((actualRetainedCoordinateSplit j).symm p.1).1,
    (((actualRetainedCoordinateSplit j).symm p.1).2,p.2)))
  have h := (actualRetainedCoordinateSplit_symm_continuous j).comp (continuous_fst : Continuous (fun p : (Fin (n+1)→ℝ)×Y=>p.1))
  exact (continuous_fst.comp h).prodMk ((continuous_snd.comp h).prodMk continuous_snd)

theorem actualFullCoordinateSplit_measure (j : Fin (n+1)) :
    MeasurePreserving (actualFullCoordinateSplit (Y:=Y) j) ((volume : Measure (Fin n→ℝ)).prod ((volume : Measure ℝ).prod ν))
      ((volume : Measure (Fin (n+1)→ℝ)).prod ν) := by
  exact ((actualRetainedCoordinateSplit_measure j).prod (MeasurePreserving.id ν)).comp
    ((measurePreserving_prodAssoc (volume : Measure (Fin n→ℝ)) (volume : Measure ℝ) ν).symm MeasurableEquiv.prodAssoc)

theorem actual_coordinate_pullback_hasCompactSupport
    {X X' W : Type*} [TopologicalSpace X] [TopologicalSpace X'] [T2Space X] [MeasurableSpace X] [MeasurableSpace X']
    [Zero W] (e : X ≃ᵐ X') (he : Continuous e.symm) (F : X'→W) (hF : HasCompactSupport F) :
    HasCompactSupport (F ∘ e) := by
  have hK : IsCompact (e.symm '' tsupport F) := hF.isCompact.image he
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hK.isClosed
  intro x hx
  exact ⟨e x,subset_closure hx,e.symm_apply_apply x⟩

#print axioms actualRetainedCoordinateSplit_measure
#print axioms actualRetainedCoordinateSplit_continuous
#print axioms actualRetainedCoordinateSplit_symm_continuous
#print axioms actualFullCoordinateSplit_measure
#print axioms actualFullCoordinateSplit_continuous
#print axioms actualFullCoordinateSplit_symm_continuous
#print axioms actual_coordinate_pullback_hasCompactSupport
end LiebFiniteSpinSewing

