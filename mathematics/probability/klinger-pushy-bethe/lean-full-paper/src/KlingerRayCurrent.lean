import KlingerRayCylinder

noncomputable section
open Set MeasureTheory
open scoped BigOperators ENNReal NNReal
namespace PushyBethe

theorem rayEvent_partition (D : ℕ) (ω : Address→Bool) (a : Address) :
    rayEvent D ω a = ⋃ x∈childAddress D a,rayEvent D ω x := by
  ext η
  simp only [mem_iUnion,Finset.mem_coe]
  constructor
  · intro h
    let w := markField (ω,η)
    let x := rayWord D w (a.length+1)
    have hxlen : x.length=a.length+1 := rayWord_length D w _
    have hxa : x.take a.length=a := by rw [rayWord_take D w _ _ (by omega)]; exact h.2
    have hlt : a.length<x.length := by omega
    have he : x=a++[x[a.length]] := by
      have hh := List.take_succ_eq_append_getElem hlt; rw [hxa,←hxlen,List.take_length] at hh; exact hh -- replaced below
    have hj : x[a.length]<D := (rayWord_open D w (a.length+1) h.1).1 _ (List.getElem_mem _)
    refine ⟨x,childAddress_mem.mpr ⟨x[a.length],hj,he⟩,h.1,?_⟩
    change rayWord D w x.length=x
    rw [hxlen]
  · rintro ⟨x,hx,hη,hword⟩
    obtain ⟨j,hj,rfl⟩:=childAddress_mem.mp hx
    refine ⟨hη,?_⟩
    change rayWord D (markField (ω,η)) a.length=a
    have hh := congrArg (List.take a.length) (show rayWord D (markField (ω,η)) (a++[j]).length=a++[j] from hword)
    rw [rayWord_take D _ _ _ (by simp),List.take_left] at hh
    exact hh

theorem rayEvent_disjoint (D : ℕ) (ω : Address→Bool) (a x y : Address)
    (hx : x∈childAddress D a) (hy : y∈childAddress D a) (hne : x≠y) :
    Disjoint (rayEvent D ω x) (rayEvent D ω y) := by
  apply Set.disjoint_left.mpr
  intro η hx' hy'
  have he : x.length=y.length := (childAddress_length hx).trans (childAddress_length hy).symm
  have hxw : rayWord D (markField (ω,η)) x.length=x := hx'.2
  have hyw : rayWord D (markField (ω,η)) y.length=y := hy'.2
  rw [he,hyw] at hxw
  exact hne hxw.symm

theorem rayEvent_mass_conserve (D : ℕ) (ω : Address→Bool) (a : Address) (q : ℝ≥0) (hq : q≤1) :
    (∑ x∈childAddress D a,siteVacancyLaw Address q hq (rayEvent D ω x)) =
      siteVacancyLaw Address q hq (rayEvent D ω a) := by
  rw [rayEvent_partition D ω a,measure_biUnion_finset]
  · exact fun x hx y hy hne=>rayEvent_disjoint D ω a x y hx hy hne
  · exact fun x _=>rayEvent_measurable D ω x

def abstractRayCurrent (D : ℕ) (ω : Address→Bool) (q : ℝ≥0) (hq : q≤1) (a : Address) : ℝ :=
  (siteVacancyLaw Address q hq (rayEvent D ω a)).toReal/(thinningMass D q hq ω).toReal

theorem abstractRayCurrent_nonneg (D : ℕ) (ω : Address→Bool) (q : ℝ≥0) (hq : q≤1) (a : Address) :
    0≤abstractRayCurrent D ω q hq a := div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

theorem abstractRayCurrent_root (D : ℕ) (ω : Address→Bool) (q : ℝ≥0) (hq : q≤1)
    (h : 0<thinningMass D q hq ω) : abstractRayCurrent D ω q hq []=1 := by
  rw [abstractRayCurrent,rayEvent_nil]
  exact div_self (by
    change (thinningMass D q hq ω).toReal≠0
    exact (ENNReal.toReal_pos h.ne' (measure_ne_top _ _)).ne')

theorem abstractRayCurrent_conserve (D : ℕ) (ω : Address→Bool) (q : ℝ≥0) (hq : q≤1) (a : Address) :
    (∑ x∈childAddress D a,abstractRayCurrent D ω q hq x)=abstractRayCurrent D ω q hq a := by
  unfold abstractRayCurrent
  rw [←Finset.sum_div,←ENNReal.toReal_sum (fun x _=>measure_ne_top _ _),rayEvent_mass_conserve]

theorem abstractRayCurrent_zero (D : ℕ) (ω : Address→Bool) (q : ℝ≥0) (hq : q≤1) (a : Address)
    (h : ¬abstractOpen D ω a) : abstractRayCurrent D ω q hq a=0 := by
  simp [abstractRayCurrent,rayEvent_empty_of_not_open D ω a h]

theorem abstractRayCurrent_bound (D : ℕ) (ω : Address→Bool) (q : ℝ≥0) (hq : q≤1) (a : Address) :
    abstractRayCurrent D ω q hq a≤(q:ℝ)^a.length/(thinningMass D q hq ω).toReal := by
  unfold abstractRayCurrent
  apply div_le_div_of_nonneg_right _ ENNReal.toReal_nonneg
  simpa only [ENNReal.toReal_pow,ENNReal.coe_toReal] using
    ENNReal.toReal_mono (ENNReal.pow_ne_top ENNReal.coe_ne_top) (rayEvent_mass_bound D ω a q hq)

#print axioms rayEvent_partition
#print axioms abstractRayCurrent_conserve
#print axioms abstractRayCurrent_bound
end PushyBethe
