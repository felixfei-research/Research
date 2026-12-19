import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace AABFluid

def unitUniform : Measure ℝ := volume.restrict (Icc 0 1)
instance unitUniform_probability : IsProbabilityMeasure unitUniform := by
  constructor
  simp [unitUniform]

def unobserved {E : Type*} (u : E → ℝ) (e : E) (t : ℝ) : ℝ :=
  if t < u e then 1 else 0

def genuineArrival (E : Type*) [Fintype E] : Measure (E → ℝ) :=
  Measure.pi (fun _ : E => unitUniform)

theorem unitUniform_late {t : ℝ} (ht : 0 ≤ t) :
    unitUniform (Ioi t) = ENNReal.ofReal (1-t) := by
  rw [unitUniform,Measure.restrict_apply measurableSet_Ioi]
  have hh : Ioi t ∩ Icc (0:ℝ) 1 = Ioc t 1 := by
    ext x
    simp only [mem_inter_iff,mem_Ioi,mem_Icc,mem_Ioc]
    constructor
    · rintro ⟨hx,_,hy⟩; exact ⟨hx,hy⟩
    · rintro ⟨hx,hy⟩; exact ⟨hx,ht.trans hx.le,hy⟩
  rw [hh,Real.volume_Ioc]

theorem actual_coordinates_independent (E : Type*) [Fintype E] :
    iIndepFun (fun e (u : E → ℝ) => u e) (genuineArrival E) := by
  exact iIndepFun_pi fun _ => measurable_id.aemeasurable

theorem actual_arrival_late (E : Type*) [Fintype E] (e : E) {t : ℝ}
    (ht : 0 ≤ t) :
    genuineArrival E {u | t < u e} = ENNReal.ofReal (1-t) := by
  have hm := measurePreserving_eval (fun _ : E => unitUniform) e
  change genuineArrival E ((fun u : E → ℝ => u e) ⁻¹' Ioi t) = _
  rw [← Measure.map_apply hm.measurable measurableSet_Ioi]
  exact hm.map_eq ▸ unitUniform_late ht

/-- A past cylinder leaves the tagged edge unseen, while its other
coordinates may be restricted by arbitrary measurable observations. -/
theorem actual_survival_cylinder_ratio (E : Type*) [Fintype E] [DecidableEq E] (e : E)
    (V : E → Set ℝ) {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) (ht1 : t < 1)
    (hV : V e = Ioi t) :
    genuineArrival E (univ.pi V ∩ {u | s < u e}) =
      (ENNReal.ofReal (1-s) / ENNReal.ofReal (1-t)) * genuineArrival E (univ.pi V) := by
  have hset : (univ.pi V ∩ {u : E → ℝ | s < u e}) = univ.pi (Function.update V e (Ioi s)) := by
    ext u
    simp only [mem_inter_iff,mem_univ_pi,Set.mem_setOf_eq]
    constructor
    · rintro ⟨hu,he⟩ x
      by_cases hx : x=e
      · subst x; simpa using he
      · rw [Function.update_of_ne hx]; exact hu x
    · intro hu
      have hh : s < u e := by simpa using hu e
      refine ⟨fun x => ?_, hh⟩
      by_cases hx : x=e
      · subst x; rw [hV]; exact hts.trans_lt hh
      · simpa only [Function.update_of_ne hx] using hu x
  have hp : ENNReal.ofReal (1-t) ≠ 0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr ht1)).ne'
  rw [hset, genuineArrival, Measure.pi_pi,Measure.pi_pi,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ e),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ e)]
  simp only [Function.update_self,hV,unitUniform_late ht,unitUniform_late (ht.trans hts)]
  have hprod :
      (∏ x ∈ Finset.univ.erase e, unitUniform (Function.update V e (Ioi s) x)) =
        ∏ x ∈ Finset.univ.erase e, unitUniform (V x) := by
    exact Finset.prod_congr rfl (fun x hx => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)])
  rw [hprod,← mul_assoc,ENNReal.div_mul_cancel hp ENNReal.ofReal_ne_top]

#print axioms actual_survival_cylinder_ratio
#print axioms actual_arrival_late
#print axioms actual_coordinates_independent
end AABFluid
