import SylvesterFrontier
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace SylvesterTriangle

def uniformOn (K : Set Plane) : Measure Plane :=
  (volume K)⁻¹ • volume.restrict K

def iidLaw (m : ℕ) (K : Set Plane) : Measure (Fin m → Plane) :=
  Measure.pi (fun _ => uniformOn K)

def successProbability (m : ℕ) (K : Set Plane) (A B : Plane) :=
  (iidLaw m K (success A B)).toReal

theorem uniformOn_probability (K : Set Plane) (hp : volume K ≠ 0) (hf : volume K ≠ ⊤) :
    IsProbabilityMeasure (uniformOn K) := by
  constructor
  simp [uniformOn, ENNReal.inv_mul_cancel hp hf]

theorem iidLaw_probability (m : ℕ) (K : Set Plane) (hp : volume K ≠ 0)
    (hf : volume K ≠ ⊤) : IsProbabilityMeasure (iidLaw m K) := by
  letI : IsProbabilityMeasure (uniformOn K) := uniformOn_probability K hp hf
  unfold iidLaw
  infer_instance

theorem iidLaw_area_one (m : ℕ) (K : Set Plane) (hm : MeasurableSet K)
    (hK : volume K = 1) :
    iidLaw m K = (volume : Measure (Fin m → Plane)).restrict (univ.pi fun _ => K) := by
  rw [show (volume : Measure (Fin m → Plane)) = Measure.pi (fun _ : Fin m => (volume : Measure Plane)) by rfl,
    Measure.restrict_pi_pi]
  simp [iidLaw,uniformOn,hK]

theorem success_relabel {m : ℕ} (A B : Plane) (e : Fin m ≃ Fin m) (x : Fin m → Plane) :
    x ∘ e ∈ success A B ↔ x ∈ success A B := by
  have hr : range (x ∘ e) = range x := by
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨e i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨e.symm i, by simp⟩
  simp only [success,mem_setOf_eq,hr,Function.comp_apply]
  exact ⟨fun h i => by simpa using h (e.symm i), fun h i => h (e i)⟩

theorem sameHeight_null (P : Plane) :
    (volume : Measure Plane) {q | q.2 = P.2} = 0 := by
  have h : {q : Plane | q.2=P.2} = univ ×ˢ {P.2} := by ext q; simp
  rw [h, MeasureTheory.Measure.volume_eq_prod, Measure.prod_prod]
  simp

theorem graphLine_null (s b : ℝ) :
    (volume : Measure Plane) {q | q.1 = b+s*q.2} = 0 := by
  have hm : MeasurableSet {q : Plane | q.1 = b+s*q.2} :=
    (isClosed_eq continuous_fst (continuous_const.add (continuous_const.mul continuous_snd))).measurableSet
  have h (x : ℝ) (hs : s ≠ 0) :
      (fun y : ℝ => (x,y)) ⁻¹' {q : Plane | q.1 = b+s*q.2} = {(x-b)/s} := by
    ext y
    change x=b+s*y ↔ y=(x-b)/s
    rw [eq_div_iff hs]
    constructor <;> intro hh <;> linarith [mul_comm y s]
  by_cases hz : s=0
  · subst s
    have he : {q : Plane | q.1 = b+0*q.2} = {b} ×ˢ univ := by ext q; simp
    rw [he, MeasureTheory.Measure.volume_eq_prod, Measure.prod_prod]
    simp
  · rw [MeasureTheory.Measure.volume_eq_prod, Measure.prod_apply hm]
    simp_rw [h _ hz, measure_singleton, lintegral_zero]

end SylvesterTriangle
