import LiebActualCountablePhysicalFiller
import LiebActualFillerMarginals

/-! Literal actual Cartesian normalized real Harriman density:
the original orthonormal-CDF proof applies to the physical
head/tail coordinate measure, with true measure-preserving finite Pi
transport. This also yields exact configuration mass. -/
set_option maxHeartbeats 3400000
noncomputable section
open MeasureTheory Filter Set Topology Complex
open scoped ENNReal BigOperators
namespace LiebFiniteSpinSewing
variable {N d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "Y" => (Fin N→E)
local notation "Z" => (Fin d→ℝ)

def actualCartesianTailHeadTail (N d : ℕ) :
    (Fin N→Fin (d+1)→ℝ) ≃ᵐ (Fin N→ℝ×(Fin d→ℝ)) :=
  MeasurableEquiv.piCongrRight (fun _=>actualCartesianHeadTail d)

theorem actual_cartesian_tail_head_tail_apply (x : Y) :
    actualCartesianTailHeadTail N d x=fun i=>(x i 0,(0:Fin (d+1)).removeNth (x i)) := by
  funext i
  exact actual_cartesian_head_tail_apply (x i)

theorem actual_cartesian_tail_head_tail_measure (N d : ℕ) :
    MeasurePreserving (actualCartesianTailHeadTail N d) (volume : Measure (Fin N→Fin (d+1)→ℝ))
      (Measure.pi (fun _ : Fin N=>(volume : Measure ℝ).prod (volume : Measure (Fin d→ℝ)))) :=
  measurePreserving_pi (fun _ : Fin N=>(volume : Measure (Fin (d+1)→ℝ))) _
    (fun _=>actual_cartesian_head_tail_measure d)

def actualPhysicalConsSplit (N d : ℕ) : (Fin (d+1)→ℝ)×(Fin N→Fin (d+1)→ℝ) ≃ᵐ (Fin (N+1)→Fin (d+1)→ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _=>Fin (d+1)→ℝ) (0:Fin (N+1))).symm

theorem actual_physical_cons_split_apply (x : E) (y : Y) :
    actualPhysicalConsSplit N d (x,y)=Fin.cons x y := by
  unfold actualPhysicalConsSplit
  rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
  change (0:Fin (N+1)).insertNth (α:=fun _=>E) x y=Fin.cons (α:=fun _=>E) x y
  rw [Fin.insertNth_zero]
  rfl

theorem actual_physical_cons_split_measure (N d : ℕ) :
    MeasurePreserving (actualPhysicalConsSplit N d)
      ((volume : Measure (Fin (d+1)→ℝ)).prod (volume : Measure (Fin N→Fin (d+1)→ℝ)))
      (volume : Measure (Fin (N+1)→Fin (d+1)→ℝ)) :=
  (volume_preserving_piFinSuccAbove (fun _=>Fin (d+1)→ℝ) (0:Fin (N+1))).symm _

theorem actual_harriman_physical_component_density (H : ActualHarrimanPhysicalInput d)
    (hMarg : ∀ᵐ t ∂volume,(∫ y : Z,(H.f ((0:Fin (d+1)).insertNth t y))^2)=(H.a t)^2) (x : E) :
    ((N+1:ℕ):ℝ)*(∫ y : Y,((H.config N).value (Fin.cons x y))^2)=(H.f x)^2 := by
  let e := actualCartesianHeadTail d
  let e' := actualCartesianTailHeadTail N d
  let f' (p : ℝ×Z) := H.f ((0:Fin (d+1)).insertNth p.1 p.2)
  have he (p : ℝ×Z) : e.symm p=(0:Fin (d+1)).insertNth p.1 p.2 := by
    unfold e actualCartesianHeadTail
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
    rfl
  have hfe : f'=H.f ∘ e.symm := by funext p; rw [Function.comp_apply,he]
  have hfM' : Measurable f' := hfe ▸ H.fMeasure.comp e.symm.measurable
  have hp := (actual_cartesian_head_tail_measure d).symm e
  have hF' : Integrable (fun p=>(f' p)^2) ((volume : Measure ℝ).prod (volume : Measure Z)) := by
    simp_rw [hfe,Function.comp_apply]
    exact (hp.integrable_comp_emb e.symm.measurableEmbedding).mpr
      ((memLp_two_iff_integrable_sq H.fMem.aestronglyMeasurable).mp H.fMem)
  have hC := actual_AC_interval_representation_continuous H.a H.da H.daMem H.aAC
  have hAI := (memLp_two_iff_integrable_sq H.aMem.aestronglyMeasurable).mp H.aMem
  have h := actual_normalized_harriman_slater_density volume H.a H.m H.posMass hC hAI H.aMass N f' hfM' hF' hMarg (e x)
  let G (y : Fin N→ℝ×Z) := ‖normalizedHarrimanSlater H.a H.m N f' (Fin.cons (e x) y)‖^2
  have hEq (y : Y) : ((H.config N).value (Fin.cons x y))^2=G (e' y) := by
    rw [actual_harriman_physical_config_value,actual_cartesian_Harriman_real_sq,actual_cartesian_normalized_Harriman_matches]
    unfold G
    have hArg : (fun i : Fin (N+1)=>((Fin.cons (α:=fun _=>E) x y) i 0,(0:Fin (d+1)).removeNth ((Fin.cons (α:=fun _=>E) x y) i)))=
      Fin.cons (α:=fun _=>ℝ×Z) (e x) (e' y) := by
      funext i
      refine Fin.cases ?_ (fun j=>?_) i
      · simp [e,actual_cartesian_head_tail_apply]
      · simp [e',actual_cartesian_tail_head_tail_apply]
    rw [hArg]
  simp_rw [hEq]
  rw [(actual_cartesian_tail_head_tail_measure N d).integral_comp e'.measurableEmbedding G]
  change ((N+1:ℕ):ℝ)*(∫ y,G y ∂(Measure.pi (fun _=>(volume : Measure ℝ).prod (volume : Measure Z))))=_
  have he' : f' (e x)=H.f x := by rw [hfe,Function.comp_apply,e.symm_apply_apply]
  exact h.trans (congrArg (fun a : ℝ=>a^2) he')

theorem actual_harriman_physical_component_mass (H : ActualHarrimanPhysicalInput d)
    (hMarg : ∀ᵐ t ∂volume,(∫ y : Z,(H.f ((0:Fin (d+1)).insertNth t y))^2)=(H.a t)^2) :
    (∫ x,((H.config N).value x)^2)=H.m/((N+1:ℕ):ℝ) := by
  let e := actualPhysicalConsSplit N d
  let G (p : E×Y) := ((H.config N).value (Fin.cons p.1 p.2))^2
  have hI := (memLp_two_iff_integrable_sq (H.config N).valueMem.aestronglyMeasurable).mp (H.config N).valueMem
  have hmp := actual_physical_cons_split_measure N d
  have hEq (p : E×Y) : e p=Fin.cons p.1 p.2 := by rcases p with ⟨x,y⟩; exact actual_physical_cons_split_apply x y
  have hG : Integrable G ((volume : Measure E).prod (volume : Measure Y)) := by
    have h := (hmp.integrable_comp_emb e.measurableEmbedding).mpr hI
    change Integrable (fun p : E×Y=>((H.config N).value (e p))^2) _ at h
    simp_rw [hEq] at h
    exact h
  have he : (∫ x,((H.config N).value x)^2)=∫ p,G p ∂(volume : Measure E).prod (volume : Measure Y) := by
    have h := (hmp.integral_comp e.measurableEmbedding (fun x=>((H.config N).value x)^2)).symm
    change (∫ x,((H.config N).value x)^2)=∫ p : E×Y,((H.config N).value (e p))^2 ∂_ at h
    simp_rw [hEq] at h
    exact h
  rw [he,integral_prod _ hG]
  have hN : (0:ℝ)<((N+1:ℕ):ℝ) := by positivity
  have hInner (x : E) : (∫ y : Y,G (x,y))=(H.f x)^2/((N+1:ℕ):ℝ) := by
    apply (eq_div_iff hN.ne').mpr
    simpa only [G,mul_comm] using actual_harriman_physical_component_density (N:=N) H hMarg x
  simp_rw [hInner]
  rw [integral_div,H.fMass]

#print axioms actual_cartesian_tail_head_tail_measure
#print axioms actual_physical_cons_split_measure
#print axioms actual_harriman_physical_component_density
#print axioms actual_harriman_physical_component_mass
end LiebFiniteSpinSewing
