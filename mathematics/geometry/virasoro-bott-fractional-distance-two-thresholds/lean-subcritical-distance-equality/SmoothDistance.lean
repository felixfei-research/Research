import SmoothPaths
import VirasoroFiber

noncomputable section
namespace VirasoroDistance
open Set Filter Function MeasureTheory
open scoped ENNReal Topology
open VirasoroCollapse

def smoothBaseDistance (s : ℝ) (a b : SmoothLift) : ℝ≥0∞ :=
  ⨅ p : {p : BasePath a b // p.JointSmooth}, p.val.length s

def smoothBottDistance (s : ℝ) (a b : CenterPoint) : ℝ≥0∞ :=
  ⨅ p : {p : CentralPath a b // p.JointSmooth}, p.val.length s

def smoothCycleBaseDistance (s : ℝ) (φ ψ : CircleEndpoint) : ℝ≥0∞ :=
  ⨅ a : {a : SmoothLift // circleEndpoint a = φ},
    ⨅ b : {b : SmoothLift // circleEndpoint b = ψ}, smoothBaseDistance s a.val b.val

def smoothCycleBottDistance (s : ℝ) (φ ψ : CircleEndpoint) (A B : ℝ) : ℝ≥0∞ :=
  ⨅ a : {a : SmoothLift // circleEndpoint a = φ},
    ⨅ b : {b : SmoothLift // circleEndpoint b = ψ}, smoothBottDistance s (a.val,A) (b.val,B)

theorem smooth_center_correction (ψ : SmoothLift) (A B s ε : ℝ)
    (hs₀ : 0≤s) (hs : s<3/2) (he : 0<ε) :
    ∃ P : CentralPath (ψ,A) (ψ,B), P.JointSmooth ∧ P.length s < ENNReal.ofReal ε := by
  obtain ⟨P,hS,hP⟩ := smooth_short_central_loop s (B-A) ε hs₀ hs he
  let Q := P.translate ψ A
  have hA : CenterPoint.translate (SmoothLift.idLift,0) ψ A = (ψ,A) := by
    simp [CenterPoint.translate,SmoothLift.id_rightComp,SmoothLift.id_bott]
  have hB : CenterPoint.translate (SmoothLift.idLift,B-A) ψ A = (ψ,B) := by
    simp [CenterPoint.translate,SmoothLift.id_rightComp,SmoothLift.id_bott]
  refine ⟨Q.castEnds hA hB,(hS.translate ψ A).castEnds hA hB,?_⟩
  rw [CentralPath.castEnds_length,CentralPath.translate_length]
  exact hP

theorem smoothBase_le_smoothBott (s : ℝ) (a b : CenterPoint) :
    smoothBaseDistance s a.1 b.1 ≤ smoothBottDistance s a b := by
  apply le_iInf
  intro p
  exact (iInf_le _ ⟨p.val.project,p.property.project⟩).trans (p.val.project_le s)

theorem actual_smooth_lift_distance_equality (φ ψ : SmoothLift) (A B s : ℝ)
    (hs₀ : 0≤s) (hs : s<3/2) : smoothBottDistance s (φ,A) (ψ,B) = smoothBaseDistance s φ ψ := by
  refine le_antisymm ?_ (smoothBase_le_smoothBott s (φ,A) (ψ,B))
  apply le_iInf
  intro P
  apply ENNReal.le_of_forall_pos_le_add
  intro ε he _
  obtain ⟨C,Q,hS,hQ⟩ := P.property.horizontalLift A s
  obtain ⟨R,hSR,hR⟩ := smooth_center_correction ψ C B s ε hs₀ hs (by exact_mod_cast he)
  have le := iInf_le (fun p : {p : CentralPath (φ,A) (ψ,B) // p.JointSmooth} => p.val.length s)
    ⟨Q.append R,hS.append hSR⟩
  change smoothBottDistance s (φ,A) (ψ,B) ≤ (Q.append R).length s at le
  rw [CentralPath.append_length,hQ] at le
  refine le.trans (add_le_add le_rfl ?_)
  have E : ENNReal.ofReal (ε:ℝ) = (ε:ℝ≥0∞) := by simp
  rw [E] at hR
  exact hR.le

/-- Both infima are taken independently over genuinely jointly smooth coordinate segments.
The loop and horizontal-lift operations stay inside this smaller class. -/
theorem actual_smooth_circle_distance_equality (φ ψ : CircleEndpoint) (A B s : ℝ)
    (hs₀ : 0≤s) (hs : s<3/2) :
    smoothCycleBottDistance s φ ψ A B = smoothCycleBaseDistance s φ ψ := by
  unfold smoothCycleBottDistance smoothCycleBaseDistance
  simp_rw [actual_smooth_lift_distance_equality _ _ _ _ _ hs₀ hs]

theorem cycleBase_le_smoothCycleBase (s : ℝ) (a b : CircleEndpoint) :
    cycleBaseDistance s a b ≤ smoothCycleBaseDistance s a b := by
  unfold cycleBaseDistance smoothCycleBaseDistance baseDistance smoothBaseDistance
  exact iInf_mono (fun a' => iInf_mono (fun b' => le_iInf fun p => iInf_le _ p.val))

theorem smoothCycleBase_self (φ : CircleEndpoint) (s : ℝ) : smoothCycleBaseDistance s φ φ = 0 := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep φ
  apply le_antisymm _ bot_le
  unfold smoothCycleBaseDistance smoothBaseDistance
  exact (iInf_le _ ⟨a,rfl⟩).trans ((iInf_le _ ⟨a,rfl⟩).trans (iInf_le _ (⟨BasePath.nil a,trivial⟩ : {p : BasePath a a // p.JointSmooth})))

/-- In this jointly smooth coordinate model, the entire zero-distance relation in the
intermediate range is equality of the projected circle-diffeomorphism class. -/
theorem actual_smooth_intermediate_central_fibers (φ ψ : CircleEndpoint) (A B s : ℝ)
    (hlo : 1/2 < s) (hhi : s < 3/2) :
    smoothCycleBottDistance s φ ψ A B = 0 ↔ φ = ψ := by
  rw [actual_smooth_circle_distance_equality φ ψ A B s (by linarith) hhi]
  constructor
  · intro H
    by_contra hn
    exact ((cycleBaseDistance_positive hn hlo).trans_le (cycleBase_le_smoothCycleBase s φ ψ)).ne' H
  · rintro rfl
    exact smoothCycleBase_self φ s

#print axioms smooth_center_correction
#print axioms actual_smooth_circle_distance_equality
#print axioms actual_smooth_intermediate_central_fibers
