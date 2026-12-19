import IntrinsicCriticalPathBalance
import CircleEndpoint

open Set Filter Topology Function MeasureTheory
open scoped ENNReal

noncomputable section
namespace VirasoroCritical
open VirasoroDistance
open VirasoroCircleLift

theorem physical_normSq_exponent_mono (u : ℝ→ℂ) :
    Monotone (fun s => VirasoroCollapse.normSq s u) := by
  intro s t h
  unfold VirasoroCollapse.normSq
  apply ENNReal.tsum_le_tsum
  intro k
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold VirasoroCollapse.coeffWeight
  exact Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg (k:ℝ)]) h

theorem central_leg_critical_speed_mono (p : CentralLeg) (x : ℝ) :
    Monotone (fun s => p.speed s x) := by
  intro s t h
  unfold CentralLeg.speed
  dsimp only
  have hmono := physical_normSq_exponent_mono (p.base.euler x) h
  split_ifs with hs htop ht
  · exact le_rfl
  · exact False.elim (htop (top_unique (hs ▸ hmono)))
  · exact le_top
  · exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt
      (add_le_add_right (ENNReal.toReal_mono ht hmono) _))

theorem central_path_critical_length_mono {a b : CenterPoint} (p : CentralPath a b) :
    Monotone p.length := by
  intro s t h
  induction p with
  | nil x => exact le_rfl
  | step l tail IH =>
    exact add_le_add (lintegral_mono (fun x=>central_leg_critical_speed_mono l x h)) IH

theorem smooth_cycle_bott_mono (φ ψ : CircleEndpoint) (A B : ℝ) :
    Monotone (fun s => smoothCycleBottDistance s φ ψ A B) := by
  intro s t hs
  unfold smoothCycleBottDistance smoothBottDistance
  exact iInf_mono (fun x => iInf_mono (fun y => iInf_mono (fun P =>
    central_path_critical_length_mono P.val hs)))

theorem smooth_cycle_bott_dominates_base (s : ℝ) (φ ψ : CircleEndpoint) (A B : ℝ) :
    cycleBaseDistance s φ ψ≤smoothCycleBottDistance s φ ψ A B := by
  unfold cycleBaseDistance smoothCycleBottDistance
  exact iInf_mono (fun x => iInf_mono (fun y =>
    (show baseDistance s x.val y.val≤smoothBaseDistance s x.val y.val from
      le_iInf fun P => iInf_le _ P.val).trans
      (smoothBase_le_smoothBott s (x.val,A) (y.val,B))))

theorem smooth_actual_bott_point_separation (φ ψ : CircleEndpoint) (A B s : ℝ)
    (hs : 3/2≤s) (hne : (φ,A)≠(ψ,B)) :
    0<smoothCycleBottDistance s φ ψ A B := by
  by_cases hφ : φ=ψ
  · subst ψ
    have hc : A≠B := fun E => hne (Prod.ext rfl E)
    exact (critical_cycle_same_projection_positive hc).trans_le
      (smooth_cycle_bott_mono φ φ A B hs)
  · exact (cycleBaseDistance_positive hφ (show (1/2:ℝ)<s by linarith)).trans_le
      (smooth_cycle_bott_dominates_base s φ ψ A B)

theorem actual_embedded_circle_critical_point_separation
    (f g : Circle→Circle) (hf : EmbeddedCircleDiffeo f) (hg : EmbeddedCircleDiffeo g)
    (A B s : ℝ) (hs : 3/2≤s) (hne : (f,A)≠(g,B)) :
    0 < intrinsicBottDistance s (f,A) (g,B) := by
  obtain ⟨a,ha⟩ := embedded_circle_diffeo_has_lift hf
  obtain ⟨b,hb⟩ := embedded_circle_diffeo_has_lift hg
  have heA : projectCenter (a,A)=(f,A) := Prod.ext ha rfl
  have heB : projectCenter (b,B)=(g,B) := Prod.ext hb rfl
  rw [←heA,←heB,intrinsic_bott_infimum]
  apply smooth_actual_bott_point_separation _ _ _ _ _ hs
  intro H
  have Hφ := congrArg (Prod.fst : CircleEndpoint×ℝ→CircleEndpoint) H
  have Hab := (endpoint_eq_iff_actual_eq a b).mp Hφ
  rw [ha,hb] at Hab
  exact hne (Prod.ext Hab (congrArg (Prod.snd : CircleEndpoint×ℝ→ℝ) H))

#print axioms actual_embedded_circle_critical_point_separation
end VirasoroCritical
