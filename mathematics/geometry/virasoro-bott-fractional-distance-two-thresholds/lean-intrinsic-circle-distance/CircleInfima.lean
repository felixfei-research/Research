import CircleMetric
import SmoothDistance

open Real Set Function
open scoped ENNReal
noncomputable section
namespace VirasoroCircleLift
open VirasoroDistance (SmoothLift BaseLeg CentralLeg CenterPoint BasePath CentralPath
  circleEndpoint smoothCycleBaseDistance smoothCycleBottDistance smoothBaseDistance smoothBottDistance)

def IntrinsicBasePath.castEnds {a b c d} (P : IntrinsicBasePath a b)
    (h : a=c) (k : b=d) : IntrinsicBasePath c d := h ▸ k ▸ P

theorem IntrinsicBasePath.castEnds_len {a b c d} (P : IntrinsicBasePath a b)
    (h : a=c) (k : b=d) (s : ℝ) : (P.castEnds h k).length s = P.length s := by
  cases h; cases k; rfl

def IntrinsicCentralPath.castEnds {a b c d} (P : IntrinsicCentralPath a b)
    (h : a=c) (k : b=d) : IntrinsicCentralPath c d := h ▸ k ▸ P

theorem IntrinsicCentralPath.castEnds_len {a b c d} (P : IntrinsicCentralPath a b)
    (h : a=c) (k : b=d) (s : ℝ) : (P.castEnds h k).length s = P.length s := by
  cases h; cases k; rfl

theorem projected_base_path {A B : SmoothLift} (P : BasePath A B) (hP : P.JointSmooth) (s : ℝ) :
    ∃ Q : IntrinsicBasePath (projectedMap A) (projectedMap B), Q.length s = P.length s := by
  induction P with
  | nil => exact ⟨.nil _,rfl⟩
  | step p tail IH =>
    let L := toProjectedLeg hP.1
    obtain ⟨R,hR⟩ := IH hP.2
    have hfin : L.q.f L.q.T = projectedMap (p.lift p.duration) :=
      (L.projected _).trans (congrArg (fun t => projectedMap (p.lift t)) L.duration)
    let Q := IntrinsicBasePath.step L.q (R.castEnds hfin.symm rfl)
    refine ⟨Q.castEnds (L.projected 0) rfl,?_⟩
    rw [IntrinsicBasePath.castEnds_len]
    change L.q.length s + (R.castEnds hfin.symm rfl).length s = p.length s + tail.length s
    rw [IntrinsicBasePath.castEnds_len,L.same_length,hR]

theorem projected_central_path {A B : CenterPoint} (P : CentralPath A B)
    (hP : P.JointSmooth) (s : ℝ) :
    ∃ Q : IntrinsicCentralPath (projectCenter A) (projectCenter B), Q.length s = P.length s := by
  induction P with
  | nil => exact ⟨.nil _,rfl⟩
  | step p tail IH =>
    let L := toProjectedCentralLeg hP.1
    obtain ⟨R,hR⟩ := IH hP.2
    have hs : L.q.start = projectCenter p.start := by
      apply Prod.ext
      · change L.q.base.f 0 = projectedMap (p.base.lift 0)
        rw [L.base,L.L.projected]
      · exact L.center ⟨le_rfl,p.base.duration_pos.le⟩
    have hf : L.q.finish = projectCenter p.finish := by
      have D : L.q.base.T = p.base.duration := congrArg IntrinsicBaseLeg.T L.base |>.trans L.L.duration
      apply Prod.ext
      · change L.q.base.f L.q.base.T = projectedMap (p.base.lift p.base.duration)
        rw [D,L.base,L.L.projected]
      · change L.q.A (L.q.base.T) = p.A p.base.duration
        rw [D]
        exact L.center ⟨p.base.duration_pos.le,le_rfl⟩
    let Q := IntrinsicCentralPath.step L.q (R.castEnds hf.symm rfl)
    refine ⟨Q.castEnds hs rfl,?_⟩
    rw [IntrinsicCentralPath.castEnds_len]
    change L.q.length s + (R.castEnds hf.symm rfl).length s = p.length s + tail.length s
    rw [IntrinsicCentralPath.castEnds_len,L.same_length,hR]

def intrinsicBaseDistance (s : ℝ) (a b : Circle → Circle) : ℝ≥0∞ :=
  ⨅ P : IntrinsicBasePath a b, P.length s

def intrinsicBottDistance (s : ℝ) (a b : CircleCenterPoint) : ℝ≥0∞ :=
  ⨅ P : IntrinsicCentralPath a b, P.length s

theorem endpoint_eq_iff_actual_eq (A B : SmoothLift) :
    circleEndpoint A = circleEndpoint B ↔ projectedMap A = projectedMap B := by
  rw [projectedMap_same_iff]
  constructor
  · intro h
    have H : VirasoroDistance.SameCircleLift A B := Quotient.exact h
    obtain ⟨k,hk⟩ := H
    exact ⟨k,fun x => by simpa [zsmul_eq_mul] using hk x⟩
  · rintro ⟨k,hk⟩
    exact Quotient.sound (show VirasoroDistance.SameCircleLift A B from
      ⟨k,fun x => by simpa [zsmul_eq_mul] using hk x⟩)

theorem intrinsic_base_infimum (s : ℝ) (A B : SmoothLift) :
    intrinsicBaseDistance s (projectedMap A) (projectedMap B) =
      smoothCycleBaseDistance s (circleEndpoint A) (circleEndpoint B) := by
  apply le_antisymm
  · refine le_iInf fun a => le_iInf fun b => le_iInf fun q => ?_
    have ha := (endpoint_eq_iff_actual_eq _ _).mp a.property
    have hb := (endpoint_eq_iff_actual_eq _ _).mp b.property
    obtain ⟨P,hP⟩ := projected_base_path q.val q.property s
    exact (iInf_le (fun r => IntrinsicBasePath.length r s) (P.castEnds ha hb)).trans_eq
      ((P.castEnds_len ha hb s).trans hP)
  · refine le_iInf fun p => ?_
    obtain ⟨b,hb,Q,hQ,he⟩ := intrinsic_base_path_lifts_from p s A rfl
    let a' : {a : SmoothLift // circleEndpoint a = circleEndpoint A} := ⟨A,rfl⟩
    let b' : {b : SmoothLift // circleEndpoint b = circleEndpoint B} :=
      ⟨b,(endpoint_eq_iff_actual_eq _ _).mpr hb⟩
    calc
      _ ≤ smoothBaseDistance s A b := (iInf_le _ a').trans (iInf_le _ b')
      _ ≤ Q.length s := iInf_le (fun q : {q : BasePath A b // q.JointSmooth} => q.val.length s) ⟨Q,hQ⟩
      _ = p.length s := he

theorem intrinsic_bott_infimum (s : ℝ) (A B : CenterPoint) :
    intrinsicBottDistance s (projectCenter A) (projectCenter B) =
      smoothCycleBottDistance s (circleEndpoint A.1) (circleEndpoint B.1) A.2 B.2 := by
  apply le_antisymm
  · refine le_iInf fun a => le_iInf fun b => le_iInf fun q => ?_
    have ha : projectCenter (a.val,A.2) = projectCenter A :=
      Prod.ext ((endpoint_eq_iff_actual_eq _ _).mp a.property) rfl
    have hb : projectCenter (b.val,B.2) = projectCenter B :=
      Prod.ext ((endpoint_eq_iff_actual_eq _ _).mp b.property) rfl
    obtain ⟨P,hP⟩ := projected_central_path q.val q.property s
    exact (iInf_le (fun r => IntrinsicCentralPath.length r s) (P.castEnds ha hb)).trans_eq
      ((P.castEnds_len ha hb s).trans hP)
  · refine le_iInf fun p => ?_
    obtain ⟨b,hb,Q,hQ,he⟩ := intrinsic_central_path_lifts_from p s A rfl
    let a' : {a : SmoothLift // circleEndpoint a = circleEndpoint A.1} := ⟨A.1,rfl⟩
    let b' : {b : SmoothLift // circleEndpoint b = circleEndpoint B.1} :=
      ⟨b.1,(endpoint_eq_iff_actual_eq _ _).mpr (congrArg Prod.fst hb)⟩
    have h2 : b.2 = B.2 := congrArg (Prod.snd : CircleCenterPoint → ℝ) hb
    have hEd : (b.1,B.2) = b := Prod.ext rfl h2.symm
    calc
      _ ≤ smoothBottDistance s (A.1,A.2) (b.1,B.2) := (iInf_le _ a').trans (iInf_le _ b')
      _ = smoothBottDistance s A b := by rw [hEd]
      _ ≤ Q.length s := iInf_le (fun q : {q : CentralPath A b // q.JointSmooth} => q.val.length s) ⟨Q,hQ⟩
      _ = p.length s := he

theorem actual_intrinsic_smooth_circle_distance_equality (s : ℝ) (A B : SmoothLift)
    (a b : ℝ) (hs₀ : 0≤s) (hs : s<3/2) :
    intrinsicBottDistance s (projectedMap A,a) (projectedMap B,b) =
      intrinsicBaseDistance s (projectedMap A) (projectedMap B) := by
  change intrinsicBottDistance s (projectCenter (A,a)) (projectCenter (B,b)) = _
  rw [intrinsic_bott_infimum, intrinsic_base_infimum]
  exact VirasoroDistance.actual_smooth_circle_distance_equality _ _ _ _ _ hs₀ hs

#print axioms actual_intrinsic_smooth_circle_distance_equality
end VirasoroCircleLift
