import VirasoroActualLoops

noncomputable section
namespace VirasoroDistance
open Set Function
open scoped ENNReal

theorem actual_center_correction (ψ : SmoothLift) (A B s ε : ℝ)
    (hs₀ : 0≤s) (hs : s<3/2) (he : 0<ε) :
    ∃ P : CentralPath (ψ,A) (ψ,B), P.length s < ENNReal.ofReal ε := by
  obtain ⟨P,hP⟩ := actual_short_central_loop s (B-A) ε hs₀ hs he
  let Q := P.translate ψ A
  have hA : CenterPoint.translate (SmoothLift.idLift,0) ψ A = (ψ,A) := by
    simp [CenterPoint.translate,SmoothLift.id_rightComp,SmoothLift.id_bott]
  have hB : CenterPoint.translate (SmoothLift.idLift,B-A) ψ A = (ψ,B) := by
    simp [CenterPoint.translate,SmoothLift.id_rightComp,SmoothLift.id_bott]
  refine ⟨Q.castEnds hA hB,?_⟩
  rw [CentralPath.castEnds_length,CentralPath.translate_length]
  exact hP

theorem actual_lift_distance_equality (φ ψ : SmoothLift) (A B s : ℝ)
    (hs₀ : 0≤s) (hs : s<3/2) : bottDistance s (φ,A) (ψ,B) = baseDistance s φ ψ := by
  refine le_antisymm ?_ (baseDistance_le_bottDistance s (φ,A) (ψ,B))
  apply le_iInf
  intro P
  apply ENNReal.le_of_forall_pos_le_add
  intro ε he _
  obtain ⟨C,Q,hQ⟩ := P.horizontalLift A s
  obtain ⟨R,hR⟩ := actual_center_correction ψ C B s ε hs₀ hs (by exact_mod_cast he)
  have le := iInf_le (fun p : CentralPath (φ,A) (ψ,B) => p.length s) (Q.append R)
  rw [CentralPath.append_length,hQ] at le
  refine le.trans (add_le_add le_rfl ?_)
  have E : ENNReal.ofReal (ε:ℝ) = (ε:ℝ≥0∞) := by simp
  rw [E] at hR
  exact hR.le

def SameCircleLift (φ ψ : SmoothLift) : Prop :=
  ∃ k : ℤ, ∀ x, φ.f x = ψ.f x + k • turn

instance liftSetoid : Setoid SmoothLift where
  r := SameCircleLift
  iseqv :=
    ⟨fun φ => ⟨0,fun x => by simp⟩,
      fun h => by
        obtain ⟨k,hk⟩ := h
        refine ⟨-k,fun x => ?_⟩
        rw [hk x,neg_zsmul,add_neg_cancel_right],
      fun h g => by
        obtain ⟨i,hi⟩ := h
        obtain ⟨j,hj⟩ := g
        refine ⟨i+j,fun x => ?_⟩
        rw [hi x,hj x,add_smul]
        abel⟩

abbrev CircleEndpoint := Quotient liftSetoid
def circleEndpoint (a : SmoothLift) : CircleEndpoint := Quotient.mk liftSetoid a

def cycleBaseDistance (s : ℝ) (φ ψ : CircleEndpoint) : ℝ≥0∞ :=
  ⨅ a : {a : SmoothLift // circleEndpoint a = φ},
    ⨅ b : {b : SmoothLift // circleEndpoint b = ψ}, baseDistance s a.val b.val

def cycleBottDistance (s : ℝ) (φ ψ : CircleEndpoint) (A B : ℝ) : ℝ≥0∞ :=
  ⨅ a : {a : SmoothLift // circleEndpoint a = φ},
    ⨅ b : {b : SmoothLift // circleEndpoint b = ψ}, bottDistance s (a.val,A) (b.val,B)

/-- For actual piecewise periodic smooth-lift charts modulo integer turns, the
original Fourier length infimum with central Bott velocity equals its base
length infimum in the subcritical range. -/
theorem actual_circle_distance_equality (φ ψ : CircleEndpoint) (A B s : ℝ)
    (hs₀ : 0≤s) (hs : s<3/2) :
    cycleBottDistance s φ ψ A B = cycleBaseDistance s φ ψ := by
  unfold cycleBottDistance cycleBaseDistance
  simp_rw [actual_lift_distance_equality _ _ _ _ _ hs₀ hs]

#print axioms actual_circle_distance_equality
end VirasoroDistance
end
