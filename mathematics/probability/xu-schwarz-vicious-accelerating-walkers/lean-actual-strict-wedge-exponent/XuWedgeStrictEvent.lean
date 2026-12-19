import XuWedgeTubeLaw

open MeasureTheory Set
open scoped Interval ENNReal
namespace XuLargeN

abbrev WedgePhase := (ℝ×ℝ)×(ℝ×ℝ)

noncomputable def phasePosition (B C : ℝ→ℝ) (z : WedgePhase) (t : ℝ) : ℝ×ℝ :=
  (physicalPosition 1 z.1.1 z.2.1 B t, physicalPosition 1 z.1.2 z.2.2 C t)

noncomputable def phaseTerminal (B C : ℝ→ℝ) (z : WedgePhase) : WedgePhase :=
  (phasePosition B C z 1,(physicalVelocity 1 z.2.1 B 1,physicalVelocity 1 z.2.2 C 1))

def survivesWedge (m : ℝ) (P : ℝ→ℝ×ℝ) : Prop :=
  ∀ t∈Icc (0:ℝ) 1, actualSlopeWedge m (P t)

/-- Generic full support of the pair of independent continuous Brownian coordinates
on the finite time interval: no wedge survival event is part of this input. -/
def IndependentBrownianSupport {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (B C : Ω→ℝ→ℝ) : Prop :=
  ∀ u v : ℝ→ℝ, Continuous u → Continuous v → u 0=0 → v 0=0 → ∀ e>0,
    0 < μ {ω | ∀ t∈Icc (0:ℝ) 1, |B ω t-u t| ≤ e ∧ |C ω t-v t| ≤ e}

theorem actual_wedge_detour_positive {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (B C : Ω→ℝ→ℝ) (hB : ∀ ω, Continuous (B ω)) (hC : ∀ ω, Continuous (C ω))
    (hb : IndependentBrownianSupport μ B C) {m M : ℝ} (hm : 0<m) (hml : m<M) :
    ∃ U : Set WedgePhase, IsOpen U ∧ (((1,0),(0,0)):WedgePhase)∈U ∧
      (∀ z∈U, actualSlopeWedge m z.1) ∧
      ∀ z∈U, 0 < μ {ω | survivesWedge M (phasePosition (B ω) (C ω) z) ∧
        ¬ survivesWedge m (phasePosition (B ω) (C ω) z) ∧
        actualSlopeWedge m (phaseTerminal (B ω) (C ω) z).1} := by
  obtain ⟨e,e0,E⟩ := detour_uniform_wedge_margin hm hml
  let a := (m+M)/2
  let w := detourDriver a
  let U : Set WedgePhase := {z | (|z.1.1-1|+|z.2.1| < e/4 ∧ |z.1.2|+|z.2.2| < e/4) ∧
    actualSlopeWedge m z.1}
  refine ⟨U,?_,?_,fun _ H => H.2,?_⟩
  · have H : IsOpen {z : WedgePhase | 0 < z.1.1 ∧ |z.1.2| < m*z.1.1} :=
      (isOpen_lt continuous_const (by fun_prop : Continuous (fun z : WedgePhase => z.1.1))).inter
        (isOpen_lt (by fun_prop : Continuous (fun z : WedgePhase => |z.1.2|))
          (by fun_prop : Continuous (fun z : WedgePhase => m*z.1.1)))
    exact ((isOpen_lt (by fun_prop : Continuous (fun z : WedgePhase => |z.1.1-1|+|z.2.1|)) continuous_const).inter
      (isOpen_lt (by fun_prop : Continuous (fun z : WedgePhase => |z.1.2|+|z.2.2|)) continuous_const)).inter H
  · change (_ ∧ _) ∧ actualSlopeWedge m (1,0)
    simp [actualSlopeWedge,hm,e0]
  · intro z hz
    have hw : Continuous w := continuous_iff_continuousAt.mpr fun t => (detour_driver_hasDerivAt a t).continuousAt
    have hw0 : w 0=0 := by simp [w,detourDriver]
    have H := hb (fun _ => 0) w continuous_const hw rfl (by exact hw0) (e/4) (by positivity)
    apply H.trans_le (measure_mono ?_)
    intro ω hω
    have hP (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
        |(phasePosition (B ω) (C ω) z t).1-(detourPath a t).1| ≤ e ∧
        |(phasePosition (B ω) (C ω) z t).2-(detourPath a t).2| ≤ e := by
      have X := physical_transport_tube z.1.1 z.2.1 1 0 (e/4) t (by positivity) ht
        (B ω) (fun _ => 0) (hB ω) continuous_const (fun s hs => (hω s hs).1)
      have Y := physical_transport_tube z.1.2 z.2.2 0 0 (e/4) t (by positivity) ht
        (C ω) w (hC ω) hw (fun s hs => (hω s hs).2)
      have X0 : physicalPosition 1 1 0 (fun _ => 0) t = (detourPath a t).1 := by
        simp [physicalPosition, physicalVelocity, tubeVelocityError, detourPath]
        congr 2 <;> ring
      have Y0 : physicalPosition 1 0 0 w t = (detourPath a t).2 := actual_detour_driven a t
      rw [X0,sub_zero] at X
      rw [Y0,sub_zero,sub_zero] at Y
      exact ⟨X.trans (by have := hz.1.1; linarith),Y.trans (by have := hz.1.2; linarith)⟩
    obtain ⟨hBig,hSmall,hEnd⟩ := E _ hP
    exact ⟨hBig,fun H => hSmall (H _ (by constructor <;> norm_num)),hEnd⟩

end XuLargeN
