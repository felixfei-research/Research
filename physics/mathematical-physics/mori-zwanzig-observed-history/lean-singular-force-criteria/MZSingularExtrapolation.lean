import MZSingleDatumStrong
import MZRawDysonNecessity

open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace MZResidue

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem generatorLaplaceOne_graph_iff
    (L : H →ₗ.[ℂ] H) (U : ℝ → H →L[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (hg : MZRawDyson.GeneratedBy L U)
    (v f : H) :
    (v,f)∈L.graph ↔ generatorLaplaceOne U hU hc hu h0 f =
      generatorLaplaceOne U hU hc hu h0 v-v := by
  let B := generatorLaplaceOne U hU hc hu h0
  have hB : B (v-f)=v ↔ B f=B v-v := by
    rw [map_sub]
    constructor
    · intro hh
      calc
        B f = B v - (B v-B f) := by abel
        _ = _ := by rw [hh]
    · intro hh
      rw [hh]
      abel
  rw [← hB]
  constructor
  · intro hv
    simpa only [B,generatorLaplaceOne_apply,one_smul] using
      actual_laplace_recovers_generator_pair U hU hc hu h0 1 (by norm_num) ((hg _ _).mp hv)
  · intro hv
    have hR := actual_laplace_generator_pair U hU hc hu h0 1 (by norm_num) (v-f)
    have hD : InGeneratorGraph U (B (v-f)) (B (v-f)-(v-f)) := by
      simpa only [B,generatorLaplaceOne_apply,one_smul] using hR
    rw [hv,sub_sub_cancel] at hD
    exact (hg _ _).mpr hD

/-- A resolvent coordinate for the extrapolation force. The inclusion
of a force in the original Hilbert space is membership in range B, not
membership in the surrounding coordinate space. -/
def singularForceCoordinate (B : H →L[ℂ] H) (w : ℝ→H) (g : H) (t : ℝ) : H :=
  (B (primitive w t)-primitive w t)-B (w t-g)

theorem singularForceCoordinate_recovery
    (L : H →ₗ.[ℂ] H) (U : ℝ → H →L[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (hg : MZRawDyson.GeneratedBy L U)
    (w : ℝ→H) (g : H) (t : ℝ) :
    let B := generatorLaplaceOne U hU hc hu h0
    ∀ f, B f=singularForceCoordinate B w g t ↔
      (primitive w t,w t-g+f)∈L.graph := by
  intro B f
  rw [generatorLaplaceOne_graph_iff L U hU hc hu h0 hg]
  change B f=(B (primitive w t)-primitive w t)-B (w t-g) ↔
    B (w t-g+f)=B (primitive w t)-primitive w t
  rw [map_add,eq_sub_iff_add_eq,add_comm]

#print axioms singularForceCoordinate_recovery
end MZResidue
