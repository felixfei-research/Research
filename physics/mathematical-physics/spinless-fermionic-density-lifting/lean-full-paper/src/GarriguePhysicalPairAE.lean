import GarriguePhysicalPairForm

noncomputable section
open scoped ENNReal NNReal
open MeasureTheory Measure Set
namespace GarrigueFull
open LiebFiniteSpinSewing
variable {N d:ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "Y" => (Fin N→E)

theorem physical_pair_ae (P:E→Prop) (hP:MeasurableSet {x|P x})
    (h:∀ᵐ x ∂volume,P x) (i j:Fin (N+1)) (hij:i≠j) :
    ∀ᵐ z:X ∂volume,P (z i-z j) := by
  let T := physicalParticleCLE (d:=d) i
  obtain ⟨k,hk⟩ := physicalParticleCLE_spectator (d:=d) i j hij.symm
  have hA : ∀ᵐ p:Y×E ∂(volume.prod volume),P (p.2-p.1 k) := by
    apply (Measure.ae_prod_iff_ae_ae ?_).mpr
    · exact Filter.Eventually.of_forall fun y=>
        (measurePreserving_sub_right (volume:Measure E) (y k)).quasiMeasurePreserving.ae h
    · exact hP.preimage (measurable_snd.sub ((measurable_pi_apply k).comp measurable_fst))
  have hT := physicalParticleCLE_preserving (d:=d) i
  have hB : ∀ᵐ p:Y×E ∂volume.prod volume,P (T p i-T p j) := hA.mono fun p hp=>by
    simpa only [show T p i=p.2 from by rw [physicalParticleCLE_apply,Fin.insertNth_apply_same],show T p j=p.1 k from hk p] using hp
  rw [←hT.map_eq]
  exact T.toHomeomorph.measurableEmbedding.ae_map_iff.mpr hB

#print axioms physical_pair_ae
end GarrigueFull 
