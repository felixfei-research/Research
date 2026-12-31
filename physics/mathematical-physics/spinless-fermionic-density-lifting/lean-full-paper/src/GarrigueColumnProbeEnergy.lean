import GarriguePhysicalColumnGrid
import GarrigueComplexGraphPairMap
import GarrigueClosedGraphEnergyLimit

set_option maxHeartbeats 4000000
noncomputable section
open scoped ENNReal BigOperators Topology
open MeasureTheory Set Filter
namespace GarrigueFull
open LiebFiniteSpinSewing
variable {V H K:Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {ι κ:Type*}

def columnProbeEnergy {J:Type*} [Fintype J] (F:J→V→L[ℂ] K)
    (p:lp (fun _:ι=>V) 2) : ℝ :=
  ∑ j:J,‖hilbertColumnMap (F j) p‖^2

theorem columnProbeEnergy_nonneg {J:Type*} [Fintype J] (F:J→V→L[ℂ] K)
    (p:lp (fun _:ι=>V) 2) : 0≤columnProbeEnergy F p :=
  Finset.sum_nonneg fun _ _=>sq_nonneg _

theorem columnProbeEnergy_covariance {J:Type*} [Fintype J] (F:J→V→L[ℂ] K)
    (p:lp (fun _:ι=>V) 2) (q:lp (fun _:κ=>V) 2)
    (h:ensembleOperator p=ensembleOperator q) : columnProbeEnergy F p=columnProbeEnergy F q := by
  obtain ⟨s,b,_⟩:=exists_hilbertBasis ℂ K
  apply Finset.sum_congr rfl
  intro j hj
  rw [hilbertColumn_norm_sq,hilbertColumn_norm_sq]
  exact ensembleOperator_boundedProbe_equal p q (hilbertColumn_summable p) (hilbertColumn_summable q) h (F j) b

theorem columnProbeEnergy_continuous {J:Type*} [Fintype J] (F:J→V→L[ℂ] K) :
    Continuous (columnProbeEnergy (ι:=ι) F) :=
  continuous_finset_sum _ fun j _=>(hilbertColumnMap (ι:=ι) (F j)).continuous.norm.pow 2

theorem columnProbeEnergy_lower {J:Type*} [Fintype J] (F:J→V→L[ℂ] K)
    (T:V→L[ℂ] H) (hTinj:Function.Injective T)
    (u:ℕ→lp (fun _:ι=>V) 2) (v:lp (fun _:ι=>V) 2)
    (M:ℝ) (hM:0≤M) (hU:∀ n,‖u n‖≤M) (hv:‖v‖≤M)
    (hT:Tendsto (fun n=>hilbertColumnMap T (u n)) atTop (𝓝 (hilbertColumnMap T v)))
    (B:ℝ) (hB:0≤B) (hE:∀ n,columnProbeEnergy F (u n)≤B) :
    columnProbeEnergy F v≤B :=
  bounded_graph_energy_limit (hilbertColumnMap T)
    (hilbertColumnMap_injective _ hTinj) u v M hM hU hv hT
    (fun j=>hilbertColumnMap (F j)) B hB hE

#print axioms columnProbeEnergy_covariance
#print axioms columnProbeEnergy_continuous
#print axioms columnProbeEnergy_lower
end GarrigueFull
