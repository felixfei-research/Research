import GarrigueMixedStateDensity
import GarrigueExtractH1Columns

set_option maxHeartbeats 1200000
noncomputable section
open scoped ENNReal Topology
open MeasureTheory Filter Set
namespace GarrigueFull
open LiebFiniteSpinSewing FermionicCompactness
variable {m d:ℕ} {κ:Type*} [Countable κ] [DecidableEq κ]
local notation "E" => (Fin (d+1)→ℝ)
local notation "V" => (complexFermionGraph (N:=m+1) (d:=d))
local notation "K" => lp (fun _:κ=>ℂ) 2
local notation "S" => ActualSpinlessState m d K
local instance : InnerProductSpace ℝ K := InnerProductSpace.rclikeToReal ℂ K

def spinlessExtractColumns {Ω:Set E} (s:S Ω) : lp (fun _:κ=>V (actualPhysicalProductDomain (m+1) Ω)) 2 :=
  extractH1Columns (N:=m+1) (d:=d) (κ:=κ) s.val s.property.1 s.property.2.2

theorem spinlessExtractColumns_purified {Ω:Set E} (s:S Ω) :
    purifiedGraph (N:=m+1) (d:=d) (spinlessExtractColumns s)=s.val :=
  extractH1Columns_purified (N:=m+1) (d:=d) (κ:=κ) s.val s.property.1 s.property.2.2

theorem spinlessExtractColumns_mass {Ω:Set E} (s:S Ω) :
    ‖physicalGraphColumns (N:=m+1) (d:=d) (spinlessExtractColumns s)‖^2=1 := by
  calc
    _=(∫ x,‖(purifiedGraph (N:=m+1) (d:=d) (spinlessExtractColumns s)).1 x‖^2):=(purifiedGraph_mass (spinlessExtractColumns s)).symm
    _=(∫ x,‖s.val.1 x‖^2):=by rw [spinlessExtractColumns_purified]
    _=1:=s.property.2.1

theorem purifiedState_extractSpinless {Ω:Set E} (s:S Ω) :
    purifiedSpinlessState (spinlessExtractColumns s) (spinlessExtractColumns_mass s)=s :=
  Subtype.ext (spinlessExtractColumns_purified s)

#print axioms spinlessExtractColumns_purified
#print axioms spinlessExtractColumns_mass
#print axioms purifiedState_extractSpinless
end GarrigueFull
