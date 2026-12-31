import GarriguePhysicalColumnDensity
import GarrigueFiniteRankTail

set_option maxHeartbeats 8000000
noncomputable section
open scoped ENNReal BigOperators
open MeasureTheory Set Filter
namespace GarrigueFull
open LiebFiniteSpinSewing FermionicCompactness
variable {N d:ℕ} {ι:Type*} [Countable ι]
local notation "X" => (Fin (N+1)→Fin (d+1)→ℝ)
local notation "Y" => PhysicalConfig d N
local notation "I" => PhysicalAxis d N
local notation "L" => Lp ℂ 2 (volume:Measure Y)
local notation "V" => complexFermionGraph

def physicalKinetic {Ω:Set X} (z:V Ω) : ℝ := ∑ i:I,‖complexFermionJetMap Ω i z‖^2

theorem physicalKinetic_nonneg {Ω:Set X} (z:V Ω) : 0≤physicalKinetic z :=
  Finset.sum_nonneg fun _ _=>sq_nonneg _

theorem physicalKinetic_le {Ω:Set X} (z:V Ω) : physicalKinetic z≤‖z‖^2 := by
  rw [complexFermionGraph_norm_square]
  unfold physicalKinetic
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem physicalKinetic_summable {Ω:Set X} (p:lp (fun _:ι=>V Ω) 2) :
    Summable (fun j=>physicalKinetic (p j)) :=
  Summable.of_nonneg_of_le (fun _=>physicalKinetic_nonneg _) (fun _=>physicalKinetic_le _)
    (hilbertColumn_summable p)

theorem physicalColumnGrid_error {Ω:Set X} (p:lp (fun _:ι=>V Ω) 2)
    {s:ℝ} (hs:0<s) (o:ℝ) (m:ℕ) :
    (∑' j,‖physicalGraphColumns p j-(physicalGridSubspace (N:=N) (d:=d) hs o m).starProjection (physicalGraphColumns p j)‖^2)≤
      (∫ y in (⋃ j,physicalGridSets (N:=N) (d:=d) s o m j)ᶜ,columnProbability (physicalGraphColumns p) y)+
      (2:ℝ)^(Fintype.card I)*(Fintype.card I:ℝ)*s^2*(∑' j,physicalKinetic (p j)) := by
  let a:=physicalGraphColumns p
  let S:=physicalGridSubspace (N:=N) (d:=d) hs o m
  let c:ℝ:=(2:ℝ)^(Fintype.card I)*(Fintype.card I:ℝ)*s^2
  let U: Set Y := (⋃ j,physicalGridSets (N:=N) (d:=d) s o m j)ᶜ
  have hL : Summable (fun j=>‖a j-S.starProjection (a j)‖^2) :=
    ensembleMap_summable (ContinuousLinearMap.id ℂ L-S.starProjection) _ (hilbertColumn_summable a)
  have hR := columnProbability_restrict_summable a U
  have hK := physicalKinetic_summable p
  change (∑' j,‖a j-S.starProjection (a j)‖^2)≤(∫ y in U,columnProbability a y)+c*(∑' j,physicalKinetic (p j))
  rw [columnProbability_restrict,←hK.tsum_mul_left,←hR.tsum_add (hK.mul_left c)]
  apply hL.tsum_le_tsum _ (hR.add (hK.mul_left c))
  intro j
  have h := physicalGrid_projection_error (p j) hs o m
  change ‖euclideanFermionValueCLM Ω (p j)-S.starProjection (euclideanFermionValueCLM Ω (p j))‖^2 ≤
    (∫ y in U,‖euclideanFermionValue (p j) y‖^2)+c*physicalKinetic (p j) at h
  have hE : (euclideanFermionValueCLM Ω (p j):Y→ℂ)=ᵐ[volume] euclideanFermionValue (p j) := by
    rw [euclideanFermionValueCLM_eq]
    exact (euclideanFermionValue_memLp (p j)).coeFn_toLp
  have hE' : (∫ y in U,‖euclideanFermionValue (p j) y‖^2)=(∫ y in U,‖a j y‖^2) := by
    apply integral_congr_ae
    filter_upwards [hE.filter_mono (ae_mono Measure.restrict_le_self)] with y hy
    change ‖euclideanFermionValue (p j) y‖^2=‖euclideanFermionValueCLM Ω (p j) y‖^2
    rw [hy]
  rwa [hE'] at h

#print axioms physicalKinetic_le
#print axioms physicalKinetic_summable
#print axioms physicalColumnGrid_error
end GarrigueFull
