import GarrigueMixedSearchValues
import GarriguePhysicalCovariance
import GarrigueCanonicalGraphLifting

set_option maxHeartbeats 1500000
noncomputable section
open scoped ENNReal Topology
open MeasureTheory Filter Set
namespace GarrigueFull
open LiebFiniteSpinSewing FermionicCompactness
variable {m d:ℕ} {κ:Type*} [Countable κ] [DecidableEq κ] [Nonempty κ]
local notation "E" => (Fin (d+1)→ℝ)
local notation "P" => PhysicalPoint d
local notation "Y" => PhysicalConfig d (m+1)
local notation "L" => Lp ℂ 2 (volume:Measure Y)
local notation "V" => (complexFermionGraph (N:=m+1) (d:=d))
local notation "R" => ActualDensityState m d

def physicalMixedTraceSearchValues {Ω:Set E} (b:HilbertBasis κ ℂ L)
    {w:E→ℝ≥0∞} (hw:Measurable w) (hf:∀ᵐ x ∂volume,w x≠⊤) {C:ℝ≥0∞} (hC:C≠⊤)
    (h:SmoothPotentialBound (H:=ℂ) volume w C) (r:R Ω) : Set ℝ :=
  {e|∃ Γ:L→L[ℂ] L,Γ.IsPositive ∧ positiveTrace b Γ=1 ∧
    ∃ p:lp (fun _:κ=>V (actualPhysicalProductDomain (m+1) Ω)) 2,
      Γ=ensembleOperator (physicalGraphColumns (N:=m+1) (d:=d) p) ∧
      physicalColumnDensity (N:=m+1) (d:=d) p=ᵐ[volume] (fun x:P=>euclideanDensityRoot r x^2) ∧
      e=actualMixedEnergy (N:=m+1) (d:=d) hw hf hC h p}

theorem physicalMixedTraceSearch_eq {Ω:Set E} (b:HilbertBasis κ ℂ L)
    {w:E→ℝ≥0∞} (hw:Measurable w) (hf:∀ᵐ x ∂volume,w x≠⊤) {C:ℝ≥0∞} (hC:C≠⊤)
    (h:SmoothPotentialBound (H:=ℂ) volume w C) (r:R Ω) :
    physicalMixedTraceSearchValues b hw hf hC h r=mixedSearchValues (κ:=κ) hw hf hC h r := by
  ext e
  constructor
  · rintro ⟨Γ,hΓ,hTr,p,hΓp,hρ,hE⟩
    have he:=ensembleOperator_trace b (physicalGraphColumns (N:=m+1) (d:=d) p) (hilbertColumn_summable _)
    rw [←hΓp,hTr,←hilbertColumn_norm_sq] at he
    have hn:=congrArg ENNReal.toReal he
    have hm:‖physicalGraphColumns (N:=m+1) (d:=d) p‖^2=1 := by simpa only [ENNReal.toReal_one,ENNReal.toReal_ofReal (sq_nonneg _)] using hn.symm
    exact ⟨p,hm,hρ,hE⟩
  · rintro ⟨p,hm,hρ,hE⟩
    let a:=physicalGraphColumns (N:=m+1) (d:=d) p
    have hTr:positiveTrace b (ensembleOperator a)=1:=by
      rw [ensembleOperator_trace b a (hilbertColumn_summable a),←hilbertColumn_norm_sq,show ‖a‖^2=1 from hm]
      simp
    exact ⟨ensembleOperator a,ensembleOperator_positive a (hilbertColumn_summable a),hTr,p,rfl,hρ,hE⟩

#print axioms physicalMixedTraceSearch_eq
end GarrigueFull
