import GarriguePhysicalTraceReindex
import GarriguePhysicalTraceEnergy
import GarrigueOriginalLiteralSearch
set_option maxHeartbeats 1800000
noncomputable section
open scoped ENNReal Topology BigOperators
open MeasureTheory Filter Set
namespace GarrigueFull
open LiebFiniteSpinSewing FermionicCompactness
variable {m d:ℕ} {ι κ:Type*} [Countable ι] [Countable κ] [DecidableEq κ]
local notation "E" => (Fin (d+1)→ℝ)
local notation "P" => PhysicalPoint d
local notation "Y" => PhysicalConfig d (m+1)
local notation "L" => Lp ℂ 2 (volume:Measure Y)
local notation "V" => (complexFermionGraph (N:=m+1) (d:=d))
local notation "R" => ActualDensityState m d

theorem originalMixedTrace_all_decompositions {Ω:Set E}
    (b:HilbertBasis κ ℂ L) (w:E→ℝ) (hw:Measurable w) {C:ℝ≥0∞} (hC:C≠⊤)
    (h:SmoothPotentialBound (H:=ℂ) volume (fun x=>ENNReal.ofReal (w x)) C)
    (r:R Ω)
    (p:lp (fun _:ι=>V (actualPhysicalProductDomain (m+1) Ω)) 2)
    (hm:‖physicalGraphColumns (N:=m+1) (d:=d) p‖^2=1)
    (hρ:physicalColumnDensity (N:=m+1) (d:=d) p=ᵐ[volume] fun x:P=>euclideanDensityRoot r x^2) :
    (∑' j,originalPureForm w (p j))∈originalMixedTraceSearch b w r := by
  classical
  have hRe : ∃ q:lp (fun _:κ=>V (actualPhysicalProductDomain (m+1) Ω)) 2,
      ensembleOperator q=ensembleOperator p ∧
      ensembleOperator (physicalGraphColumns (N:=m+1) (d:=d) q)=ensembleOperator (physicalGraphColumns (N:=m+1) (d:=d) p) :=
    physicalMixedTrace_reindex b p hm
  obtain ⟨q,hCov,hPhys⟩:=hRe
  let a:=physicalGraphColumns (N:=m+1) (d:=d) p
  have hTr:positiveTrace b (ensembleOperator a)=1:=by
    rw [ensembleOperator_trace b a (hilbertColumn_summable a),←hilbertColumn_norm_sq,show ‖a‖^2=1 from hm]
    simp
  have hρq:= (physicalGraphColumns_covariance_density q p hPhys).trans hρ
  have hE:=physicalMixedEnergy_covariance (N:=m+1) (d:=d) (ENNReal.measurable_ofReal.comp hw)
    (Eventually.of_forall fun _=>ENNReal.ofReal_ne_top) hC h p q hPhys.symm
  have he (z:V (actualPhysicalProductDomain (m+1) Ω)) :
      originalPureForm w z=actualPureEnergy (N:=m+1) (d:=d) (ENNReal.measurable_ofReal.comp hw)
        (Eventually.of_forall fun _=>ENNReal.ofReal_ne_top) hC h z :=
    (actualPureEnergy_literal (N:=m+1) (d:=d) (ENNReal.measurable_ofReal.comp hw) (Eventually.of_forall fun _=>ENNReal.ofReal_ne_top) hC h z).symm
  have hsum: (∑' j,originalPureForm w (p j))=∑' j,originalPureForm w (q j) := by
    simp_rw [he]
    rw [←actualMixedEnergy_trace (N:=m+1) (d:=d) (ENNReal.measurable_ofReal.comp hw)
      (Eventually.of_forall fun _=>ENNReal.ofReal_ne_top) hC h p,
      ←actualMixedEnergy_trace (N:=m+1) (d:=d) (ENNReal.measurable_ofReal.comp hw)
      (Eventually.of_forall fun _=>ENNReal.ofReal_ne_top) hC h q]
    exact hE
  exact ⟨ensembleOperator a,ensembleOperator_positive a (hilbertColumn_summable a),hTr,q,hPhys.symm,hρq,hsum⟩

#print axioms originalMixedTrace_all_decompositions
end GarrigueFull
