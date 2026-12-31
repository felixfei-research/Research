import GarriguePhysicalColumnTightness
import GarrigueColumnBasisTightness
import GarriguePhysicalCountableBasis

set_option maxHeartbeats 8000000
noncomputable section
open scoped ENNReal BigOperators
open MeasureTheory Set Filter Topology
namespace GarrigueFull
open LiebFiniteSpinSewing FermionicCompactness
variable {N d:ℕ} {ι κ:Type*} [Countable ι] [DecidableEq κ]
local notation "X" => (Fin (N+1)→Fin (d+1)→ℝ)
local notation "Y" => PhysicalConfig d N
local notation "P" => PhysicalPoint d
local notation "L" => Lp ℂ 2 (volume:Measure Y)
local notation "V" => complexFermionGraph

theorem physicalCanonical_compact {Ω:Set X} (p:ℕ→lp (fun _:ι=>V Ω) 2)
    (a:ℕ→P→ℝ) (a₀:P→ℝ) (hMeas:∀ n,Measurable (a n)) (hMeas₀:Measurable a₀)
    (hI:∀ n,Integrable (fun x=>a n x^2) volume) (hI₀:Integrable (fun x=>a₀ x^2) volume)
    (hρ:∀ n,physicalColumnDensity (p n)=ᵐ[volume] fun x=>a n x^2)
    (hConv:Tendsto (fun n=>∫ x,(a n x-a₀ x)^2) atTop (𝓝 0))
    (B:ℝ) (hB:∀ n,(∑' j,physicalKinetic (p n j))≤B)
    (hm:∀ n,‖physicalGraphColumns (p n)‖^2=1)
    (b:HilbertBasis κ ℂ L) (A:ℕ→L→L[ℂ] L)
    (hA:∀ n,(A n).adjoint=A n) (hEq:∀ n,(A n).comp (A n)=ensembleOperator (physicalGraphColumns (p n)))
    (hsA:∀ n,Summable (fun j=>‖A n (b j)‖^2)) (hMass:∀ n,(∑' j,‖A n (b j)‖^2)=1) :
    ∃ v:lp (fun _:κ=>L) 2,∃ φ:ℕ→ℕ,StrictMono φ ∧
      Tendsto (fun n=>canonicalColumns b (A (φ n)) (hsA (φ n))) atTop (𝓝 v) := by
  apply canonicalColumns_compact_subsequence b A hA hsA hMass
  intro ε hε
  obtain ⟨s,hs,o,m,hgrid⟩:=physicalColumnGrid_tight p a a₀ hMeas hMeas₀ hI hI₀ hρ hConv B hB (show 0<ε/4 by positivity)
  let S:=physicalGridSubspace (N:=N) (d:=d) hs o m
  let δ:=Real.sqrt (ε/4)
  have hδ:0<δ:=Real.sqrt_pos.mpr (by positivity)
  have hδsq:δ^2=ε/4:=Real.sq_sqrt (by positivity)
  obtain ⟨T,hT⟩:=basisTail_bound_by_finiteProjection b S hδ
  refine ⟨T,fun n=>?_⟩
  let u:=physicalGraphColumns (p n)
  have h1:Summable (fun i=>‖u i-S.starProjection (u i)‖^2) :=
    ensembleMap_summable (ContinuousLinearMap.id ℂ L-S.starProjection) _ (hilbertColumn_summable u)
  have h2:=hilbertColumn_summable u
  have hbd: (∑' i,‖basisTail b T (u i)‖^2)≤
      2*(∑' i,‖u i-S.starProjection (u i)‖^2)+2*δ^2*‖u‖^2 := by
    rw [hilbertColumn_norm_sq,←h1.tsum_mul_left,←h2.tsum_mul_left,←(h1.mul_left 2).tsum_add (h2.mul_left (2*δ^2))]
    exact (ensemble_basisTail_summable u b T).tsum_le_tsum (fun i=>hT (u i))
      ((h1.mul_left 2).add (h2.mul_left (2*δ^2)))
  rw [canonicalFactor_tail_columns_real u b (A n) (hA n) (hEq n) (hsA n) T]
  apply hbd.trans
  rw [hδsq,show ‖u‖^2=1 from hm n]
  have hh:=hgrid n
  change (∑' i,‖u i-S.starProjection (u i)‖^2)≤ε/4 at hh
  linarith

#print axioms physicalCanonical_compact
end GarrigueFull
