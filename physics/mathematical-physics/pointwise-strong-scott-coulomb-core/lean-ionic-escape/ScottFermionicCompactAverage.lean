import ScottFermionicCoulombHamiltonian

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {d N s:ℕ}
local notation "L" => Lp (SpinSpace N s) 2 (volume:Measure (Space (d+3)))
local notation "G" => Equiv.Perm (Fin N)
local notation "∞s" => ((⊤:ℕ∞):WithTop ℕ∞)
set_option maxHeartbeats 1500000

def averagePhysicalField (idx:Fin (d+3)≃Fin N×Fin 3)(f:Space (d+3)→SpinSpace N s)(x:Space (d+3)):SpinSpace N s:=
  (Fintype.card G:ℂ)⁻¹ • ∑ σ:G,electronSign σ • electronSpinExchange σ (f (electronCoordinateExchange idx σ x))

theorem average_physical_smooth (idx:Fin (d+3)≃Fin N×Fin 3)(f:Space (d+3)→SpinSpace N s)
    (hf:ContDiff ℝ ∞s f):ContDiff ℝ ∞s (averagePhysicalField idx f):=by
  unfold averagePhysicalField
  apply ContDiff.const_smul
  apply ContDiff.sum
  intro σ _
  apply ContDiff.const_smul
  let U:SpinSpace N s→L[ℝ] SpinSpace N s:=(electronSpinExchange σ).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  let R:Space (d+3)→L[ℝ] Space (d+3):=(electronCoordinateExchange idx σ).toContinuousLinearEquiv.toContinuousLinearMap
  exact U.contDiff.comp (hf.comp R.contDiff)

theorem average_physical_compact (idx:Fin (d+3)≃Fin N×Fin 3)(f:Space (d+3)→SpinSpace N s)
    (hf:HasCompactSupport f):HasCompactSupport (averagePhysicalField idx f):=by
  obtain ⟨R,hR⟩:∃ R,tsupport f⊆closedBall 0 R:=
    (show IsCompact (tsupport f) from hf).isBounded.subset_closedBall 0
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Space (d+3)) R)
  intro x hx
  by_contra hn
  have he (σ:G):f (electronCoordinateExchange idx σ x)=0:=by
    by_contra hz
    have hmem:electronCoordinateExchange idx σ x ∈ tsupport f:=subset_tsupport _ hz
    have hnorm:‖electronCoordinateExchange idx σ x‖≤R:=by simpa [mem_closedBall,dist_zero_right] using hR hmem
    exact hn (by simpa [mem_closedBall,dist_zero_right] using hnorm)
  exact hx (by simp [averagePhysicalField,he])

theorem average_physical_ae (idx:Fin (d+3)≃Fin N×Fin 3)(f:Space (d+3)→SpinSpace N s)
    (hf:ContDiff ℝ ∞s f)(hs:HasCompactSupport f):
    characterAverage (electronExchange idx) electronSign (compactSmoothL2 f ((contDiff_infty.mp hf) 0) hs)
      =ᵐ[volume] averagePhysicalField idx f:=by
  classical
  let u:=compactSmoothL2 f ((contDiff_infty.mp hf) 0) hs
  have hu:(u:Space (d+3)→SpinSpace N s)=ᵐ[volume] f:=MemLp.coeFn_toLp _
  have hσ (σ:G):(electronExchange idx σ u: L)=ᵐ[volume]
      (fun x=>electronSpinExchange σ (f (electronCoordinateExchange idx σ x))):=by
    filter_upwards [electron_exchange_ae idx σ u,(electronCoordinateExchange idx σ).measurePreserving.quasiMeasurePreserving.ae_eq_comp hu] with x h1 h2
    rw [h1]
    change u (electronCoordinateExchange idx σ x)=f (electronCoordinateExchange idx σ x) at h2
    rw [h2]
  have h (t:Finset G):((∑ σ∈t,electronSign σ • electronExchange idx σ u):L)
      =ᵐ[volume] (fun x=>∑ σ∈t,electronSign σ • electronSpinExchange σ (f (electronCoordinateExchange idx σ x))):=by
    induction t using Finset.induction_on with
    | empty => simpa using Lp.coeFn_zero (SpinSpace N s) 2 (volume:Measure (Space (d+3)))
    | insert σ t hσt ih =>
      rw [Finset.sum_insert hσt]
      filter_upwards [Lp.coeFn_add (electronSign σ • electronExchange idx σ u) (∑ τ∈t,electronSign τ • electronExchange idx τ u),
        Lp.coeFn_smul (electronSign σ) (electronExchange idx σ u),hσ σ,ih] with x h1 h2 h3 h4
      rw [h1,Pi.add_apply,h2,Pi.smul_apply,h3,h4,Finset.sum_insert hσt]
  change characterAverage (electronExchange idx) electronSign u=ᵐ[volume] _
  rw [character_average_apply]
  filter_upwards [h Finset.univ,Lp.coeFn_smul (Fintype.card G:ℂ)⁻¹ (∑ σ:G,electronSign σ • electronExchange idx σ u)] with x h1 h2
  rw [h2,Pi.smul_apply,h1]
  rfl

theorem average_physical_l2_eq (idx:Fin (d+3)≃Fin N×Fin 3)(f:Space (d+3)→SpinSpace N s)
    (hf:ContDiff ℝ ∞s f)(hs:HasCompactSupport f):
    compactSmoothL2 (averagePhysicalField idx f) ((contDiff_infty.mp (average_physical_smooth idx f hf)) 0)
      (average_physical_compact idx f hs)=
    characterAverage (electronExchange idx) electronSign (compactSmoothL2 f ((contDiff_infty.mp hf) 0) hs):=by
  apply Lp.ext
  exact (MemLp.coeFn_toLp _).trans (average_physical_ae idx f hf hs).symm

end
end ScottKinetic
#print axioms ScottKinetic.average_physical_smooth
#print axioms ScottKinetic.average_physical_compact
#print axioms ScottKinetic.average_physical_ae
#print axioms ScottKinetic.average_physical_l2_eq
