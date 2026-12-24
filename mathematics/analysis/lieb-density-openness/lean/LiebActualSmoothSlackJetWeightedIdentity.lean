import LiebActualSmoothSlackWeightedRemoval

/-! Actual regularized all-slot product jet equals the density-weighted
candidate jet a.e. even at density nodes. The zeroth component agrees
pointwise. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "J" => Fin (N+1)
local notation "I" => (J×Fin (d+1))
local notation "V" => ActualSpinFibre N s K

theorem actual_smooth_slack_product_jet_weighted_ae
    (F : ActualPhysicalConfigApprox N d V) (r t : ActualPhysicalRootApprox d)
    (hR : ∀ᵐ x ∂volume,(r.f x)^2=actualSpinPhysicalDensity F.value x)
    (hSym : ∀ σ : Equiv.Perm J,∀ᵐ x ∂volume,‖F.value (actualPhysicalPermute σ x)‖=‖F.value x‖)
    (δ ε κ : ℝ) (α:J→Fin 2) (i:I) :
    (actualSmoothSlackProductJet δ ε κ r t α Finset.univ F i)=ᵐ[volume]
      actualPhysicalWeightedProductJet r.f (fun j=>actualSmoothSlackValue δ ε κ r t (α j))
        (fun i=>actualSmoothWeightedJet δ ε κ r t (α i.1) i.2) F i := by
  filter_upwards [actual_density_slot_node_locality r.f F r.fMeasure hR hSym i.1 i] with x hx
  unfold actualSmoothSlackProductJet actualPhysicalWeightedProductJet actualSmoothSlackProduct
  simp only [Finset.mem_univ,if_true]
  congr 1
  unfold actualDensityWeightedSlot actualSmoothWeightedJet
  by_cases hz : r.f (x i.1)=0
  · simp [hx hz,hz]
  · rw [mul_comm (r.f (x i.1)),mul_div_cancel_right₀ _ hz]
#print axioms actual_smooth_slack_product_jet_weighted_ae
end LiebFiniteSpinSewing
