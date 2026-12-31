import GarriguePhysicalCountableBasis
import GarriguePureStateDensity
set_option maxHeartbeats 1200000
noncomputable section
open scoped ENNReal
open MeasureTheory Set
namespace GarrigueFull
open LiebFiniteSpinSewing FermionicCompactness
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {κ:Type*}
theorem basis_nonempty_of_nonzero (b:HilbertBasis κ ℂ H) (x:H) (hx:x≠0) : Nonempty κ := by
  by_contra h
  haveI : IsEmpty κ:=not_nonempty_iff.mp h
  have he:b.repr x=0:=by
    apply lp.ext
    funext i
    exact isEmptyElim i
  apply hx
  exact b.repr.injective (he.trans (map_zero b.repr).symm)

variable {m d:ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "L" => Lp ℂ 2 (volume:Measure (PhysicalConfig d (m+1)))
theorem original_mixed_basis_exists {Ω:Set E} (hΩ:IsOpen Ω) (hne:Ω.Nonempty)
    (r:ActualDensityState m d Ω) :
    ∃ s:Set L,∃ b:HilbertBasis s ℂ L,Countable s ∧ Nonempty s := by
  obtain ⟨s,b,hs⟩:=physical_euclidean_L2_countableBasis (m+1) d
  obtain ⟨u,hu⟩:=original_spinless_density_surjective hΩ hne (1:ℂ) (by simp) r
  let p:=pureGraphOfState u
  let x:=euclideanFermionValueCLM (N:=m+1) (d:=d) (actualPhysicalProductDomain (m+1) Ω) p
  have hx:‖x‖^2=1:=pureGraphOfState_mass u
  have hn:x≠0:=by intro h; rw [h,norm_zero] at hx; norm_num at hx
  exact ⟨s,b,hs,basis_nonempty_of_nonzero b x hn⟩

#print axioms basis_nonempty_of_nonzero
#print axioms original_mixed_basis_exists
end GarrigueFull
