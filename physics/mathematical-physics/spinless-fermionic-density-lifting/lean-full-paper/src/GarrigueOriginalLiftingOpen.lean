import GarrigueOriginalStrongLifting

noncomputable section
open scoped ENNReal ContDiff
open MeasureTheory Filter Set Topology
namespace GarrigueFull
open LiebFiniteSpinSewing
variable {m d:ℕ} {K:Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
local instance : InnerProductSpace ℝ K := InnerProductSpace.rclikeToReal ℂ K
local notation "E" => (Fin (d+1)→ℝ)
local notation "R" => ActualDensityState m d
local notation "S" => ActualSpinlessState m d K
local notation "T" => ActualFermionState m d 0 K

instance {Ω:Set E} : FirstCountableTopology (S Ω) :=
  inferInstanceAs (FirstCountableTopology {z : ActualH1Ambient (m+1) d K // _})

theorem spinlessToSingleton_continuous {Ω:Set E} :
    Continuous (spinlessToSingleton (m:=m) (d:=d) (K:=K) (Ω:=Ω)) := by
  rw [continuous_iff_seqContinuous]
  intro f p hp
  apply tendsto_subtype_rng.mpr
  exact spinlessToSingleton_strong f (tendsto_subtype_rng.mp hp)

theorem singletonToSpinless_continuous {Ω:Set E} :
    Continuous (singletonToSpinless (m:=m) (d:=d) (K:=K) (Ω:=Ω)) := by
  rw [continuous_iff_seqContinuous]
  intro f p hp
  apply tendsto_subtype_rng.mpr
  exact singletonToSpinless_strong f (tendsto_subtype_rng.mp hp)

theorem original_spinless_density_open {Ω:Set E} (hΩ:IsOpen Ω) (u:K) (hu:‖u‖=1) :
    IsOpenMap (spinlessDensityMap (m:=m) (K:=K) hΩ) := by
  have hO := (actual_H1_fermionic_density_lifting_theorem (m:=m) (d:=d) (s:=0) hΩ u hu).2
  obtain ⟨L,hL,hR,hD,hO⟩ := hO
  have hB : IsOpenMap (spinlessToSingleton (m:=m) (d:=d) (K:=K) (Ω:=Ω)) := by
    intro U hU
    have hE : spinlessToSingleton '' U=singletonToSpinless ⁻¹' U := by
      ext q
      constructor
      · rintro ⟨p,hp,rfl⟩
        simpa only [mem_preimage,spinlessToSingleton_left_inv] using hp
      · intro hq
        exact ⟨singletonToSpinless q,hq,singletonToSpinless_left_inv q⟩
    rw [hE]
    exact hU.preimage singletonToSpinless_continuous
  exact hO.comp hB

theorem original_garrigue_strong_lift_and_open [Nontrivial K] {Ω:Set E} (hΩ:IsOpen Ω) (hne:Ω.Nonempty) :
    (∀ p:S Ω,∀ r:ℕ→R Ω,
      Tendsto (fun n=>(r n).val) atTop (𝓝 (spinlessDensityMap hΩ p).val) →
      ∃ P:ℕ→S Ω, (∀ n,spinlessDensityMap hΩ (P n)=r n) ∧
        Tendsto (fun n=>(P n).val) atTop (𝓝 p.val)) ∧
      Function.Surjective (spinlessDensityMap (m:=m) (K:=K) hΩ) ∧
      IsOpenMap (spinlessDensityMap (m:=m) (K:=K) hΩ) := by
  obtain ⟨u,hu⟩ := exists_norm_eq K (by norm_num:0≤(1:ℝ))
  exact ⟨fun p r hr=>original_strong_spinless_lifting hΩ u hu p r hr,
    original_spinless_density_surjective hΩ hne u hu,original_spinless_density_open hΩ u hu⟩

#print axioms spinlessToSingleton_continuous
#print axioms singletonToSpinless_continuous
#print axioms original_spinless_density_open
#print axioms original_garrigue_strong_lift_and_open
end GarrigueFull
