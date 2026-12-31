import GarrigueSpinlessDensityBridge

set_option maxHeartbeats 800000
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

theorem original_strong_spinless_lifting {Ω:Set E} (hΩ:IsOpen Ω) (u:K) (hu:‖u‖=1)
    (p:S Ω) (r:ℕ→R Ω) (hr:Tendsto (fun n=>(r n).val) atTop (𝓝 (spinlessDensityMap hΩ p).val)) :
    ∃ P:ℕ→S Ω, (∀ n,spinlessDensityMap hΩ (P n)=r n) ∧
      Tendsto (fun n=>(P n).val) atTop (𝓝 p.val) := by
  let q : T Ω := spinlessToSingleton p
  let Q : ℕ→T Ω := fun n=>actualFermionLift hΩ u hu q (r n)
  have hr' : Tendsto r atTop (𝓝 (actualDensityMap hΩ q)) :=
    tendsto_subtype_rng.mpr hr
  have hQ : Tendsto Q atTop (𝓝 q) := by
    have hpair : Tendsto (fun n=>(q,r n)) atTop (𝓝 (q,actualDensityMap hΩ q)) :=
      tendsto_const_nhds.prodMk_nhds hr'
    have hC : Continuous (fun t:T Ω×R Ω=>actualFermionLift hΩ u hu t.1 t.2) :=
      actual_fermion_lift_continuous (m:=m) (s:=0) (d:=d) (K:=K) hΩ u hu
    have hc := (hC.tendsto (q,actualDensityMap hΩ q)).comp hpair
    have hd := actual_density_lift_diagonal (m:=m) (d:=d) (s:=0) (K:=K) hΩ u hu q
    change Tendsto Q atTop (𝓝 (actualFermionLift hΩ u hu q (actualDensityMap hΩ q))) at hc
    rw [hd] at hc
    exact hc
  refine ⟨fun n=>singletonToSpinless (Q n),?_,?_⟩
  · intro n
    unfold spinlessDensityMap
    rw [singletonToSpinless_left_inv]
    exact actual_density_lift_right_inverse hΩ u hu q (r n)
  · have hs := singletonToSpinless_strong Q (tendsto_subtype_rng.mp hQ)
    rwa [show singletonToSpinless q=p from spinlessToSingleton_left_inv p] at hs

theorem original_spinless_density_surjective {Ω:Set E} (hΩ:IsOpen Ω) (hne:Ω.Nonempty)
    (u:K) (hu:‖u‖=1) : Function.Surjective (spinlessDensityMap (m:=m) (K:=K) hΩ) := by
  intro r
  obtain ⟨q,hq⟩ := actual_H1_fermion_density_surjective (m:=m) (s:=0) hΩ hne u hu r
  refine ⟨singletonToSpinless q,?_⟩
  unfold spinlessDensityMap
  rwa [singletonToSpinless_left_inv]

#print axioms original_strong_spinless_lifting
#print axioms original_spinless_density_surjective
end GarrigueFull
