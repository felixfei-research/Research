import GarrigueSpinlessStateBridge

set_option maxHeartbeats 1200000
noncomputable section
open scoped ENNReal ContDiff
open MeasureTheory Filter Set Topology
namespace GarrigueFull
open LiebFiniteSpinSewing
variable {m d:ℕ} {K:Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (m+2)→E)
local notation "Y" => (Fin (m+1)→E)
local notation "R" => ActualDensityState m d
local notation "S" => ActualSpinlessState m d K

def actualSpinlessPhysicalDensity (v:X→K) (x:E) : ℝ :=
  ((m+2:ℕ):ℝ)*(∫ y:Y,‖v (Fin.cons x y)‖^2)

def spinlessDensityMap {Ω:Set E} (hΩ:IsOpen Ω) (p:S Ω) : R Ω :=
  actualDensityMap hΩ (spinlessToSingleton p)

theorem spinless_density_energy_correspondence {Ω:Set E} (hΩ:IsOpen Ω) (p:S Ω) :
    ∀ᵐ x ∂volume,((actualDensityRep (spinlessDensityMap hΩ p)).f x)^2=
      actualSpinlessPhysicalDensity (fun z=>p.val.1 z) x := by
  let q:=spinlessToSingleton p
  have hQ := actual_fermion_root_spec q
  have ht := actual_density_rep_spec (spinlessDensityMap hΩ p)
  have he : (actualDensityRep (spinlessDensityMap hΩ p)).f=ᵐ[volume] (actualFermionRoot q).f := by
    apply actual_root_class_value_ae
    exact ht.2.2.1
  have hRep := (actual_H1_graph_rep_spec (actualPhysicalProductDomain (m+1) Ω) q.val q.property.1).1
  have hV : (actualFermionRep q).value=ᵐ[volume] (fun z=>singletonSpinIn (m:=m) (p.val.1 z)) := by
    change (actualFermionRep q).value=ᵐ[volume] _
    rw [show (actualFermionRep q).value=(fun z=>q.val.1 z) from hRep]
    rw [show q.val=(actualGraphMap (N:=m+1) (d:=d) singletonSpinIn p.val) from spinlessToSingleton_val p]
    exact (singletonSpinIn (m:=m) (K:=K)).coeFn_compLp p.val.1
  have hD := actual_spin_density_ae_congr _ _ hV
  have hLit x : actualSpinPhysicalDensity (fun z=>singletonSpinIn (m:=m) (p.val.1 z)) x=
      actualSpinlessPhysicalDensity (fun z=>p.val.1 z) x := by
    unfold actualSpinPhysicalDensity actualSpinlessPhysicalDensity
    simp_rw [singletonSpin_in_norm]
  filter_upwards [he,hQ.2.2.2.1,hD] with x hx hq hd
  rw [hx,hq,hd,hLit]

#print axioms spinless_density_energy_correspondence
end GarrigueFull
