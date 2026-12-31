import GarrigueOneParticleSearch
import GarriguePurifiedDensityChart
import GarriguePurifiedMass
set_option maxHeartbeats 1800000
noncomputable section
open scoped ENNReal Topology
open MeasureTheory Filter Set
namespace GarrigueFull
open LiebFiniteSpinSewing FermionicCompactness
variable {d:ℕ} {κ:Type*} [Countable κ] [DecidableEq κ]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin 1→E)
local notation "P" => PhysicalPoint d
local notation "R" => ActualNonnegativeH1Root d
local notation "V" => (complexFermionGraph (N:=0) (d:=d))

def singletonRootEuclidean {Ω:Set E} (r:R Ω) (x:P) : ℝ :=
  r.val.1 ((actualSingletonParticleEquiv d).symm ((actualCartesianEuclidean d).symm x))

theorem singleton_chart_tail (x:E) (y:Fin 0→E) :
    Fin.cons x y=(actualSingletonParticleEquiv d).symm x := by
  funext i
  have h:i=0:=by omega
  subst i
  rw [actual_singleton_particle_symm_apply,Fin.cons_zero]

theorem volume_empty_tail_univ : (volume:Measure (Fin 0→E)) Set.univ=1 := by
  have h:(Set.univ:Set (Fin 0→E))=Set.pi Set.univ (fun _=>Set.univ):=by simp
  rw [h,volume_pi_pi]
  simp

theorem oneParticleColumn_density_chart {Ω:Set E} (p:lp (fun _:κ=>V (actualPhysicalProductDomain 0 Ω)) 2) :
    physicalColumnDensity (N:=0) (d:=d) p=ᵐ[volume]
      (fun x:P=>‖(purifiedGraph (N:=0) (d:=d) p).1 ((actualSingletonParticleEquiv d).symm ((actualCartesianEuclidean d).symm x))‖^2) := by
  refine (physicalColumnDensity_cartesian (N:=0) (d:=d) p).trans (Eventually.of_forall fun x=>?_ )
  simp_rw [singleton_chart_tail]
  simp only [Nat.zero_add,Nat.cast_one,one_mul,integral_const,smul_eq_mul,Measure.real,volume_empty_tail_univ,ENNReal.toReal_one]

theorem oneParticleColumn_density_equiv {Ω:Set E} (r:R Ω) (p:lp (fun _:κ=>V (actualPhysicalProductDomain 0 Ω)) 2) :
    (physicalColumnDensity (N:=0) (d:=d) p=ᵐ[volume] fun x:P=>singletonRootEuclidean r x^2) ↔
      (∀ᵐ x:X ∂volume,r.val.1 x=‖(purifiedGraph (N:=0) (d:=d) p).1 x‖) := by
  let e:=actualSingletonParticleEquiv d
  let hE:=actual_singleton_particle_measure (d:=d)
  let hC:MeasurePreserving (actualCartesianEuclidean d).symm volume volume :=
    EuclideanSpace.volume_preserving_measurableEquiv (Fin (d+1))
  let hS:MeasurePreserving (e.symm ∘ (actualCartesianEuclidean d).symm) volume volume:=(hE.symm e).comp hC
  let hT:MeasurePreserving ((actualCartesianEuclidean d) ∘ e) volume volume:=hC.symm (actualCartesianEuclidean d).toHomeomorph.toMeasurableEquiv |>.comp hE
  constructor
  · intro h
    have he:∀ᵐ x:P ∂volume, ‖(purifiedGraph (N:=0) (d:=d) p).1 (e.symm ((actualCartesianEuclidean d).symm x))‖^2=singletonRootEuclidean r x^2 :=
      (oneParticleColumn_density_chart p).symm.trans h
    have ht:=hT.quasiMeasurePreserving.ae he
    filter_upwards [ht,r.property.2] with x hx hNN
    change ‖(purifiedGraph (N:=0) (d:=d) p).1 (e.symm ((actualCartesianEuclidean d).symm ((actualCartesianEuclidean d) (e x))))‖^2=
      (r.val.1 (e.symm ((actualCartesianEuclidean d).symm ((actualCartesianEuclidean d) (e x)))))^2 at hx
    simp only [ContinuousLinearEquiv.symm_apply_apply,MeasurableEquiv.symm_apply_apply] at hx
    exact le_antisymm (le_of_sq_le_sq hx.ge (norm_nonneg _)) (le_of_sq_le_sq hx.le hNN)
  · intro h
    refine (oneParticleColumn_density_chart p).trans ?_
    filter_upwards [hS.quasiMeasurePreserving.ae h] with x hx
    change _=r.val.1 (e.symm ((actualCartesianEuclidean d).symm x))^2
    exact (congrArg (fun t:ℝ=>t^2) hx).symm

#print axioms oneParticleColumn_density_chart
#print axioms oneParticleColumn_density_equiv
end GarrigueFull
