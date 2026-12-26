import LiebActualComplexManuscriptTheorem
import LiebActualComplexSobolevGraph
import LiebActualH1PureFillerProperties
import LiebActualLemma4ClassExports

/-! Literal published physical density for the recovered manuscript.
The finite spin norm is the `PiLp 2` norm, and the zero-extended
configuration graph yields the actual integral over the physical
domain. The equalities below identify the class map itself, not
just an auxiliary choice of representatives. -/

set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing

variable {m d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (m+2)→E)
local notation "Y" => (Fin (m+1)→E)
local notation "V" => ActualSpinFibre (m+1) s K
local notation "Ferm" => ActualFermionState m d s K
local notation "Bos" => ActualBosonState m d s K
local notation "R" => ActualDensityState m d

theorem recovered_spin_density_restrict_tail {Ω : Set E} (v:X→V)
    (hExt : ∀ᵐ x ∂volume,x∉actualPhysicalProductDomain (m+1) Ω→v x=0) :
    ∀ᵐ x ∂volume,actualSpinPhysicalDensity v x=
      ((m+2:ℕ):ℝ)*(∫ y in actualPhysicalProductDomain m Ω,‖v (Fin.cons x y)‖^2) := by
  let e := actualPhysicalConsSplit (m+1) d
  have hp := actual_physical_cons_split_measure (m+1) d
  have hPairs : ∀ᵐ p ∂(volume : Measure E).prod (volume : Measure Y),
      p.2∉actualPhysicalProductDomain m Ω → v (Fin.cons p.1 p.2)=0 := by
    filter_upwards [hp.quasiMeasurePreserving.ae hExt] with p h
    rcases p with ⟨x,y⟩
    intro hy
    have hFull : Fin.cons x y∉actualPhysicalProductDomain (m+1) Ω := by
      intro hAll
      apply hy
      intro i hi
      exact hAll i.succ (Set.mem_univ _)
    change e (x,y)∉actualPhysicalProductDomain (m+1) Ω→v (e (x,y))=0 at h
    rw [show e (x,y)=Fin.cons x y from actual_physical_cons_split_apply x y] at h
    exact h hFull
  filter_upwards [Measure.ae_ae_of_ae_prod hPairs] with x hx
  have hZero : ∀ᵐ y : Y ∂volume,y∉actualPhysicalProductDomain m Ω→‖v (Fin.cons x y)‖^2=0 := by
    filter_upwards [hx] with y hy
    intro hy'
    rw [hy hy',norm_zero,zero_pow (by decide : (2:ℕ)≠0)]
  rw [actualSpinPhysicalDensity,setIntegral_eq_integral_of_ae_compl_eq_zero hZero]

theorem recovered_fermion_density_map_literal {Ω:Set E} (hΩ:IsOpen Ω) (p:Ferm Ω) :
    ∀ᵐ x ∂volume,(actualDensityMap hΩ p).1.1 ((actualSingletonParticleEquiv d).symm x)=
      Real.sqrt (((m+2:ℕ):ℝ)*(∫ y in actualPhysicalProductDomain m Ω,‖p.1.1 (Fin.cons x y)‖^2)) := by
  let A:=actualFermionRoot p
  let e:=actualSingletonParticleEquiv d
  have hA : A.singletonConfig.ambient=(actualDensityMap hΩ p).1 := rfl
  have h := (actual_H1_ambient_class_ae A.singletonConfig (actualDensityMap hΩ p).1 hA).1
  have hR := ((actual_singleton_particle_measure (d:=d)).symm e).quasiMeasurePreserving.ae h
  have hF := actual_H1_graph_value_exterior_zero _ (actualFermionRep p) (actual_fermion_rep_spec p).1
  have hRep : (actualFermionRep p).value=(fun x=>p.1.1 x) :=
    (actual_H1_graph_rep_spec _ p.1 p.2.1).1
  rw [hRep] at hF
  have hRoot := (actual_fermion_root_spec p).2.2.1
  rw [hRep] at hRoot
  filter_upwards [hR,hRoot,recovered_spin_density_restrict_tail (fun x=>p.1.1 x) hF] with x h1 h2 h3
  change A.f (e (e.symm x))=(actualDensityMap hΩ p).1.1 (e.symm x) at h1
  rw [MeasurableEquiv.apply_symm_apply] at h1
  rw [←h1]
  change A.f x=_
  rw [h2,actualSpinDensityRootValue,h3]

theorem recovered_boson_density_map_literal {Ω:Set E} (hΩ:IsOpen Ω) (p:Bos Ω) :
    ∀ᵐ x ∂volume,(actualBosonicDensityMap hΩ p).1.1 ((actualSingletonParticleEquiv d).symm x)=
      Real.sqrt (((m+2:ℕ):ℝ)*(∫ y in actualPhysicalProductDomain m Ω,‖p.1.1 (Fin.cons x y)‖^2)) := by
  let A:=actualBosonRoot p
  let e:=actualSingletonParticleEquiv d
  have hA : A.singletonConfig.ambient=(actualBosonicDensityMap hΩ p).1 := rfl
  have h := (actual_H1_ambient_class_ae A.singletonConfig (actualBosonicDensityMap hΩ p).1 hA).1
  have hR := ((actual_singleton_particle_measure (d:=d)).symm e).quasiMeasurePreserving.ae h
  have hF := actual_H1_graph_value_exterior_zero _ (actualBosonRep p) (actual_boson_rep_spec p).1
  have hRep : (actualBosonRep p).value=(fun x=>p.1.1 x) :=
    (actual_H1_graph_rep_spec _ p.1 p.2.1).1
  rw [hRep] at hF
  have hRoot := (actual_boson_root_spec p).2.2.1
  rw [hRep] at hRoot
  filter_upwards [hR,hRoot,recovered_spin_density_restrict_tail (fun x=>p.1.1 x) hF] with x h1 h2 h3
  change A.f (e (e.symm x))=(actualBosonicDensityMap hΩ p).1.1 (e.symm x) at h1
  rw [MeasurableEquiv.apply_symm_apply] at h1
  rw [←h1]
  change A.f x=_
  rw [h2,actualSpinDensityRootValue,h3]

#print axioms recovered_spin_density_restrict_tail
#print axioms recovered_fermion_density_map_literal
#print axioms recovered_boson_density_map_literal

end LiebFiniteSpinSewing
