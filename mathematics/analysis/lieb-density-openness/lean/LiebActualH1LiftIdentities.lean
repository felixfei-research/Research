import LiebActualH1LiftState

/-! The literal class-level density map and the class-level
canonical lift satisfy both identities of the fermionic theorem. -/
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
local notation "S" => ActualFermionState m d s K
local notation "R" => ActualDensityState m d

theorem actual_spin_density_ae_congr (v w:X→V) (h:v=ᵐ[volume] w) :
    actualSpinPhysicalDensity v=ᵐ[volume] actualSpinPhysicalDensity w := by
  let e:=actualPhysicalConsSplit (m+1) d
  have hp:=actual_physical_cons_split_measure (m+1) d
  have h' := hp.quasiMeasurePreserving.ae h
  have h'' : ∀ᵐ p ∂(volume : Measure E).prod (volume : Measure Y),
      v (Fin.cons p.1 p.2)=w (Fin.cons p.1 p.2) := by
    filter_upwards [h'] with p hq
    rcases p with ⟨x,y⟩
    change v (e (x,y))=w (e (x,y)) at hq
    rwa [actual_physical_cons_split_apply] at hq
  filter_upwards [Measure.ae_ae_of_ae_prod h''] with x hx
  unfold actualSpinPhysicalDensity
  congr 1
  apply integral_congr_ae
  filter_upwards [hx] with y hy
  rw [hy]

theorem actual_root_class_value_ae (A B:ActualPhysicalRootApprox d)
    (h:A.singletonConfig.ambient=B.singletonConfig.ambient) : A.f=ᵐ[volume] B.f := by
  have hA := (actual_H1_ambient_class_ae A.singletonConfig B.singletonConfig.ambient h).1
  have hB := (actual_H1_ambient_class_ae B.singletonConfig B.singletonConfig.ambient rfl).1
  have hEq := hA.trans hB.symm
  let e:=actualSingletonParticleEquiv d
  have hp:=actual_singleton_particle_measure (d:=d)
  have hh:=(hp.symm e).quasiMeasurePreserving.ae hEq
  filter_upwards [hh] with x hx
  change A.f (e (e.symm x))=B.f (e (e.symm x)) at hx
  simpa only [MeasurableEquiv.apply_symm_apply] using hx

theorem actual_root_class_eq_of_value (A B:ActualPhysicalRootApprox d) (h:A.f=ᵐ[volume] B.f) :
    A.singletonConfig.ambient=B.singletonConfig.ambient := by
  apply actual_H1_ambient_eq_of_classes
  · exact (actual_singleton_particle_measure (d:=d)).quasiMeasurePreserving.ae h
  · intro i
    have hj:=actual_root_equality_jet_locality A B i.2
    have he : A.df i.2=ᵐ[volume] B.df i.2 := by
      filter_upwards [h,hj] with x hx hy
      exact hy hx
    exact (actual_singleton_particle_measure (d:=d)).quasiMeasurePreserving.ae he

theorem actual_density_lift_right_inverse {Ω : Set E} (hΩ:IsOpen Ω) (u:K) (hu:‖u‖=1) (p:S Ω) (t:R Ω) :
    actualDensityMap hΩ (actualFermionLift hΩ u hu p t)=t := by
  let A:=actualH1LiftGraph hΩ p t u hu
  let q:=actualFermionLift hΩ u hu p t
  have hA:=actual_H1_lift_graph_spec hΩ p t u hu
  have hq:=actual_fermion_rep_spec q
  have hclass : (actualFermionRep q).ambient=A.ambient := hq.2.1
  have hv: (actualFermionRep q).value=ᵐ[volume] A.value :=
    ((actual_H1_ambient_class_ae _ _ hclass).1).trans ((actual_H1_ambient_class_ae A A.ambient rfl).1.symm)
  have hDen:=actual_spin_density_ae_congr _ _ hv
  have hT: ∀ᵐ x ∂volume,actualSpinPhysicalDensity A.value x=((actualDensityRep t).f x)^2 := by
    rw [show A.value=actualCanonicalLiftWave hΩ (actualH1LiftInput p t) u from hA.1]
    exact (actual_lift_wave_valid hΩ (actualH1LiftInput p t) u hu).2.1
  have hr:=actual_fermion_root_spec q
  have ht:=actual_density_rep_spec t
  have hEq:(actualFermionRoot q).f=ᵐ[volume] (actualDensityRep t).f := by
    filter_upwards [hr.2.2.2.1,hDen,hT] with x h1 h2 h3
    have hsq : ((actualFermionRoot q).f x)^2=((actualDensityRep t).f x)^2 := h1.trans (h2.trans h3)
    nlinarith only [hsq,sq_nonneg ((actualFermionRoot q).f x-(actualDensityRep t).f x),
      hr.2.1 x,ht.2.1 x]
  apply Subtype.ext
  change (actualFermionRoot q).singletonConfig.ambient=t.1
  exact (actual_root_class_eq_of_value _ _ hEq).trans ht.2.2.1

theorem actual_density_lift_diagonal {Ω : Set E} (hΩ:IsOpen Ω) (u:K) (hu:‖u‖=1) (p:S Ω) :
    actualFermionLift hΩ u hu p (actualDensityMap hΩ p)=p := by
  let t:=actualDensityMap hΩ p
  let q:=actualH1LiftInput p t
  let A:=actualH1LiftGraph hΩ p t u hu
  have he: q.r.f=ᵐ[volume] q.t.f := by
    apply actual_root_class_value_ae
    exact (actual_density_rep_spec t).2.2.1.symm
  have hA:=actual_H1_lift_graph_spec hΩ p t u hu
  have hV : A.value=(actualFermionRep p).value := hA.1.trans (actual_lift_wave_diagonal hΩ q u he)
  have hJ i : A.jet i=ᵐ[volume] (actualFermionRep p).jet i := by
    apply actual_config_graph_value_determines_jet
    exact Eventually.of_forall fun x=>congrFun hV x
  apply Subtype.ext
  change A.ambient=p.1
  exact (actual_H1_ambient_eq_of_classes A (actualFermionRep p)
    (Eventually.of_forall fun x=>congrFun hV x) hJ).trans (actual_fermion_rep_spec p).2.1

#print axioms actual_spin_density_ae_congr
#print axioms actual_root_class_value_ae
#print axioms actual_root_class_eq_of_value
#print axioms actual_density_lift_right_inverse
#print axioms actual_density_lift_diagonal
end LiebFiniteSpinSewing
