import LiebActualH1BosonLiftState

/-! The literal class-level density map and the class-level
canonical lift satisfy both identities of the bosonic theorem. -/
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
local notation "S" => ActualBosonState m d s K
local notation "R" => ActualDensityState m d

theorem actual_bosonic_density_lift_right_inverse {Ω : Set E} (hΩ:IsOpen Ω) (u:K) (hu:‖u‖=1) (p:S Ω) (t:R Ω) :
    actualBosonicDensityMap hΩ (actualBosonLift hΩ u hu p t)=t := by
  let A:=actualH1BosonLiftGraph hΩ p t u hu
  let q:=actualBosonLift hΩ u hu p t
  have hA:=actual_H1_boson_lift_graph_spec hΩ p t u hu
  have hq:=actual_boson_rep_spec q
  have hclass : (actualBosonRep q).ambient=A.ambient := hq.2.1
  have hv: (actualBosonRep q).value=ᵐ[volume] A.value :=
    ((actual_H1_ambient_class_ae _ _ hclass).1).trans ((actual_H1_ambient_class_ae A A.ambient rfl).1.symm)
  have hDen:=actual_spin_density_ae_congr _ _ hv
  have hT: ∀ᵐ x ∂volume,actualSpinPhysicalDensity A.value x=((actualDensityRep t).f x)^2 := by
    rw [show A.value=actualBosonicLiftWave hΩ (actualH1BosonLiftInput p t) u from hA.1]
    exact (actual_bosonic_lift_wave_valid hΩ (actualH1BosonLiftInput p t) u hu).2.1
  have hr:=actual_boson_root_spec q
  have ht:=actual_density_rep_spec t
  have hEq:(actualBosonRoot q).f=ᵐ[volume] (actualDensityRep t).f := by
    filter_upwards [hr.2.2.2.1,hDen,hT] with x h1 h2 h3
    have hsq : ((actualBosonRoot q).f x)^2=((actualDensityRep t).f x)^2 := h1.trans (h2.trans h3)
    nlinarith only [hsq,sq_nonneg ((actualBosonRoot q).f x-(actualDensityRep t).f x),
      hr.2.1 x,ht.2.1 x]
  apply Subtype.ext
  change (actualBosonRoot q).singletonConfig.ambient=t.1
  exact (actual_root_class_eq_of_value _ _ hEq).trans ht.2.2.1

theorem actual_bosonic_density_lift_diagonal {Ω : Set E} (hΩ:IsOpen Ω) (u:K) (hu:‖u‖=1) (p:S Ω) :
    actualBosonLift hΩ u hu p (actualBosonicDensityMap hΩ p)=p := by
  let t:=actualBosonicDensityMap hΩ p
  let q:=actualH1BosonLiftInput p t
  let A:=actualH1BosonLiftGraph hΩ p t u hu
  have he: q.r.f=ᵐ[volume] q.t.f := by
    apply actual_root_class_value_ae
    exact (actual_density_rep_spec t).2.2.1.symm
  have hA:=actual_H1_boson_lift_graph_spec hΩ p t u hu
  have hV : A.value=(actualBosonRep p).value := hA.1.trans (actual_bosonic_lift_wave_diagonal hΩ q u he)
  have hJ i : A.jet i=ᵐ[volume] (actualBosonRep p).jet i := by
    apply actual_config_graph_value_determines_jet
    exact Eventually.of_forall fun x=>congrFun hV x
  apply Subtype.ext
  change A.ambient=p.1
  exact (actual_H1_ambient_eq_of_classes A (actualBosonRep p)
    (Eventually.of_forall fun x=>congrFun hV x) hJ).trans (actual_boson_rep_spec p).2.1

#print axioms actual_bosonic_density_lift_right_inverse
#print axioms actual_bosonic_density_lift_diagonal
end LiebFiniteSpinSewing
