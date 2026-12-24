import LiebActualH1ForwardDensity

/-! Direct transport of the single E-defined physical lift to
the actual normalized H¹₀ class subspaces, not a choice of
independently converging lifts. -/
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {m d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (m+2)→E)
local notation "V" => ActualSpinFibre (m+1) s K
local notation "B" => ActualSpinString (m+1) s
local notation "S" => ActualFermionState m d s K
local notation "R" => ActualDensityState m d
local notation "D" => ActualDensityLiftInput (m:=m) (s:=s) (K:=K)
local notation "Z" => ActualH1Ambient (m+1) d V

def actualH1LiftInput {Ω : Set E} (p:S Ω) (t:R Ω) : D Ω where
  F:=actualFermionRep p
  r:=actualFermionRoot p
  t:=actualDensityRep t
  Fdom:=(actual_fermion_rep_spec p).1
  rdom:=(actual_fermion_root_spec p).1
  tdom:=(actual_density_rep_spec t).1
  rnonneg:=(actual_fermion_root_spec p).2.1
  tnonneg:=(actual_density_rep_spec t).2.1
  rmass:=(actual_fermion_root_spec p).2.2.2.2
  tmass:=(actual_density_rep_spec t).2.2.2
  density:=(actual_fermion_root_spec p).2.2.2.1
  exchange:=(actual_fermion_rep_spec p).2.2.2

theorem actual_H1_lift_input_strong {Ω : Set E} {p:S Ω} {t:R Ω}
    {P:ℕ→S Ω} {T:ℕ→R Ω} (hp:Tendsto P atTop (𝓝 p)) (ht:Tendsto T atTop (𝓝 t)) :
    ActualDensityLiftStrong (fun n=>actualH1LiftInput (P n) (T n)) (actualH1LiftInput p t) := by
  obtain ⟨hF,hFj⟩:=actual_fermion_rep_strong hp
  obtain ⟨hR,hRj⟩:=actual_fermion_root_strong hp
  obtain ⟨hT,hTj⟩:=actual_density_rep_strong ht
  exact ⟨hF,hFj,hR,hRj,hT,hTj⟩

theorem actual_H1_lift_graph_exists {Ω : Set E} (hΩ:IsOpen Ω) (p:S Ω) (t:R Ω) (u:K) (hu:‖u‖=1) :
    ∃ A : ActualPhysicalConfigApprox (m+1) d V,
      A.value=actualCanonicalLiftWave hΩ (actualH1LiftInput p t) u ∧
      A.jet=actualCanonicalLiftJet hΩ (actualH1LiftInput p t) u hu ∧
      ActualConfigDirichletSupported (actualPhysicalProductDomain (m+1) Ω) A :=
  (actual_Dirichlet_graph_smooth_equiv _ (actual_physical_product_domain_open Ω hΩ) _ _).mpr
      (actual_lift_wave_valid hΩ (actualH1LiftInput p t) u hu).1

def actualH1LiftGraph {Ω : Set E} (hΩ:IsOpen Ω) (p:S Ω) (t:R Ω) (u:K) (hu:‖u‖=1) :=
  Classical.choose (actual_H1_lift_graph_exists hΩ p t u hu)

theorem actual_H1_lift_graph_spec {Ω : Set E} (hΩ:IsOpen Ω) (p:S Ω) (t:R Ω) (u:K) (hu:‖u‖=1) :
    (actualH1LiftGraph hΩ p t u hu).value=actualCanonicalLiftWave hΩ (actualH1LiftInput p t) u ∧
    (actualH1LiftGraph hΩ p t u hu).jet=actualCanonicalLiftJet hΩ (actualH1LiftInput p t) u hu ∧
    ActualConfigDirichletSupported (actualPhysicalProductDomain (m+1) Ω) (actualH1LiftGraph hΩ p t u hu) :=
  Classical.choose_spec (actual_H1_lift_graph_exists hΩ p t u hu)

theorem actual_H1_fermion_graph_to_class {Ω : Set E} (hΩ:IsOpen Ω)
    (A : ActualPhysicalConfigApprox (m+1) d V)
    (hA : ActualConfigDirichletSupported (actualPhysicalProductDomain (m+1) Ω) A)
    (hm : (∫ x,‖A.value x‖^2)=1)
    (hs : ∀ σ : Equiv.Perm (Fin (m+2)),∀ᵐ x ∂volume,∀ b:B,
      A.value (actualPhysicalPermute σ x) (fun j=>b (σ j))=actualRealPermutationSign σ • A.value x b) :
    A.ambient∈actualH1ZeroSet (actualPhysicalProductDomain (m+1) Ω) ∧
    (∫ x,‖A.ambient.1 x‖^2)=1 ∧
    ∀ σ : Equiv.Perm (Fin (m+2)),∀ᵐ x ∂volume,∀ b:B,
      A.ambient.1 (actualPhysicalPermute σ x) (fun j=>b (σ j))=actualRealPermutationSign σ • A.ambient.1 x b := by
  have hV := (actual_H1_ambient_class_ae A A.ambient rfl).1
  refine ⟨actual_supported_graph_ambient_in_H1_zero _ (actual_physical_product_domain_open Ω hΩ) A hA,?_,?_⟩
  · calc
      _ = ∫ x,‖A.value x‖^2 := integral_congr_ae (hV.mono fun x hx=>by rw [←hx])
      _ = 1 := hm
  · intro σ
    have hp := (actual_physical_permute_measure (d:=d) σ).quasiMeasurePreserving.ae hV
    filter_upwards [hV,hp,hs σ] with x hx hxp hLaw
    intro b
    rw [←hxp,←hx]
    exact hLaw b

def actualFermionLift {Ω : Set E} (hΩ:IsOpen Ω) (u:K) (hu:‖u‖=1) (p:S Ω) (t:R Ω) : S Ω := by
  let A:=actualH1LiftGraph hΩ p t u hu
  have hA:=actual_H1_lift_graph_spec hΩ p t u hu
  have h:=actual_lift_wave_valid hΩ (actualH1LiftInput p t) u hu
  refine ⟨A.ambient,actual_H1_fermion_graph_to_class hΩ A hA.2.2 ?_ ?_⟩
  · rw [show A.value=actualCanonicalLiftWave hΩ (actualH1LiftInput p t) u from hA.1]
    exact h.2.2.1
  · rw [show A.value=actualCanonicalLiftWave hΩ (actualH1LiftInput p t) u from hA.1]
    exact h.2.2.2

theorem actual_fermion_lift_continuous {Ω : Set E} (hΩ:IsOpen Ω) (u:K) (hu:‖u‖=1) :
    Continuous (fun q:S Ω×R Ω=>actualFermionLift hΩ u hu q.1 q.2) := by
  rw [continuous_iff_seqContinuous]
  intro Q q h
  have hP: Tendsto (fun n=>(Q n).1) atTop (𝓝 q.1) := (continuous_fst.tendsto q).comp h
  have hT: Tendsto (fun n=>(Q n).2) atTop (𝓝 q.2) := (continuous_snd.tendsto q).comp h
  have hS:=actual_H1_lift_input_strong hP hT
  have hStrong:=actual_canonical_lift_full_sequential_strong hΩ _ _ hS u hu
  apply tendsto_subtype_rng.mpr
  change Tendsto (fun n=>(actualH1LiftGraph hΩ (Q n).1 (Q n).2 u hu).ambient) atTop
    (𝓝 (actualH1LiftGraph hΩ q.1 q.2 u hu).ambient)
  apply (actual_H1_ambient_strong_iff _ _).mpr
  simpa only [(actual_H1_lift_graph_spec _ _ _ _ _).1,(actual_H1_lift_graph_spec _ _ _ _ _).2.1] using hStrong

#print axioms actual_H1_lift_input_strong
#print axioms actual_H1_lift_graph_exists
#print axioms actual_H1_lift_graph_spec
#print axioms actual_H1_fermion_graph_to_class
#print axioms actual_fermion_lift_continuous
end LiebFiniteSpinSewing
