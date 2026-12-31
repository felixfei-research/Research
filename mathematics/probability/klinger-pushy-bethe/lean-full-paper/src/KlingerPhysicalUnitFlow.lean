import KlingerVirtualFlowDivergence

noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal ENNReal
namespace PushyBethe
variable {b k : ℕ}

def PhysicalUnitFlow (b : ℕ) (W : Set Address) : Prop :=
  ∃ J : Address→ℝ,
    (∀ a,physicalDivergence b J a=if a=[] then 1 else 0) ∧
    (∀ a∉W,J a=0) ∧ J []=0 ∧ Summable (fun a=>(J a)^2)

theorem virtual_physical_flow_of_root (hb : 0<b) (r : LocalRoute b k) (η : Address ⊕ ℕ→Bool)
    (i : ℕ) (hi:i<VacancyMachine.initialCount b k) (q : ℝ≥0) (hq : q≤1) (hq':q<1)
    (h : 0<thinningMass (b^(k+1)) q hq (virtualRootField η i)) :
    PhysicalUnitFlow b (actualWalkable hb r.toPolicy (virtualPhysicalField hb r η)) := by
  have hbit : η (Sum.inl [i])=true := thinningPositive_survives _ q hq _ h 0
  obtain ⟨v,hv⟩:=initial_label_exists hb r η i hi hbit
  let G := actualGeometry hb r (virtualPhysicalField hb r η)
  let I := virtualEdgeCurrent hb r η i q hq
  have hdiv := virtual_flow_source hb r η v i hv q hq h
  have hS := G.actual_rooted_unit_flow I v v.vertex_nonroot
    (virtualEdgeCurrent_summable hb r η i q hq hq' h) hdiv
  exact ⟨G.rootedCurrent I v,hS⟩

theorem virtual_survival_flow_ae (hb : 2≤b) (r : LocalRoute b k)
    (p q : ℝ≥0) (hp : p≤1) (hq : q≤1) (hq0 : 0<q) (hq':q<1)
    (hs : 1<((b^(k+1):ℕ):ℝ)*(p*q:ℝ≥0)) :
    ∀ᵐ η ∂siteVacancyLaw (Address ⊕ ℕ) p hp,
      ¬(actualWalkable (by omega) r.toPolicy (virtualPhysicalField (by omega) r η)).Finite →
        PhysicalUnitFlow b (actualWalkable (by omega) r.toPolicy (virtualPhysicalField (by omega) r η)) := by
  filter_upwards [virtualRoot_thinningPositive_ae (k:=k) hb p q hp hq hq0 hs] with η hη hinf
  obtain ⟨i,hi,hsurv⟩ := virtual_survives_if_infinite (by omega : 0<b) r η hinf
  exact virtual_physical_flow_of_root (by omega) r η i hi q hq hq' (hη i hsurv)

theorem exists_thinning_parameter {D : ℕ} (p : ℝ≥0) (hp : p≤1) (h : 1<(D:ℝ)*p) :
    ∃ q : ℝ≥0,0<q ∧ q<1 ∧ 1<(D:ℝ)*(p*q:ℝ≥0) := by
  let t : ℝ := (1/((D:ℝ)*p)+1)/2
  have h0 : 0<(D:ℝ)*p := by linarith
  have ht : 0<t := by dsimp [t]; positivity
  have ht' : t<1 := by
    have hh:1/((D:ℝ)*p)<1 := (div_lt_iff₀ h0).mpr (by linarith)
    dsimp [t]; linarith
  let q : ℝ≥0 := ⟨t,ht.le⟩
  refine ⟨q,by exact_mod_cast ht,by exact_mod_cast ht',?_⟩
  change 1<(D:ℝ)*((p:ℝ)*(q:ℝ))
  change 1<(D:ℝ)*((p:ℝ)*t)
  have he : (D:ℝ)*(p:ℝ)*t=(1+(D:ℝ)*p)/2 := by
    dsimp [t]
    field_simp [show (D:ℝ)≠0 by intro he; simp [he] at h0,show (p:ℝ)≠0 by intro he; simp [he] at h0]
  linarith

theorem virtual_supercritical_flow_ae (hb : 2≤b) (r : LocalRoute b k)
    (p : ℝ≥0) (hp : p≤1) (hs : 1<((b^(k+1):ℕ):ℝ)*p) :
    ∀ᵐ η ∂siteVacancyLaw (Address ⊕ ℕ) p hp,
      ¬(actualWalkable (by omega) r.toPolicy (virtualPhysicalField (by omega) r η)).Finite →
        PhysicalUnitFlow b (actualWalkable (by omega) r.toPolicy (virtualPhysicalField (by omega) r η)) := by
  obtain ⟨q,hq0,hq,hs'⟩:=exists_thinning_parameter p hp hs
  exact virtual_survival_flow_ae hb r p q hp hq.le hq0 hq hs'

#print axioms virtual_physical_flow_of_root
#print axioms virtual_supercritical_flow_ae
end PushyBethe
