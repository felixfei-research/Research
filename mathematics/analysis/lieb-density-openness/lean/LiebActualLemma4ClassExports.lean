import LiebActualLemma4InitialResidual

/-! Direct Lemma 4 class-valued exports for both actual manuscript
state spaces. All binary components, b and the initial residual
w_0 jointly converge in the literal strong H¹₀ topology. These
are the old-residual objects, before tube selection and sewing. -/
set_option maxHeartbeats 3300000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {m d s:ℕ} {K:Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (m+2)→E)
local notation "J" => Fin (m+2)
local notation "I" => (J×Fin (d+1))
local notation "V" => ActualSpinFibre (m+1) s K
local notation "D" => ActualLemma4Input (N:=m+1) (s:=s) (K:=K)
local notation "Ferm" => ActualFermionState m d s K
local notation "Bos" => ActualBosonState m d s K
local notation "R" => ActualDensityState m d
local notation "Z" => ActualH1Ambient (m+1) d V
local notation "Y" => ActualH1Ambient 0 d ℝ

def actualLemma4FermionicInput {Ω:Set E} (p:Ferm Ω) (t:R Ω) : D Ω actualRealPermutationSign where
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

def actualLemma4BosonicInput {Ω:Set E} (p:Bos Ω) (t:R Ω) : D Ω (fun _=>1) where
  F:=actualBosonRep p
  r:=actualBosonRoot p
  t:=actualDensityRep t
  Fdom:=(actual_boson_rep_spec p).1
  rdom:=(actual_boson_root_spec p).1
  tdom:=(actual_density_rep_spec t).1
  rnonneg:=(actual_boson_root_spec p).2.1
  tnonneg:=(actual_density_rep_spec t).2.1
  rmass:=(actual_boson_root_spec p).2.2.2.2
  tmass:=(actual_density_rep_spec t).2.2.2
  density:=(actual_boson_root_spec p).2.2.2.1
  exchange:=(actual_boson_rep_spec p).2.2.2

theorem actual_Lemma4_fermion_input_strong {Ω:Set E} {p:Ferm Ω} {t:R Ω} {P:ℕ→Ferm Ω} {T:ℕ→R Ω}
    (hp:Tendsto P atTop (𝓝 p)) (ht:Tendsto T atTop (𝓝 t)) :
    ActualLemma4Strong (fun n=>actualLemma4FermionicInput (P n) (T n)) (actualLemma4FermionicInput p t) := by
  obtain ⟨hF,hFj⟩:=actual_fermion_rep_strong hp
  obtain ⟨hR,hRj⟩:=actual_fermion_root_strong hp
  obtain ⟨hT,hTj⟩:=actual_density_rep_strong ht
  exact ⟨hF,hFj,hR,hRj,hT,hTj⟩

theorem actual_Lemma4_boson_input_strong {Ω:Set E} {p:Bos Ω} {t:R Ω} {P:ℕ→Bos Ω} {T:ℕ→R Ω}
    (hp:Tendsto P atTop (𝓝 p)) (ht:Tendsto T atTop (𝓝 t)) :
    ActualLemma4Strong (fun n=>actualLemma4BosonicInput (P n) (T n)) (actualLemma4BosonicInput p t) := by
  obtain ⟨hF,hFj⟩:=actual_boson_rep_strong hp
  obtain ⟨hR,hRj⟩:=actual_boson_root_strong hp
  obtain ⟨hT,hTj⟩:=actual_density_rep_strong ht
  exact ⟨hF,hFj,hR,hRj,hT,hTj⟩

def actualLemma4ClassParts {Ω:Set E} {sgn:Equiv.Perm J→ℝ} (hs:∀ σ,|sgn σ|=1) (p:D Ω sgn) :
    ((J→Fin 2)→Z) × (Y×Y) :=
  (fun α=>(actualLemma4UGraph hs p α).ambient,
    (actualLemma4BGraph p).singletonConfig.ambient,(actualLemma4W0Graph hs p).singletonConfig.ambient)

theorem actual_Lemma4_class_parts_supported {Ω:Set E} {sgn:Equiv.Perm J→ℝ} (hΩ:IsOpen Ω)
    (hs:∀ σ,|sgn σ|=1) (p:D Ω sgn) :
    (∀ α,(actualLemma4ClassParts hs p).1 α∈actualH1ZeroSet (actualPhysicalProductDomain (m+1) Ω)) ∧
    (actualLemma4ClassParts hs p).2.1∈actualH1ZeroSet (actualPhysicalProductDomain 0 Ω) ∧
    (actualLemma4ClassParts hs p).2.2∈actualH1ZeroSet (actualPhysicalProductDomain 0 Ω) := by
  refine ⟨fun α=>actual_supported_graph_ambient_in_H1_zero _ (actual_physical_product_domain_open Ω hΩ) _
      (actual_Lemma4_U_supported hs p α),?_ ,?_⟩
  · exact actual_supported_graph_ambient_in_H1_zero _ (actual_physical_product_domain_open Ω hΩ) _
      (actual_root_singleton_supported Ω _ (actual_Lemma4_B_supported p))
  · exact actual_supported_graph_ambient_in_H1_zero _ (actual_physical_product_domain_open Ω hΩ) _
      (actual_root_singleton_supported Ω _ (actual_Lemma4_W0_graph_spec hs p).1)

theorem actual_Lemma4_class_parts_strong {Ω:Set E} {sgn:Equiv.Perm J→ℝ} (hs:∀ σ,|sgn σ|=1)
    (P:ℕ→D Ω sgn) (p:D Ω sgn) (h:ActualLemma4Strong P p) :
    Tendsto (fun n=>actualLemma4ClassParts hs (P n)) atTop (𝓝 (actualLemma4ClassParts hs p)) := by
  have hS:=actual_Lemma4_parts_full_strong hs P p h
  have hW:=actual_Lemma4_W0_full_strong hs P p h
  apply Tendsto.prodMk_nhds
  · apply tendsto_pi_nhds.mpr
    intro α
    exact (actual_H1_ambient_strong_iff _ _).mpr ⟨hS.uv α,hS.uj α⟩
  · apply Tendsto.prodMk_nhds
    · exact (actual_root_singleton_strong_iff _ _).mpr ⟨hS.bv,hS.bj⟩
    · exact (actual_root_singleton_strong_iff _ _).mpr hW

theorem actual_H1_fermionic_Lemma4_parts_continuous {Ω:Set E} :
    Continuous (fun q:Ferm Ω×R Ω=>actualLemma4ClassParts (s:=s) (K:=K) actual_real_sign_abs
      (actualLemma4FermionicInput q.1 q.2)) := by
  rw [continuous_iff_seqContinuous]
  intro Q q hQ
  apply actual_Lemma4_class_parts_strong
  exact actual_Lemma4_fermion_input_strong ((continuous_fst.tendsto q).comp hQ) ((continuous_snd.tendsto q).comp hQ)

theorem actual_H1_bosonic_Lemma4_parts_continuous {Ω:Set E} :
    Continuous (fun q:Bos Ω×R Ω=>actualLemma4ClassParts (s:=s) (K:=K) (by intro σ; norm_num)
      (actualLemma4BosonicInput q.1 q.2)) := by
  rw [continuous_iff_seqContinuous]
  intro Q q hQ
  apply actual_Lemma4_class_parts_strong
  exact actual_Lemma4_boson_input_strong ((continuous_fst.tendsto q).comp hQ) ((continuous_snd.tendsto q).comp hQ)

theorem actual_Lemma4_diagonal_values {Ω:Set E} {sgn:Equiv.Perm J→ℝ} (hs:∀ σ,|sgn σ|=1)
    (p:D Ω sgn) (he:p.r.f=ᵐ[volume] p.t.f) :
    (∀ α,(actualLemma4UGraph hs p α).value=(fun x=>actualDiagonalWord α • p.F.value x)) ∧
    (actualLemma4BGraph p).f=0 ∧ ((actualLemma4W0Graph hs p).f=ᵐ[volume] (fun _=>0)) := by
  have hE:¬0<p.energy:=fun h=>((actual_Lemma4_offdiag_iff p).mp h) he
  refine ⟨fun α=>(actual_Lemma4_U_diagonal_spec hs p hE α).1,?_,?_⟩
  · unfold actualLemma4BGraph
    rw [dif_neg hE]
    rfl
  · have hV:(actualLemma4UGraph hs p (actualHeadWord (fun _=>0))).value=p.F.value := by
      rw [(actual_Lemma4_U_diagonal_spec hs p hE _).1,actual_head_word_diagonal,if_pos rfl]
      funext x;simp
    filter_upwards [actual_Lemma4_W0_identity hs p,p.density,he] with x hx hd hr
    rw [hV,←hd,hr] at hx
    nlinarith only [hx.2,sq_nonneg ((actualLemma4W0Graph hs p).f x)]

#print axioms actual_Lemma4_fermion_input_strong
#print axioms actual_Lemma4_boson_input_strong
#print axioms actual_Lemma4_class_parts_supported
#print axioms actual_Lemma4_class_parts_strong
#print axioms actual_H1_fermionic_Lemma4_parts_continuous
#print axioms actual_H1_bosonic_Lemma4_parts_continuous
#print axioms actual_Lemma4_diagonal_values
end LiebFiniteSpinSewing
