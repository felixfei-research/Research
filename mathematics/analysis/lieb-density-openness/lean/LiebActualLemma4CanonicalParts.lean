import LiebActualH1PureFillerProperties

/-! The original Lemma 4 component maps on supported physical
graphs, with the diagonal values built into one literal E-defined
map. Both statistics are covered by a fixed unit signed action. -/
set_option maxHeartbeats 2600000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d s:ℕ} {K:Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "J" => Fin (N+1)
local notation "I" => (J×Fin (d+1))
local notation "V" => ActualSpinFibre N s K
local notation "A" => ActualSpinString N s
local notation "Q" => (Fin N→Fin 2)
local notation "Q0" => (fun _ : Fin N=>(0:Fin 2))

structure ActualLemma4Input (Ω:Set E) (sgn:Equiv.Perm J→ℝ) where
  F : ActualPhysicalConfigApprox N d V
  r : ActualPhysicalRootApprox d
  t : ActualPhysicalRootApprox d
  Fdom : ActualConfigDirichletSupported (actualPhysicalProductDomain N Ω) F
  rdom : ActualRootDirichletSupported Ω r
  tdom : ActualRootDirichletSupported Ω t
  rnonneg : ∀ x,0≤r.f x
  tnonneg : ∀ x,0≤t.f x
  rmass : (∫ x,(r.f x)^2)=((N+1:ℕ):ℝ)
  tmass : (∫ x,(t.f x)^2)=((N+1:ℕ):ℝ)
  density : ∀ᵐ x ∂volume,(r.f x)^2=actualSpinPhysicalDensity F.value x
  exchange : ∀ σ:Equiv.Perm J,∀ᵐ x ∂volume,∀ a:A,F.value (actualPhysicalPermute σ x) (fun j=>a (σ j))=sgn σ • F.value x a

local notation "D" => ActualLemma4Input (s:=s) (K:=K)

def ActualLemma4Input.energy {Ω:Set E} {sgn:Equiv.Perm J→ℝ} (p:D Ω sgn) := actualRootSlackE p.r p.t
def ActualLemma4Input.delta {Ω:Set E} {sgn:Equiv.Perm J→ℝ} (p:D Ω sgn) := actualRootSlackDelta p.r p.t

theorem actual_Lemma4_positive_params {Ω:Set E} {sgn:Equiv.Perm J→ℝ} (p:D Ω sgn) (hE:0<p.energy) :
    0<p.delta ∧ p.delta≤1 :=
  ⟨lt_min (by norm_num) (Real.sqrt_pos.mpr hE),(min_le_left _ _).trans (by norm_num)⟩

theorem actual_Lemma4_offdiag_iff {Ω:Set E} {sgn:Equiv.Perm J→ℝ} (p:D Ω sgn) :
    0<p.energy ↔ ¬(p.r.f=ᵐ[volume] p.t.f) := by
  constructor
  · intro h he
    exact (ne_of_gt h) (actual_root_slack_E_eq_zero p.r p.t he)
  · intro h
    exact lt_of_le_of_ne (actual_root_slack_E_bounds p.r p.t).2.2.1
      (Ne.symm fun h0=>h (actual_root_slack_E_zero_implies_eq p.r p.t h0))

def actualLemma4DiagonalConfig (F:ActualPhysicalConfigApprox N d V) (α:J→Fin 2) :=
  F.mapCLM (actualDiagonalWord α • ContinuousLinearMap.id ℝ V)

theorem actual_Lemma4_diagonal_config_spec (Ω:Set X) (F:ActualPhysicalConfigApprox N d V)
    (hF:ActualConfigDirichletSupported Ω F) (α:J→Fin 2) :
    (actualLemma4DiagonalConfig F α).value=(fun x=>actualDiagonalWord α • F.value x) ∧
    (actualLemma4DiagonalConfig F α).jet=(fun i x=>actualDiagonalWord α • F.jet i x) ∧
    ActualConfigDirichletSupported Ω (actualLemma4DiagonalConfig F α) := by
  refine ⟨rfl,rfl,?_⟩
  intro n
  obtain ⟨L,hL,hSub,hZ⟩:=hF n
  refine ⟨L,hL,hSub,fun x hx=>?_⟩
  change (actualDiagonalWord α • F.approx n x=0) ∧ ∀ i,actualDiagonalWord α • F.approxJet n i x=0
  exact ⟨by rw [(hZ x hx).1,smul_zero],fun i=>by rw [(hZ x hx).2 i,smul_zero]⟩

def actualLemma4UGraph {Ω:Set E} {sgn:Equiv.Perm J→ℝ} (hs:∀ σ,|sgn σ|=1) (p:D Ω sgn) (α:J→Fin 2) :
    ActualPhysicalConfigApprox N d V :=
  if hE:0<p.energy then
    Classical.choose (actual_unregularized_all_slot_graph (actualPhysicalProductDomain N Ω)
      p.F p.Fdom p.r p.t p.rnonneg p.tnonneg p.density sgn hs p.exchange p.delta
      (actual_Lemma4_positive_params p hE).1 (actual_Lemma4_positive_params p hE).2 α)
  else actualLemma4DiagonalConfig p.F α

theorem actual_Lemma4_U_positive_spec {Ω:Set E} {sgn:Equiv.Perm J→ℝ} (hs:∀ σ,|sgn σ|=1) (p:D Ω sgn)
    (hE:0<p.energy) (α:J→Fin 2) :
    (actualLemma4UGraph hs p α).value=actualPhysicalWeightedProduct (actualSlackPhysicalFactors p.delta p.r p.t α) p.F ∧
    (actualLemma4UGraph hs p α).jet=actualPhysicalWeightedProductJet p.r.f (actualSlackPhysicalFactors p.delta p.r p.t α)
      (actualSlackPhysicalNumerators p.delta p.r p.t α) p.F ∧
    ActualConfigDirichletSupported (actualPhysicalProductDomain N Ω) (actualLemma4UGraph hs p α) := by
  unfold actualLemma4UGraph
  rw [dif_pos hE]
  exact Classical.choose_spec (actual_unregularized_all_slot_graph (actualPhysicalProductDomain N Ω)
      p.F p.Fdom p.r p.t p.rnonneg p.tnonneg p.density sgn hs p.exchange p.delta
      (actual_Lemma4_positive_params p hE).1 (actual_Lemma4_positive_params p hE).2 α)

theorem actual_Lemma4_U_diagonal_spec {Ω:Set E} {sgn:Equiv.Perm J→ℝ} (hs:∀ σ,|sgn σ|=1) (p:D Ω sgn)
    (hE:¬0<p.energy) (α:J→Fin 2) :
    (actualLemma4UGraph hs p α).value=(fun x=>actualDiagonalWord α • p.F.value x) ∧
    (actualLemma4UGraph hs p α).jet=(fun i x=>actualDiagonalWord α • p.F.jet i x) ∧
    ActualConfigDirichletSupported (actualPhysicalProductDomain N Ω) (actualLemma4UGraph hs p α) := by
  unfold actualLemma4UGraph
  rw [dif_neg hE]
  exact actual_Lemma4_diagonal_config_spec _ p.F p.Fdom α

theorem actual_Lemma4_U_supported {Ω:Set E} {sgn:Equiv.Perm J→ℝ} (hs:∀ σ,|sgn σ|=1) (p:D Ω sgn) (α:J→Fin 2) :
    ActualConfigDirichletSupported (actualPhysicalProductDomain N Ω) (actualLemma4UGraph hs p α) := by
  by_cases hE:0<p.energy
  · exact (actual_Lemma4_U_positive_spec hs p hE α).2.2
  · exact (actual_Lemma4_U_diagonal_spec hs p hE α).2.2

def actualZeroRootApprox (d:ℕ) : ActualPhysicalRootApprox d where
  f:=fun _=>0
  df:=fun _ _=>0
  approx:=fun _ _=>0
  approxJet:=fun _ _ _=>0
  fMeasure:=measurable_const
  dfMeasure:=fun _=>measurable_const
  fMem:=MemLp.zero
  dfMem:=fun _=>MemLp.zero
  approxContinuous:=fun _=>continuous_const
  approxJetContinuous:=fun _ _=>continuous_const
  approxCompact:=fun _=>HasCompactSupport.intro isCompact_empty (fun _ _=>rfl)
  approxJetCompact:=fun _ _=>HasCompactSupport.intro isCompact_empty (fun _ _=>rfl)
  approxDerivative:=fun _ _ _ _=>hasDerivAt_const _ _
  approxStrong:=by simp
  approxJetStrong:=fun _=>by simp

theorem actual_zero_root_supported (Ω:Set E) : ActualRootDirichletSupported Ω (actualZeroRootApprox d) := by
  intro n
  exact ⟨∅,isCompact_empty,empty_subset _,fun x hx=>⟨rfl,fun _=>rfl⟩⟩

def actualLemma4BGraph {Ω:Set E} {sgn:Equiv.Perm J→ℝ} (p:D Ω sgn) : ActualPhysicalRootApprox d :=
  if hE:0<p.energy then
    Classical.choose (actual_slack_B_root_Dirichlet_graph Ω p.r p.t p.rdom p.tdom p.rnonneg p.tnonneg p.delta
      (actual_Lemma4_positive_params p hE).1 (actual_Lemma4_positive_params p hE).2)
  else actualZeroRootApprox d

theorem actual_Lemma4_B_positive_spec {Ω:Set E} {sgn:Equiv.Perm J→ℝ} (p:D Ω sgn) (hE:0<p.energy) :
    ActualRootDirichletSupported Ω (actualLemma4BGraph p) ∧
    (actualLemma4BGraph p).f=(fun x=>slackB p.delta (p.r.f x) (p.t.f x)) ∧
    (actualLemma4BGraph p).df=actualBGraphJet p.delta p.r p.t := by
  unfold actualLemma4BGraph
  rw [dif_pos hE]
  exact Classical.choose_spec (actual_slack_B_root_Dirichlet_graph Ω p.r p.t p.rdom p.tdom p.rnonneg p.tnonneg p.delta
      (actual_Lemma4_positive_params p hE).1 (actual_Lemma4_positive_params p hE).2)

theorem actual_Lemma4_B_supported {Ω:Set E} {sgn:Equiv.Perm J→ℝ} (p:D Ω sgn) :
    ActualRootDirichletSupported Ω (actualLemma4BGraph p) := by
  by_cases h:0<p.energy
  · exact (actual_Lemma4_B_positive_spec p h).1
  · unfold actualLemma4BGraph
    rw [dif_neg h]
    exact actual_zero_root_supported Ω

#print axioms actual_Lemma4_positive_params
#print axioms actual_Lemma4_offdiag_iff
#print axioms actual_Lemma4_diagonal_config_spec
#print axioms actual_Lemma4_U_positive_spec
#print axioms actual_Lemma4_U_diagonal_spec
#print axioms actual_Lemma4_U_supported
#print axioms actual_zero_root_supported
#print axioms actual_Lemma4_B_positive_spec
#print axioms actual_Lemma4_B_supported
end LiebFiniteSpinSewing
