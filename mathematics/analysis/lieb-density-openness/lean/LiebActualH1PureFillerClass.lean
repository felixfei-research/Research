import LiebActualComplexManuscriptTheorem

/-! Lemma 3 on the full nonnegative (not just normalized) H¹₀ root
cone and genuine output H¹₀ classes. Both signed and symmetric
versions are built by the same physical Harriman lattice graph;
the output joint strong class topology is the standard one. -/
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d:ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))
local notation "Z1" => ActualH1Ambient 0 d ℝ
local notation "Z" => ActualH1Ambient N d ℝ

def ActualNonnegativeH1Root (d:ℕ) (Ω:Set (Fin (d+1)→ℝ)) :=
  {z:ActualH1Ambient 0 d ℝ // z∈actualH1ZeroSet (actualPhysicalProductDomain 0 Ω) ∧
    ∀ᵐ x ∂volume,0≤z.1 x}

def ActualScalarH1Zero (N d:ℕ) (Ω:Set (Fin (d+1)→ℝ)) :=
  {z:ActualH1Ambient N d ℝ // z∈actualH1ZeroSet (actualPhysicalProductDomain N Ω)}

local notation "R" => ActualNonnegativeH1Root d
local notation "S" => ActualScalarH1Zero N d

instance {Ω:Set E} : TopologicalSpace (R Ω) := inferInstanceAs (TopologicalSpace {z:Z1 // _})
instance {Ω:Set E} : FirstCountableTopology (R Ω) := inferInstanceAs (FirstCountableTopology {z:Z1 // _})
instance {Ω:Set E} : TopologicalSpace (S Ω) := inferInstanceAs (TopologicalSpace {z:Z // _})
instance {Ω:Set E} : FirstCountableTopology (S Ω) := inferInstanceAs (FirstCountableTopology {z:Z // _})

def actualPureFillerRootRep {Ω:Set E} (w:R Ω) :=
  Classical.choose (actual_H1_nonnegative_root_rep_exists Ω w.1 w.2.1 w.2.2)

theorem actual_pure_filler_root_rep_spec {Ω:Set E} (w:R Ω) :
    ActualRootDirichletSupported Ω (actualPureFillerRootRep w) ∧
    (∀ x,0≤(actualPureFillerRootRep w).f x) ∧ (actualPureFillerRootRep w).singletonConfig.ambient=w.1 :=
  Classical.choose_spec (actual_H1_nonnegative_root_rep_exists Ω w.1 w.2.1 w.2.2)

def actualPureFillerGraphValue (bos:Bool) (N:ℕ) (A:ActualPhysicalRootApprox d) (ell:ℝ) (hℓ:0<ell) :=
  if bos then actualBosonicLatticeFiller N A ell hℓ else actualCanonicalLatticeFiller N A ell hℓ

def actualPureFillerGraphJet (bos:Bool) (N:ℕ) (A:ActualPhysicalRootApprox d) (ell:ℝ) (hℓ:0<ell) :=
  if bos then actualBosonicLatticeFillerJet N A ell hℓ else actualCanonicalLatticeFillerJet N A ell hℓ

theorem actual_pure_filler_graph_exists {Ω:Set E} (hΩ:IsOpen Ω) (bos:Bool) (w:R Ω) (ell:ℝ) (hℓ:0<ell) :
    ActualConfigDirichletGraph (actualPhysicalProductDomain N Ω)
      (actualPureFillerGraphValue bos N (actualPureFillerRootRep w) ell hℓ)
      (actualPureFillerGraphJet bos N (actualPureFillerRootRep w) ell hℓ) := by
  cases bos
  · exact actual_canonical_filler_Dirichlet_graph Ω _ (actual_pure_filler_root_rep_spec w).1 ell hℓ
  · exact (actual_Dirichlet_graph_smooth_equiv _ (actual_physical_product_domain_open Ω hΩ) _ _).mpr
      (actual_bosonic_filler_smooth_Dirichlet Ω hΩ _ (actual_pure_filler_root_rep_spec w).1 ell hℓ)

def actualPureFillerGraph {Ω:Set E} (hΩ:IsOpen Ω) (bos:Bool) (w:R Ω) (ell:ℝ) (hℓ:0<ell) :=
  Classical.choose (actual_pure_filler_graph_exists (N:=N) hΩ bos w ell hℓ)

theorem actual_pure_filler_graph_spec {Ω:Set E} (hΩ:IsOpen Ω) (bos:Bool) (w:R Ω) (ell:ℝ) (hℓ:0<ell) :
    (actualPureFillerGraph (N:=N) hΩ bos w ell hℓ).value=actualPureFillerGraphValue bos N (actualPureFillerRootRep w) ell hℓ ∧
    (actualPureFillerGraph (N:=N) hΩ bos w ell hℓ).jet=actualPureFillerGraphJet bos N (actualPureFillerRootRep w) ell hℓ ∧
    ActualConfigDirichletSupported (actualPhysicalProductDomain N Ω) (actualPureFillerGraph (N:=N) hΩ bos w ell hℓ) :=
  Classical.choose_spec (actual_pure_filler_graph_exists (N:=N) hΩ bos w ell hℓ)

def actualPureFillerClass {Ω:Set E} (hΩ:IsOpen Ω) (bos:Bool) (ell:{r:ℝ // 0<r}) (w:R Ω) : S Ω :=
  ⟨(actualPureFillerGraph (N:=N) hΩ bos w ell.1 ell.2).ambient,
    actual_supported_graph_ambient_in_H1_zero _ (actual_physical_product_domain_open Ω hΩ) _
      (actual_pure_filler_graph_spec hΩ bos w ell.1 ell.2).2.2⟩

theorem actual_pure_filler_class_joint_continuous {Ω:Set E} (hΩ:IsOpen Ω) (bos:Bool) :
    Continuous (fun q : {r:ℝ // 0<r}×R Ω=>actualPureFillerClass (N:=N) hΩ bos q.1 q.2) := by
  rw [continuous_iff_seqContinuous]
  intro Q q hQ
  let ell n := (Q n).1.1
  let ell0 := q.1.1
  let A n := actualPureFillerRootRep (Q n).2
  let A0 := actualPureFillerRootRep q.2
  have hL : Tendsto ell atTop (𝓝 ell0) := ((continuous_subtype_val.comp continuous_fst).tendsto q).comp hQ
  obtain ⟨a,ha,hlo0,hlo⟩:=actual_positive_sequence_uniform_lower ell ell0 (fun n=>(Q n).1.2) q.1.2 hL
  have hW : Tendsto (fun n=>(Q n).2) atTop (𝓝 q.2) := (continuous_snd.tendsto q).comp hQ
  have hS : Tendsto (fun n=>(A n).singletonConfig.ambient) atTop (𝓝 A0.singletonConfig.ambient) := by
    simp only [A,A0,(actual_pure_filler_root_rep_spec _).2.2]
    exact tendsto_subtype_rng.mp hW
  obtain ⟨hV,hJ⟩ := (actual_root_singleton_strong_iff A A0).mp hS
  have hStrong : Tendsto (fun n=>∫ x,(actualPureFillerGraphValue bos N (A n) (ell n) (ha.trans_le (hlo n)) x-
        actualPureFillerGraphValue bos N A0 ell0 (ha.trans_le hlo0) x)^2) atTop (𝓝 0) ∧
      ∀ i,Tendsto (fun n=>∫ x,(actualPureFillerGraphJet bos N (A n) (ell n) (ha.trans_le (hlo n)) i x-
        actualPureFillerGraphJet bos N A0 ell0 (ha.trans_le hlo0) i x)^2) atTop (𝓝 0) := by
    cases bos
    · exact actual_canonical_physical_lattice_filler_joint_strong (N:=N) A A0 ell ell0 a ha hlo hlo0 hL hV hJ
    · exact actual_bosonic_filler_joint_strong (N:=N) Ω hΩ A A0
        (fun n=>(actual_pure_filler_root_rep_spec (Q n).2).1)
        (actual_pure_filler_root_rep_spec q.2).1 hV hJ ell ell0 a ha hlo hlo0 hL
  apply tendsto_subtype_rng.mpr
  change Tendsto (fun n=>(actualPureFillerGraph (N:=N) hΩ bos (Q n).2 (ell n) (ha.trans_le (hlo n))).ambient)
    atTop (𝓝 (actualPureFillerGraph (N:=N) hΩ bos q.2 ell0 (ha.trans_le hlo0)).ambient)
  apply (actual_H1_ambient_strong_iff _ _).mpr
  simpa only [(actual_pure_filler_graph_spec _ _ _ _ _).1,(actual_pure_filler_graph_spec _ _ _ _ _).2.1,
    Real.norm_eq_abs,sq_abs,A,A0] using hStrong

#print axioms actual_pure_filler_root_rep_spec
#print axioms actual_pure_filler_graph_exists
#print axioms actual_pure_filler_graph_spec
#print axioms actual_pure_filler_class_joint_continuous
end LiebFiniteSpinSewing
