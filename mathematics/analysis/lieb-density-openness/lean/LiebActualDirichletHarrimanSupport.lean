import LiebActualDirichletConfigurationGraph

/-! Actual compact-domain support of the root's localized cutoff
approximations, and of the genuine normalized physical Slater and
every differentiated column. This uses compact products inside the
domain, not the weaker condition of zero exterior values. -/
set_option maxHeartbeats 3400000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {d N : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))

def ActualRootDirichletSupported (Ω : Set E) (F : ActualPhysicalRootApprox d) : Prop :=
  ∀ l,∃ K : Set E,IsCompact K ∧ K⊆Ω ∧
    ∀ x∉K,F.approx l x=0 ∧ ∀ j,F.approxJet l j x=0

def actualPhysicalProductDomain (N : ℕ) (Ω : Set E) : Set (Fin (N+1)→E) :=
  Set.univ.pi (fun _=>Ω)

theorem actual_physical_lattice_root_Dirichlet_support (Ω : Set E) (F : ActualPhysicalRootApprox d)
    (hF : ActualRootDirichletSupported Ω F) (h : ℝ) (hh : 0<h) (k : ℕ) :
    ActualRootDirichletSupported Ω (actualPhysicalLatticeRoot F h hh k) := by
  intro l
  obtain ⟨K,hK,hSub,hZero⟩ := hF l
  refine ⟨K,hK,hSub,fun x hx=>?_⟩
  have hZ := hZero x hx
  constructor
  · change actualPhysicalLatticeEta h k x*F.approx l x=0
    rw [hZ.1,mul_zero]
  · intro j
    change actualPhysicalLatticeEta h k x*F.approxJet l j x+actualPhysicalLatticeEtaJet h k j x*F.approx l x=0
    rw [hZ.1,hZ.2 j,mul_zero,mul_zero,add_zero]

theorem actual_cartesian_Harriman_jet_zero_outside_column
    (a : ℝ→ℝ) (m : ℝ) (f : E→ℝ) (df : Fin (d+1)→E→ℝ)
    (i : I) (x : X) (q : Fin (N+1))
    (hf : f (x q)=0) (hd : ∀ j,df j (x q)=0) :
    actualCartesianNormalizedHarrimanJet a m N f df i x=0 := by
  unfold actualCartesianNormalizedHarrimanJet actualConfigurationSlaterJet changedColumnSlater columnSlater
  let M : Matrix (Fin (N+1)) (Fin (N+1)) ℂ := Matrix.of
    (fun k j=>(if j=i.1 then actualCartesianHarrimanOrbitalJet a m (N+1) f df k i.2 else actualCartesianHarrimanOrbital a m (N+1) f k) (x j))
  have hCol (k : Fin (N+1)) : M k q=0 := by
    change (if q=i.1 then actualCartesianHarrimanOrbitalJet a m (N+1) f df k i.2 else actualCartesianHarrimanOrbital a m (N+1) f k) (x q)=0
    by_cases he : q=i.1
    · rw [if_pos he,actual_Cartesian_Harriman_orbital_jet_product,actualComplexMultiplierJet,hd i.2,hf,Complex.ofReal_zero,mul_zero,mul_zero,add_zero]
    · rw [if_neg he,actual_Cartesian_Harriman_orbital_product,hf,Complex.ofReal_zero,mul_zero]
  have hDet : M.det=0 := by
    rw [Matrix.det_apply']
    apply Finset.sum_eq_zero
    intro σ _
    have hP : (∏ j,M (σ j) j)=0 := Finset.prod_eq_zero (Finset.mem_univ q) (hCol (σ q))
    rw [hP,mul_zero]
  change harrimanSlaterScale m N*M.det=0
  rw [hDet,mul_zero]

theorem actual_physical_canonical_Harriman_Dirichlet_graph (Ω : Set E)
    (F : ActualPhysicalRootApprox d) (hF : ActualRootDirichletSupported Ω F) :
    let G := actualHarrimanPhysicalConfigOption N (actualCanonicalOptionalHarriman F)
    ActualConfigDirichletGraph (actualPhysicalProductDomain N Ω) G.value G.jet := by
  unfold actualCanonicalOptionalHarriman
  split_ifs with hm
  · let H := actualCanonicalHarrimanInput F hm
    have hs := actual_canonical_Harriman_input_spec F hm
    let G := actualRealHarrimanConfigApprox (N:=N) H.a H.da H.m H.posMass H.aMem H.daMem H.aAC
      F.approx F.approxJet F.f F.df F.approxContinuous F.approxJetContinuous F.approxCompact F.approxJetCompact
      F.approxDerivative F.fMeasure F.dfMeasure F.fMem F.dfMem F.approxStrong F.approxJetStrong
    refine ⟨G,?_,?_,?_⟩
    · funext x
      change (actualCartesianNormalizedHarriman H.a H.m N F.f x).re=(actualCartesianNormalizedHarriman H.a H.m N H.f x).re
      rw [hs.1]
    · funext i x
      change (actualCartesianNormalizedHarrimanJet H.a H.m N F.f F.df i x).re=(actualCartesianNormalizedHarrimanJet H.a H.m N H.f H.df i x).re
      rw [hs.1,hs.2.1]
    · intro l
      obtain ⟨K,hK,hSub,hZero⟩ := hF l
      let P : Set X := Set.univ.pi (fun _=>K)
      have hP : IsCompact P := isCompact_univ_pi (fun _=>hK)
      have hPS : P⊆actualPhysicalProductDomain N Ω := by
        intro x hx
        exact fun i _=>hSub (hx i (Set.mem_univ i))
      refine ⟨P,hP,hPS,fun x hx=>?_⟩
      have hNot : ¬∀ i,x i∈K := by
        intro h
        exact hx (fun i _=>h i)
      push_neg at hNot
      obtain ⟨q,hq⟩ := hNot
      have hf := (hZero (x q) hq).1
      have hdf := (hZero (x q) hq).2
      constructor
      · change (actualCartesianNormalizedHarriman H.a H.m N (F.approx l) x).re=0
        rw [actual_cartesian_Harriman_zero_if_column_zero _ _ _ _ q hf,Complex.zero_re]
      · intro i
        change (actualCartesianNormalizedHarrimanJet H.a H.m N (F.approx l) (F.approxJet l) i x).re=0
        rw [actual_cartesian_Harriman_jet_zero_outside_column _ _ _ _ i x q hf hdf,Complex.zero_re]
  · refine ⟨actualZeroPhysicalConfig N d,rfl,rfl,fun n=>?_⟩
    exact ⟨∅,isCompact_empty,Set.empty_subset _,fun _ _=>⟨rfl,fun _=>rfl⟩⟩

theorem actual_physical_lattice_Harriman_Dirichlet_graph (Ω : Set E)
    (F : ActualPhysicalRootApprox d) (hF : ActualRootDirichletSupported Ω F) (h : ℝ) (hh : 0<h) (k : ℕ) :
    let G := actualPhysicalLatticeConfig N F h hh k
    ActualConfigDirichletGraph (actualPhysicalProductDomain N Ω) G.value G.jet :=
  actual_physical_canonical_Harriman_Dirichlet_graph Ω _ (actual_physical_lattice_root_Dirichlet_support Ω F hF h hh k)

#print axioms actual_physical_lattice_root_Dirichlet_support
#print axioms actual_cartesian_Harriman_jet_zero_outside_column
#print axioms actual_physical_canonical_Harriman_Dirichlet_graph
#print axioms actual_physical_lattice_Harriman_Dirichlet_graph
end LiebFiniteSpinSewing
