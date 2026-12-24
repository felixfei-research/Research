import LiebActualDirichletChamberGlue

/-! The finite genuine Harriman head belongs to the compact-domain
Dirichlet graph: choose compact-supported realizations of each
component, union their finite supports, apply the exact Hilbert norm
closure and then the original wall-sign quotient condition. -/
set_option maxHeartbeats 3500000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {d N M : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))

theorem actual_finite_config_Dirichlet_supported (Ω : Set X)
    (F : Fin M→ActualPhysicalConfigApprox N d ℝ)
    (hF : ∀ k,ActualConfigDirichletSupported Ω (F k)) :
    ActualConfigDirichletSupported Ω (actualFiniteConfigApprox F) := by
  intro n
  have hEach (k : Fin M) := hF k n
  choose K hK hSub hZ using hEach
  let S := ⋃ k,K k
  have hS : IsCompact S := isCompact_iUnion hK
  have hSO : S⊆Ω := by
    intro x hx
    obtain ⟨k,hxk⟩ := Set.mem_iUnion.mp hx
    exact hSub k hxk
  refine ⟨S,hS,hSO,fun x hx=>?_⟩
  have hZero (k : Fin M) := hZ k x (fun hk=>hx (Set.mem_iUnion.mpr ⟨k,hk⟩))
  constructor
  · change actualFiniteConfigVector (fun k=>(F k).approx n) x=0
    ext k
    change (F k).approx n x=0
    exact (hZero k).1
  · intro i
    change actualFiniteConfigVector (fun k=>(F k).approxJet n i) x=0
    ext k
    change (F k).approxJet n i x=0
    exact (hZero k).2 i

theorem actual_finite_config_root_Dirichlet_graph (Ω : Set X)
    (F : Fin M→ActualPhysicalConfigApprox N d ℝ)
    (hF : ∀ k,ActualConfigDirichletGraph Ω (F k).value (F k).jet) :
    let P := actualFiniteConfigApprox F
    ActualConfigDirichletGraph Ω P.root P.rootJet := by
  choose G hv hw hSupp using hF
  let P := actualFiniteConfigApprox F
  let Q := actualFiniteConfigApprox G
  have hVal : Q.value=P.value := by
    funext x
    change actualFiniteConfigVector (fun k=>(G k).value) x=actualFiniteConfigVector (fun k=>(F k).value) x
    congr 1
    funext k
    exact hv k
  have hJet : Q.jet=P.jet := by
    funext i x
    change actualFiniteConfigVector (fun k=>(G k).jet i) x=actualFiniteConfigVector (fun k=>(F k).jet i) x
    congr 1
    funext k
    rw [hw k]
  have hEqV : Q.root=P.root := by
    funext x
    change ‖Q.value x‖=‖P.value x‖
    rw [hVal]
  have hEqW : Q.rootJet=P.rootJet := by
    funext i x
    change inner ℝ (actualHilbertDirection (Q.value x)) (Q.jet i x)=inner ℝ (actualHilbertDirection (P.value x)) (P.jet i x)
    rw [hVal,hJet]
  have h := actual_config_Dirichlet_Hilbert_norm Ω Q (actual_finite_config_Dirichlet_supported Ω G hSupp)
  rw [hEqV,hEqW] at h
  exact h

theorem actual_finite_config_signed_Dirichlet_graph (Ω : Set X)
    (F : Fin M→ActualPhysicalConfigApprox N d ℝ)
    (hF : ∀ k,ActualConfigDirichletGraph Ω (F k).value (F k).jet)
    (hM : ∀ k,Measurable (F k).value) (hDM : ∀ k i,Measurable ((F k).jet i))
    (hRatio : ∀ (k : Fin M) (i j : Fin (N+1)),i<j→Integrable (fun x=>((F k).value x/actualParticleWall i j x)^2)) :
    let P := actualFiniteConfigApprox F
    ActualConfigDirichletGraph Ω (fun x=>actualParticleChamberSign N d x*P.root x)
      (fun i x=>actualParticleChamberSign N d x*P.rootJet i x) := by
  let P := actualFiniteConfigApprox F
  have hPM : Measurable P.value := actual_finite_config_vector_measurable _ hM
  have hPDM i : Measurable (P.jet i) := actual_finite_config_vector_measurable _ (fun k=>hDM k i)
  have hV : Measurable P.root := hPM.norm
  have hD : Measurable (fun x=>actualHilbertDirection (P.value x)) := by
    unfold actualHilbertDirection
    exact (hPM.norm.inv).smul hPM
  have hW (i : I) : Measurable (P.rootJet i) := (continuous_inner (𝕜:=ℝ)).measurable.comp (hD.prodMk (hPDM i))
  apply actual_config_Dirichlet_particle_sign Ω P.root P.rootJet (actual_finite_config_root_Dirichlet_graph Ω F hF) hV hW
  intro p hp
  exact (actual_finite_config_root_ratio F (actualParticleWall p.1 p.2) (fun k=>hRatio k p.1 p.2 (Finset.mem_filter.mp hp).2)).1

theorem actual_finite_Harriman_signed_Dirichlet_graph (Ω : Set X)
    (H : Fin M→Option (ActualHarrimanPhysicalInput d))
    (hF : ∀ k,ActualConfigDirichletGraph Ω (actualHarrimanPhysicalConfigOption N (H k)).value (actualHarrimanPhysicalConfigOption N (H k)).jet) :
    let P := actualFiniteConfigApprox (fun k=>actualHarrimanPhysicalConfigOption N (H k))
    ActualConfigDirichletGraph Ω (fun x=>actualParticleChamberSign N d x*P.root x)
      (fun i x=>actualParticleChamberSign N d x*P.rootJet i x) := by
  apply actual_finite_config_signed_Dirichlet_graph Ω _ hF
  · intro k
    cases h:H k with
    | none => simp [actualHarrimanPhysicalConfigOption,actualZeroPhysicalConfig,h]; exact measurable_const
    | some A => simpa [actualHarrimanPhysicalConfigOption,h] using (actual_harriman_physical_input_measurable (N:=N) A).1
  · intro k i
    cases h:H k with
    | none => simp [actualHarrimanPhysicalConfigOption,actualZeroPhysicalConfig,h]; exact measurable_const
    | some A => simpa [actualHarrimanPhysicalConfigOption,h] using (actual_harriman_physical_input_measurable (N:=N) A).2 i
  · intro k i j hij
    cases h:H k with
    | none => simp [actualHarrimanPhysicalConfigOption,actualZeroPhysicalConfig,h]
    | some A => simpa [actualHarrimanPhysicalConfigOption,h] using actual_harriman_physical_input_wall_ratio A i j hij.ne

#print axioms actual_finite_config_Dirichlet_supported
#print axioms actual_finite_config_root_Dirichlet_graph
#print axioms actual_finite_config_signed_Dirichlet_graph
#print axioms actual_finite_Harriman_signed_Dirichlet_graph
end LiebFiniteSpinSewing
