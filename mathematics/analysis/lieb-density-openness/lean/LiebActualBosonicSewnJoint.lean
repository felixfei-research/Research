import LiebActualBosonicSpinSewing

/-! Canonical physical retained wave plus the symmetric absolute-value
lattice filler. At positive limiting radius and strong canonical
residual roots, both the actual sewn values and all weak jets converge. -/
set_option maxHeartbeats 2000000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))
local notation "V" => ActualSpinFibre N s K

def actualBosonicSewnWave (ell : ℝ) (hℓ : 0<ell) (v : X→V) (R : ActualPhysicalRootApprox d) (u : K) (x:X) :=
  actualPhysicalSpinRetained ell v x+actualSpinFillerInjection u (actualBosonicLatticeFiller N R ell hℓ x)
def actualBosonicSewnJet (ell : ℝ) (hℓ : 0<ell) (v : X→V) (w : I→X→V) (R : ActualPhysicalRootApprox d) (u : K) (i:I) (x:X) :=
  actualPhysicalSpinRetainedJet ell v w i x+actualSpinFillerInjection u (actualBosonicLatticeFillerJet N R ell hℓ i x)

theorem actual_bosonic_sewn_joint_positive_radius (Ω : Set E) (hΩ : IsOpen Ω)
    (F : ℕ→ActualPhysicalConfigApprox N d V) (F0 : ActualPhysicalConfigApprox N d V)
    (hFdom : ∀ n,ActualConfigDirichletSupported (actualPhysicalProductDomain N Ω) (F n))
    (hF0dom : ActualConfigDirichletSupported (actualPhysicalProductDomain N Ω) F0)
    (hF : Tendsto (fun n=>∫ x,‖(F n).value x-F0.value x‖^2) atTop (𝓝 0))
    (hJ : ∀ i,Tendsto (fun n=>∫ x,‖(F n).jet i x-F0.jet i x‖^2) atTop (𝓝 0))
    (A : ℕ→ActualPhysicalRootApprox d) (A0 : ActualPhysicalRootApprox d)
    (hAdom : ∀ n,ActualRootDirichletSupported Ω (A n)) (hA0dom : ActualRootDirichletSupported Ω A0)
    (hA : Tendsto (fun n=>∫ x,((A n).f x-A0.f x)^2) atTop (𝓝 0))
    (hAj : ∀ j,Tendsto (fun n=>∫ x,((A n).df j x-A0.df j x)^2) atTop (𝓝 0))
    (ell : ℕ→ℝ) (ell0 a : ℝ) (ha : 0<a) (hLo : ∀ n,a≤ell n) (hLo0 : a≤ell0)
    (hL : Tendsto ell atTop (𝓝 ell0)) (u : K) (hu : ‖u‖=1) :
    let T n := actualBosonicSewnWave (ell n) (ha.trans_le (hLo n)) (F n).value (A n) u
    let T0 := actualBosonicSewnWave ell0 (ha.trans_le hLo0) F0.value A0 u
    let DT n := actualBosonicSewnJet (ell n) (ha.trans_le (hLo n)) (F n).value (F n).jet (A n) u
    let DT0 := actualBosonicSewnJet ell0 (ha.trans_le hLo0) F0.value F0.jet A0 u
    Tendsto (fun n=>∫ x,‖T n x-T0 x‖^2) atTop (𝓝 0) ∧
    ∀ i,Tendsto (fun n=>∫ x,‖DT n i x-DT0 i x‖^2) atTop (𝓝 0) := by
  have hDom := actual_physical_product_domain_open (N:=N) Ω hΩ
  let hℓ n := ha.trans_le (hLo n)
  let hℓ0 := ha.trans_le hLo0
  let G n := actualPhysicalSpinRetained (ell n) (F n).value
  let G0 := actualPhysicalSpinRetained ell0 F0.value
  let DG n := actualPhysicalSpinRetainedJet (ell n) (F n).value (F n).jet
  let DG0 := actualPhysicalSpinRetainedJet ell0 F0.value F0.jet
  let J : ℝ→L[ℝ]V := actualSpinFillerInjection u
  let W n x := J (actualBosonicLatticeFiller N (A n) (ell n) (hℓ n) x)
  let W0 x := J (actualBosonicLatticeFiller N A0 ell0 hℓ0 x)
  let DW n i x := J (actualBosonicLatticeFillerJet N (A n) (ell n) (hℓ n) i x)
  let DW0 i x := J (actualBosonicLatticeFillerJet N A0 ell0 hℓ0 i x)
  have hTube := actual_physical_spin_tube_joint_strong F F0 ell ell0 a ha hLo hLo0 hL hF hJ
  have hFill := actual_bosonic_filler_joint_strong (N:=N) Ω hΩ A A0 hAdom hA0dom hA hAj ell ell0 a ha hLo hLo0 hL
  have hGM n := actual_config_Dirichlet_graph_memLp _ _ _ ((actual_Dirichlet_graph_smooth_equiv _ hDom _ _).mpr
    ((actual_physical_spin_tube_graphs _ hDom (F n).value (F n).jet
      ((actual_Dirichlet_graph_smooth_equiv _ hDom _ _).mp ⟨F n,rfl,rfl,hFdom n⟩) (ell n) (hℓ n)).2.2))
  have hGM0 := actual_config_Dirichlet_graph_memLp _ _ _ ((actual_Dirichlet_graph_smooth_equiv _ hDom _ _).mpr
    ((actual_physical_spin_tube_graphs _ hDom F0.value F0.jet
      ((actual_Dirichlet_graph_smooth_equiv _ hDom _ _).mp ⟨F0,rfl,rfl,hF0dom⟩) ell0 hℓ0).2.2))
  have hWM n := actual_config_Dirichlet_graph_memLp _ _ _ ((actual_Dirichlet_graph_smooth_equiv _ hDom _ _).mpr
    (actual_bosonic_spin_embedded_filler_smooth_Dirichlet (N:=N) (s:=s) Ω hΩ (A n) (hAdom n) (ell n) (hℓ n) u))
  have hWM0 := actual_config_Dirichlet_graph_memLp _ _ _ ((actual_Dirichlet_graph_smooth_equiv _ hDom _ _).mpr
    (actual_bosonic_spin_embedded_filler_smooth_Dirichlet (N:=N) (s:=s) Ω hΩ A0 hA0dom ell0 hℓ0 u))
  have hWS : Tendsto (fun n=>∫ x,‖W n x-W0 x‖^2) atTop (𝓝 0) := by
    simpa only [W,W0,←ContinuousLinearMap.map_sub,J,actual_spin_filler_norm u hu,sq_abs] using hFill.1
  have hWD i : Tendsto (fun n=>∫ x,‖DW n i x-DW0 i x‖^2) atTop (𝓝 0) := by
    simpa only [DW,DW0,←ContinuousLinearMap.map_sub,J,actual_spin_filler_norm u hu,sq_abs] using hFill.2 i
  exact ⟨actual_Hilbert_L2_add_mem_strong volume G W G0 W0 (fun n=>(hGM n).1) (fun n=>(hWM n).1)
    hGM0.1 hWM0.1 hTube.2.2.1 hWS,fun i=>actual_Hilbert_L2_add_mem_strong volume
    (fun n=>DG n i) (fun n=>DW n i) (DG0 i) (DW0 i) (fun n=>(hGM n).2 i) (fun n=>(hWM n).2 i) (hGM0.2 i)
    (hWM0.2 i) (hTube.2.2.2 i) (hWD i)⟩

#print axioms actual_bosonic_sewn_joint_positive_radius
end LiebFiniteSpinSewing
