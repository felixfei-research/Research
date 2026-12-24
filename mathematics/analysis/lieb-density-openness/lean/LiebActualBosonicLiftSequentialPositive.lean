import LiebActualBosonicLiftMap

/-! Strong convergence in actual supported Cartesian graph data.
At a positive limiting energy the single canonical map and any
chosen actual weak output jets are jointly strongly continuous. -/
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {m d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (m+2)→E)
local notation "J" => Fin (m+2)
local notation "I" => (J×Fin (d+1))
local notation "V" => ActualSpinFibre (m+1) s K
local notation "D" => ActualBosonicDensityLiftInput (m:=m) (s:=s) (K:=K)

structure ActualBosonicDensityLiftStrong {Ω : Set E} (P : ℕ→D Ω) (p : D Ω) : Prop where
  fv : Tendsto (fun n=>∫ x,‖(P n).F.value x-p.F.value x‖^2) atTop (𝓝 0)
  fj : ∀ i,Tendsto (fun n=>∫ x,‖(P n).F.jet i x-p.F.jet i x‖^2) atTop (𝓝 0)
  rv : Tendsto (fun n=>∫ x,((P n).r.f x-p.r.f x)^2) atTop (𝓝 0)
  rj : ∀ j,Tendsto (fun n=>∫ x,((P n).r.df j x-p.r.df j x)^2) atTop (𝓝 0)
  tv : Tendsto (fun n=>∫ x,((P n).t.f x-p.t.f x)^2) atTop (𝓝 0)
  tj : ∀ j,Tendsto (fun n=>∫ x,((P n).t.df j x-p.t.df j x)^2) atTop (𝓝 0)

theorem actual_bosonic_lift_input_strong_subsequence {Ω : Set E} (P : ℕ→D Ω) (p : D Ω)
    (h : ActualBosonicDensityLiftStrong P p) (f : ℕ→ℕ) (hf : Tendsto f atTop atTop) :
    ActualBosonicDensityLiftStrong (fun n=>P (f n)) p :=
  ⟨h.fv.comp hf,fun i=>(h.fj i).comp hf,h.rv.comp hf,fun j=>(h.rj j).comp hf,
    h.tv.comp hf,fun j=>(h.tj j).comp hf⟩

theorem actual_bosonic_lift_input_energy_strong {Ω : Set E} (P : ℕ→D Ω) (p : D Ω) (h : ActualBosonicDensityLiftStrong P p) :
    Tendsto (fun n=>(P n).energy) atTop (𝓝 p.energy) :=
  actual_root_slack_E_joint_continuity (fun n=>(P n).r) (fun n=>(P n).t) p.r p.t
    (fun n=>(P n).rnonneg) (fun n=>(P n).tnonneg) p.rnonneg p.tnonneg h.rv h.tv h.rj h.tj

theorem actual_bosonic_lift_input_off_diagonal_iff {Ω : Set E} (p : D Ω) :
    0<p.energy ↔ ¬(p.r.f=ᵐ[volume] p.t.f) := by
  constructor
  · intro h he
    have h0 : p.energy=0 := actual_root_slack_E_eq_zero p.r p.t he
    exact (ne_of_gt h) h0
  · intro h
    exact lt_of_le_of_ne (actual_root_slack_E_bounds p.r p.t).2.2.1
      (Ne.symm (fun h0=>h (actual_root_slack_E_zero_implies_eq p.r p.t h0)))

theorem actual_bosonic_lift_offdiag_positive_strong {Ω : Set E} (hΩ : IsOpen Ω)
    (P : ℕ→D Ω) (p : D Ω) (h : ActualBosonicDensityLiftStrong P p)
    (hE : ∀ n,0<(P n).energy) (hE0 : 0<p.energy) (u : K) (hu : ‖u‖=1) :
    Tendsto (fun n=>∫ x,‖actualBosonicLiftWave hΩ (P n) u x-actualBosonicLiftWave hΩ p u x‖^2) atTop (𝓝 0) ∧
    ∀ i,Tendsto (fun n=>∫ x,‖actualBosonicLiftJet hΩ (P n) u hu i x-actualBosonicLiftJet hΩ p u hu i x‖^2) atTop (𝓝 0) := by
  obtain ⟨⟨ε,hε,hε0,hδ0,hδn⟩,⟨e,he,he0,hen⟩,hD,hL⟩ := actual_root_positive_slack_scales_joint
    (fun n=>(P n).r) (fun n=>(P n).t) p.r p.t (fun n=>(P n).rnonneg) (fun n=>(P n).tnonneg) p.rnonneg p.tnonneg
    (fun n=>(actual_bosonic_lift_input_off_diagonal_iff (P n)).mp (hE n)) ((actual_bosonic_lift_input_off_diagonal_iff p).mp hE0)
    h.rv h.tv h.rj h.tj
  let R n := actualBosonicLiftResidual hΩ (P n) (hE n)
  let R0 := actualBosonicLiftResidual hΩ p hE0
  have hp n := actual_bosonic_lift_residual_spec hΩ (P n) (hE n)
  have hp0 := actual_bosonic_lift_residual_spec hΩ p hE0
  obtain ⟨W,W0,hW,hW0,hS,hJ⟩ := actual_bosonic_positive_joint_endpoint Ω hΩ
    (fun n=>(P n).F) p.F (fun n=>(P n).Fdom) p.Fdom
    (fun n=>(P n).r) (fun n=>(P n).t) p.r p.t (fun n=>⟨(P n).rdom,(P n).tdom⟩) ⟨p.rdom,p.tdom⟩
    (fun n=>(P n).delta) p.delta ε hε hD hδn ⟨hε0,hδ0⟩
    (fun n=>(P n).ell) p.ell e he hen he0 hL
    (fun n=>(P n).rnonneg) (fun n=>(P n).tnonneg) p.rnonneg p.tnonneg (fun n=>(P n).tmass) p.tmass
    h.rv h.tv h.rj h.tj (fun n=>(P n).density) p.density h.fv h.fj
    (fun n=>(P n).exchange) p.exchange R R0 (fun n=>(hp n).1) hp0.1 (fun n=>(hp n).2) hp0.2 u hu
  have hWave n : actualBosonicLiftWave hΩ (P n) u=
      actualBosonicSewnWave (P n).ell (he.trans_le (hen n)) (actualPhysicalHeadKeptComponent (P n).delta
        (P n).r.f (P n).t.f (P n).F.value (fun _=>0)) (R n) u := by
    unfold actualBosonicLiftWave
    rw [dif_pos (hE n)]
  have hWave0 : actualBosonicLiftWave hΩ p u=
      actualBosonicSewnWave p.ell (he.trans_le he0) (actualPhysicalHeadKeptComponent p.delta p.r.f p.t.f p.F.value (fun _=>0)) R0 u := by
    unfold actualBosonicLiftWave
    rw [dif_pos hE0]
  have hj n i : actualBosonicLiftJet hΩ (P n) u hu i=ᵐ[volume] W n i := by
    exact actual_smooth_Dirichlet_graph_witness_jet_eq _ _ _ _ _ (actual_bosonic_lift_wave_valid hΩ (P n) u hu).1 (hW n).1
      (Eventually.of_forall fun x=>congrFun (hWave n) x) i
  have hj0 i : actualBosonicLiftJet hΩ p u hu i=ᵐ[volume] W0 i :=
    actual_smooth_Dirichlet_graph_witness_jet_eq _ _ _ _ _ (actual_bosonic_lift_wave_valid hΩ p u hu).1 hW0.1
      (Eventually.of_forall fun x=>congrFun hWave0 x) i
  refine ⟨?_,?_⟩
  · simpa only [hWave,hWave0] using hS
  · intro i
    apply (hJ i).congr'
    filter_upwards [] with n
    apply integral_congr_ae
    filter_upwards [hj n i,hj0 i] with x hx hy
    rw [hx,hy]

#print axioms actual_bosonic_lift_input_strong_subsequence
#print axioms actual_bosonic_lift_input_energy_strong
#print axioms actual_bosonic_lift_input_off_diagonal_iff
#print axioms actual_bosonic_lift_offdiag_positive_strong
end LiebFiniteSpinSewing
