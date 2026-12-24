import LiebActualBosonicLiftSequentialPositive

/-! The very same canonical input map tends strongly to the original
physical wave on the diagonal from off-diagonal inputs; on the
diagonal it is exactly the original wave and the same weak jet class. -/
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

theorem actual_bosonic_lift_diagonal_jet {Ω : Set E} (hΩ : IsOpen Ω) (p : D Ω) (u : K) (hu : ‖u‖=1)
    (h : p.r.f=ᵐ[volume] p.t.f) (i:I) :
    actualBosonicLiftJet hΩ p u hu i=ᵐ[volume] p.F.jet i := by
  have h0 : ActualConfigSmoothDirichletGraph (actualPhysicalProductDomain (m+1) Ω) p.F.value p.F.jet :=
    (actual_Dirichlet_graph_smooth_equiv _ (actual_physical_product_domain_open Ω hΩ) _ _).mp ⟨p.F,rfl,rfl,p.Fdom⟩
  exact actual_smooth_Dirichlet_graph_witness_jet_eq _ _ _ _ _ (actual_bosonic_lift_wave_valid hΩ p u hu).1 h0
    (Eventually.of_forall fun x=>congrFun (actual_bosonic_lift_wave_diagonal hΩ p u h) x) i

theorem actual_bosonic_lift_offdiag_to_diagonal_strong (hD : 2<(m+1)*(d+1)) {Ω : Set E} (hΩ : IsOpen Ω)
    (P : ℕ→D Ω) (p : D Ω) (h : ActualBosonicDensityLiftStrong P p)
    (hE : ∀ n,0<(P n).energy) (hE0 : p.r.f=ᵐ[volume] p.t.f) (u : K) (hu : ‖u‖=1) :
    Tendsto (fun n=>∫ x,‖actualBosonicLiftWave hΩ (P n) u x-actualBosonicLiftWave hΩ p u x‖^2) atTop (𝓝 0) ∧
    ∀ i,Tendsto (fun n=>∫ x,‖actualBosonicLiftJet hΩ (P n) u hu i x-actualBosonicLiftJet hΩ p u hu i x‖^2) atTop (𝓝 0) := by
  have hTv : Tendsto (fun n=>∫ x,((P n).t.f x-p.r.f x)^2) atTop (𝓝 0) := by
    apply h.tv.congr'
    filter_upwards [] with n
    apply integral_congr_ae
    filter_upwards [hE0] with x hx
    rw [hx]
  have hTj j : Tendsto (fun n=>∫ x,((P n).t.df j x-p.r.df j x)^2) atTop (𝓝 0) := by
    apply (h.tj j).congr'
    filter_upwards [] with n
    apply integral_congr_ae
    filter_upwards [hE0,actual_root_equality_jet_locality p.r p.t j] with x hx hy
    rw [hy hx]
  let A n := actualBosonicLiftResidual hΩ (P n) (hE n)
  have ha n := actual_bosonic_lift_residual_spec hΩ (P n) (hE n)
  have hOff n := (actual_bosonic_lift_input_off_diagonal_iff (P n)).mp (hE n)
  obtain ⟨W,hW,hAlt,hS,hJ⟩ := actual_bosonic_diagonal_endpoint hD Ω hΩ
    (fun n=>(P n).F) p.F (fun n=>(P n).Fdom) p.Fdom
    (fun n=>(P n).r) (fun n=>(P n).t) p.r (fun n=>⟨(P n).rdom,(P n).tdom⟩) hOff
    (fun n=>(P n).rnonneg) (fun n=>(P n).tnonneg) p.rnonneg
    (fun n=>(P n).rmass) (fun n=>(P n).tmass) h.rv hTv h.rj hTj
    (fun n=>(P n).density) p.density h.fv h.fj (fun n=>(P n).exchange) p.exchange
    A (fun n=>(ha n).1) (fun n=>(ha n).2) u hu
  have he n : actualBosonicLiftWave hΩ (P n) u=
      actualBosonicSewnWave (P n).ell (actual_bosonic_lift_input_positive_params (P n) (hE n)).2.2
        (actualPhysicalHeadKeptComponent (P n).delta (P n).r.f (P n).t.f (P n).F.value (fun _=>0)) (A n) u := by
    unfold actualBosonicLiftWave
    rw [dif_pos (hE n)]
  have hJet n i : actualBosonicLiftJet hΩ (P n) u hu i=ᵐ[volume] W n i :=
    actual_smooth_Dirichlet_graph_witness_jet_eq _ _ _ _ _ (actual_bosonic_lift_wave_valid hΩ (P n) u hu).1 (hW n).1
      (Eventually.of_forall fun x=>congrFun (he n) x) i
  refine ⟨?_,?_⟩
  · rw [actual_bosonic_lift_wave_diagonal hΩ p u hE0]
    simpa only [he] using hS
  · intro i
    apply (hJ i).congr'
    filter_upwards [] with n
    apply integral_congr_ae
    filter_upwards [hJet n i,actual_bosonic_lift_diagonal_jet hΩ p u hu hE0 i] with x hx hy
    rw [hx,hy]

theorem actual_bosonic_lift_diagonal_sequence_strong {Ω : Set E} (hΩ : IsOpen Ω)
    (P : ℕ→D Ω) (p : D Ω) (h : ActualBosonicDensityLiftStrong P p)
    (hE : ∀ n,(P n).r.f=ᵐ[volume] (P n).t.f) (hE0 : p.r.f=ᵐ[volume] p.t.f) (u : K) (hu : ‖u‖=1) :
    Tendsto (fun n=>∫ x,‖actualBosonicLiftWave hΩ (P n) u x-actualBosonicLiftWave hΩ p u x‖^2) atTop (𝓝 0) ∧
    ∀ i,Tendsto (fun n=>∫ x,‖actualBosonicLiftJet hΩ (P n) u hu i x-actualBosonicLiftJet hΩ p u hu i x‖^2) atTop (𝓝 0) := by
  refine ⟨?_,?_⟩
  · simp only [actual_bosonic_lift_wave_diagonal hΩ (P _) u (hE _),actual_bosonic_lift_wave_diagonal hΩ p u hE0]
    exact h.fv
  · intro i
    apply (h.fj i).congr'
    filter_upwards [] with n
    apply integral_congr_ae
    filter_upwards [actual_bosonic_lift_diagonal_jet hΩ (P n) u hu (hE n) i,
      actual_bosonic_lift_diagonal_jet hΩ p u hu hE0 i] with x hx hy
    rw [hx,hy]
#print axioms actual_bosonic_lift_diagonal_jet
#print axioms actual_bosonic_lift_offdiag_to_diagonal_strong
#print axioms actual_bosonic_lift_diagonal_sequence_strong
end LiebFiniteSpinSewing
