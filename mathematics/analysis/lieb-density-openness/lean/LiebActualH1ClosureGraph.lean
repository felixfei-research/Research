import LiebActualH1SmoothCore

/-! Exact bridge between the usual H¹ graph closure of the standard
smooth test core and the supported Cartesian approximation graph
used in the sewing proof. No unproved density theorem or domain
regularity is invoked: both sides use genuine zero-extension tests. -/
set_option maxHeartbeats 2200000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators ContDiff
namespace LiebFiniteSpinSewing
variable {N d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "X" => (Fin (N+1)→Fin (d+1)→ℝ)
local notation "I" => (Fin (N+1)×Fin (d+1))
local notation "Z" => ActualH1Ambient N d H

theorem actual_toLp_squared_integral_from_strong
    {Y G : Type*} [MeasurableSpace Y] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (μ : Measure Y) (f : ℕ→Y→G) (g : Y→G) (hf : ∀ n,MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun n=>(hf n).toLp (f n)) atTop (𝓝 (hg.toLp g))) :
    Tendsto (fun n=>∫ x,‖f n x-g x‖^2 ∂μ) atTop (𝓝 0) := by
  have ht := (h.sub (tendsto_const_nhds (x:=hg.toLp g))).norm.pow 2
  simpa only [sub_self,norm_zero,zero_pow (by decide : 2≠0),actual_toLp_squared_difference] using ht

def ActualPhysicalConfigApprox.ambient (F : ActualPhysicalConfigApprox N d H) : Z :=
  (F.valueMem.toLp F.value,fun i=>(F.jetMem i).toLp (F.jet i))

theorem actual_H1_zero_state_graph (Ω : Set X) (z : Z)
    (hz : z∈actualH1ZeroSet (H:=H) Ω) :
    ∃ F : ActualPhysicalConfigApprox N d H, F.value=(fun x=>z.1 x) ∧
      F.jet=(fun i x=>z.2 i x) ∧ ActualConfigDirichletSupported Ω F ∧
      (∀ n,ContDiff ℝ ∞ (F.approx n)) ∧ ∀ n i,ContDiff ℝ ∞ (F.approxJet n i) := by
  obtain ⟨q,hq,hT⟩ := mem_closure_iff_seq_limit.mp hz
  choose f hf using hq
  have hT' : Tendsto (fun n=>(f n : ActualH1SmoothTest (H:=H) Ω).ambient) atTop (𝓝 z) := by
    simpa only [hf] using hT
  have hV : Tendsto (fun n=>(actual_H1_test_memLp (f n)).1.toLp (f n).value) atTop (𝓝 z.1) :=
    (continuous_fst.tendsto z).comp hT'
  have hD i : Tendsto (fun n=>((actual_H1_test_memLp (f n)).2 i).toLp ((f n).jet i)) atTop (𝓝 (z.2 i)) :=
    (((continuous_apply i).comp continuous_snd).tendsto z).comp hT'
  have hVs := actual_toLp_squared_integral_from_strong volume (fun n=>(f n).value) (fun x=>z.1 x)
    (fun n=>(actual_H1_test_memLp (f n)).1) (Lp.memLp z.1) (by simpa only [Lp.toLp_coeFn] using hV)
  have hDs i := actual_toLp_squared_integral_from_strong volume (fun n=>(f n).jet i) (fun x=>z.2 i x)
    (fun n=>(actual_H1_test_memLp (f n)).2 i) (Lp.memLp (z.2 i)) (by simpa only [Lp.toLp_coeFn] using hD i)
  let F : ActualPhysicalConfigApprox N d H :=
    { value:=fun x=>z.1 x
      jet:=fun i x=>z.2 i x
      valueMem:=Lp.memLp z.1
      jetMem:=fun i=>Lp.memLp (z.2 i)
      approx:=fun n=>(f n).value
      approxJet:=fun n i=>(f n).jet i
      approxContinuous:=fun n=>(f n).smooth.continuous
      approxJetContinuous:=fun n i=>(actual_H1_test_jet_smooth (f n) i).continuous
      approxCompact:=fun n=>(f n).compact
      approxJetCompact:=fun n i=>(f n).compact.fderiv_apply ℝ (actualParticleCoordinateDirection i.1 i.2)
      approxDerivative:=fun n i Y z t=>actual_H1_test_cartesian_derivative (f n) i Y z t
      approxStrong:=hVs
      approxJetStrong:=hDs }
  refine ⟨F,rfl,rfl,?_,fun n=>(f n).smooth,fun n i=>actual_H1_test_jet_smooth (f n) i⟩
  intro n
  exact ⟨tsupport (f n).value,(f n).compact.isCompact,(f n).supported,
    fun x hx=>actual_H1_test_common_support (f n) x hx⟩

theorem actual_smooth_graph_ambient_in_H1_zero (Ω : Set X) (F : ActualPhysicalConfigApprox N d H)
    (hF : ActualConfigDirichletSupported Ω F) (hA : ∀ n,ContDiff ℝ ∞ (F.approx n)) :
    F.ambient∈actualH1ZeroSet (H:=H) Ω := by
  have hs n : tsupport (F.approx n)⊆Ω := by
    obtain ⟨K,hK,hKΩ,hSupp⟩ := hF n
    apply (closure_minimal (s:=Function.support (F.approx n)) ?_ hK.isClosed).trans hKΩ
    intro x hx
    exact by by_contra h; exact hx ((hSupp x h).1)
  let f n : ActualH1SmoothTest (H:=H) Ω := ⟨F.approx n,hA n,F.approxCompact n,hs n⟩
  have he n i : (f n).jet i=F.approxJet n i := by
    funext x
    exact (actual_H1_smooth_graph_jet_identification (F.approx n) (F.approxJet n) (hA n) (F.approxDerivative n) i x).symm
  have hV := actual_toLp_strong_from_squared_integral volume F.approx F.value
    (fun n=>(actual_H1_test_memLp (f n)).1) F.valueMem F.approxStrong
  have hJ i : Tendsto (fun n=>((actual_H1_test_memLp (f n)).2 i).toLp ((f n).jet i)) atTop (𝓝 ((F.jetMem i).toLp (F.jet i))) :=
    actual_toLp_strong_from_squared_integral volume (fun n=>(f n).jet i) (F.jet i)
      (fun n=>(actual_H1_test_memLp (f n)).2 i) (F.jetMem i) (by simpa only [he] using F.approxJetStrong i)
  apply mem_closure_iff_seq_limit.mpr
  exact ⟨fun n=>(f n).ambient,fun n=>⟨f n,rfl⟩,hV.prodMk_nhds (tendsto_pi_nhds.mpr hJ)⟩

theorem actual_H1_zero_iff_smooth_dirichlet_graph (Ω : Set X) (z:Z) :
    z∈actualH1ZeroSet (H:=H) Ω ↔
      ActualConfigSmoothDirichletGraph Ω (fun x=>z.1 x) (fun i x=>z.2 i x) := by
  constructor
  · exact actual_H1_zero_state_graph Ω z
  · rintro ⟨F,hv,hw,hF,hA,_⟩
    have h := actual_smooth_graph_ambient_in_H1_zero Ω F hF hA
    have he : F.ambient=z := by
      apply Prod.ext
      · unfold ActualPhysicalConfigApprox.ambient
        change F.valueMem.toLp F.value=z.1
        apply Lp.ext
        filter_upwards [F.valueMem.coeFn_toLp] with x hx
        rw [hx,hv]
      · funext i
        unfold ActualPhysicalConfigApprox.ambient
        change (F.jetMem i).toLp (F.jet i)=z.2 i
        apply Lp.ext
        filter_upwards [(F.jetMem i).coeFn_toLp] with x hx
        rw [hx,hw]
    rwa [he] at h

theorem actual_supported_graph_ambient_in_H1_zero (Ω : Set X) (hΩ : IsOpen Ω)
    (F : ActualPhysicalConfigApprox N d H) (hF : ActualConfigDirichletSupported Ω F) :
    F.ambient∈actualH1ZeroSet (H:=H) Ω := by
  obtain ⟨G,hv,hw,hG,hA,_⟩ := (actual_Dirichlet_graph_smooth_equiv Ω hΩ _ _).mp ⟨F,rfl,rfl,hF⟩
  have he : G.ambient=F.ambient := by
    apply Prod.ext
    · unfold ActualPhysicalConfigApprox.ambient
      change G.valueMem.toLp G.value=F.valueMem.toLp F.value
      apply Lp.ext
      filter_upwards [G.valueMem.coeFn_toLp,F.valueMem.coeFn_toLp] with x hx hy
      rw [hx,hy,hv]
    · funext i
      unfold ActualPhysicalConfigApprox.ambient
      change (G.jetMem i).toLp (G.jet i)=(F.jetMem i).toLp (F.jet i)
      apply Lp.ext
      filter_upwards [(G.jetMem i).coeFn_toLp,(F.jetMem i).coeFn_toLp] with x hx hy
      rw [hx,hy,hw]
  rw [←he]
  exact actual_smooth_graph_ambient_in_H1_zero Ω G hG hA

#print axioms actual_toLp_squared_integral_from_strong
#print axioms actual_H1_zero_state_graph
#print axioms actual_smooth_graph_ambient_in_H1_zero
#print axioms actual_H1_zero_iff_smooth_dirichlet_graph
#print axioms actual_supported_graph_ambient_in_H1_zero
end LiebFiniteSpinSewing
