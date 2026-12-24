import LiebActualLiftFullSequential

/-! The total canonical lift is a.e. independent of input graph
representatives and every residual/Dirichlet witness. Constant
sequences of equal physical value classes have identical true weak
jets; the just-proved full sequential limit forces equality of the
actual output value and every weak jet, even across proof choices. -/
set_option maxHeartbeats 2100000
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
local notation "D" => ActualDensityLiftInput (m:=m) (s:=s) (K:=K)

theorem actual_Hilbert_L2_zero_ae_eq {Y H : Type*} [MeasurableSpace Y] [NormedAddCommGroup H]
    (μ : Measure Y) (v w : Y→H) (hv : MemLp v 2 μ) (hw : MemLp w 2 μ)
    (h : (∫ x,‖v x-w x‖^2 ∂μ)=0) : v=ᵐ[μ] w := by
  have hI := (memLp_two_iff_integrable_sq_norm (hv.sub hw).aestronglyMeasurable).mp (hv.sub hw)
  have hz := (integral_eq_zero_iff_of_nonneg (fun x=>sq_nonneg ‖v x-w x‖) hI).mp h
  filter_upwards [hz] with x hx
  exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero hx))

theorem actual_lift_input_same_class_constant_strong {Ω : Set E} (p q : D Ω)
    (hv : p.F.value=ᵐ[volume] q.F.value) (hr : p.r.f=ᵐ[volume] q.r.f) (ht : p.t.f=ᵐ[volume] q.t.f) :
    ActualDensityLiftStrong (fun _=>p) q := by
  have hF : (∫ x,‖p.F.value x-q.F.value x‖^2)=0 := integral_eq_zero_of_ae (hv.mono fun x hx=>by simp [hx])
  have hJ i : (∫ x,‖p.F.jet i x-q.F.jet i x‖^2)=0 :=
    integral_eq_zero_of_ae ((actual_config_graph_value_determines_jet p.F q.F hv i).mono fun x hx=>by simp [hx])
  have hR : (∫ x,(p.r.f x-q.r.f x)^2)=0 := integral_eq_zero_of_ae (hr.mono fun x hx=>by simp [hx])
  have hT : (∫ x,(p.t.f x-q.t.f x)^2)=0 := integral_eq_zero_of_ae (ht.mono fun x hx=>by simp [hx])
  have hRJ j : (∫ x,(p.r.df j x-q.r.df j x)^2)=0 := integral_eq_zero_of_ae (by
    filter_upwards [hr,actual_root_equality_jet_locality p.r q.r j] with x hx hy
    simp [hy hx])
  have hTJ j : (∫ x,(p.t.df j x-q.t.df j x)^2)=0 := integral_eq_zero_of_ae (by
    filter_upwards [ht,actual_root_equality_jet_locality p.t q.t j] with x hx hy
    simp [hy hx])
  exact ⟨by simpa only [hF] using (tendsto_const_nhds (x:=(0:ℝ))),fun i=>by simpa only [hJ i] using (tendsto_const_nhds (x:=(0:ℝ))),
    by simpa only [hR] using (tendsto_const_nhds (x:=(0:ℝ))),fun j=>by simpa only [hRJ j] using (tendsto_const_nhds (x:=(0:ℝ))),
    by simpa only [hT] using (tendsto_const_nhds (x:=(0:ℝ))),fun j=>by simpa only [hTJ j] using (tendsto_const_nhds (x:=(0:ℝ)))⟩

theorem actual_canonical_lift_input_class_invariant {Ω : Set E} (hΩ : IsOpen Ω) (p q : D Ω)
    (hv : p.F.value=ᵐ[volume] q.F.value) (hr : p.r.f=ᵐ[volume] q.r.f) (ht : p.t.f=ᵐ[volume] q.t.f)
    (u : K) (hu : ‖u‖=1) :
    actualCanonicalLiftWave hΩ p u=ᵐ[volume] actualCanonicalLiftWave hΩ q u ∧
    ∀ i,actualCanonicalLiftJet hΩ p u hu i=ᵐ[volume] actualCanonicalLiftJet hΩ q u hu i := by
  have h := actual_canonical_lift_full_sequential_strong hΩ (fun _=>p) q (actual_lift_input_same_class_constant_strong p q hv hr ht) u hu
  let T := actualCanonicalLiftWave hΩ p u
  let T' := actualCanonicalLiftWave hΩ q u
  have hZ : (∫ x,‖T x-T' x‖^2)=0 := tendsto_nhds_unique (tendsto_const_nhds (x:=∫ x,‖T x-T' x‖^2)) h.1
  have hp := (actual_lift_wave_valid hΩ p u hu).1
  have hq := (actual_lift_wave_valid hΩ q u hu).1
  have hDom := actual_physical_product_domain_open (N:=m+1) Ω hΩ
  have hM := actual_config_Dirichlet_graph_memLp _ _ _ ((actual_Dirichlet_graph_smooth_equiv _ hDom _ _).mpr hp)
  have hM' := actual_config_Dirichlet_graph_memLp _ _ _ ((actual_Dirichlet_graph_smooth_equiv _ hDom _ _).mpr hq)
  have he := actual_Hilbert_L2_zero_ae_eq volume T T' hM.1 hM'.1 hZ
  exact ⟨he,fun i=>actual_smooth_Dirichlet_graph_witness_jet_eq _ _ _ _ _ hp hq he i⟩

#print axioms actual_Hilbert_L2_zero_ae_eq
#print axioms actual_lift_input_same_class_constant_strong
#print axioms actual_canonical_lift_input_class_invariant
end LiebFiniteSpinSewing
