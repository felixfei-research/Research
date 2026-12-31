import BaurMagneticRellichBounds
import BaurCompactNormMax
noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal
namespace BaurAnnulus
set_option maxHeartbeats 1800000

def baurRellichEps (n:ℕ):ℝ:=1/((n:ℝ)+1)

theorem baur_rellich_eps_pos (n:ℕ):0<baurRellichEps n:=by unfold baurRellichEps;positivity
theorem baur_rellich_eps_le (n:ℕ):baurRellichEps n≤1:=by
  unfold baurRellichEps
  exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])

theorem baur_rellich_eps_tendsto:Tendsto baurRellichEps atTop (𝓝 0):=by
  have H:Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop:=tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  change Tendsto (fun n:ℕ=>1/((n:ℝ)+1)) atTop (𝓝 0)
  simpa [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp H

theorem baur_mag_graph_approx_sequence (B:ℝ) (Ω:Set ℂ) (Z:ℕ→BaurPlaneAmbient)
    (hZ:∀ n,Z n∈baurMagH10 B Ω):
    ∃ f:ℕ→ℂ→ℂ,(∀ n,BaurSmoothDirichlet Ω (f n)) ∧
      ∀ n,‖baurMagGraph B (f n)-Z n‖<baurRellichEps n := by
  have H(n:ℕ):∃ g:ℂ→ℂ,BaurSmoothDirichlet Ω g ∧ ‖baurMagGraph B g-Z n‖<baurRellichEps n:=by
    obtain ⟨w,⟨g,hg,he⟩,hw⟩:=Metric.mem_closure_iff.mp (hZ n) _ (baur_rellich_eps_pos n)
    exact ⟨g,hg,by rw [he,←dist_eq_norm,dist_comm];exact hw⟩
  choose f hf hg using H
  exact ⟨f,hf,hg⟩

theorem baur_mag_graph_mass_bound (Z:BaurPlaneAmbient) (C:ℝ) (hC:‖Z‖≤C):
    baurMagMass Z≤C^2 :=
  pow_le_pow_left₀ (norm_nonneg _) ((norm_fst_le Z).trans hC) 2

theorem baur_mag_graph_energy_bound (Z:BaurPlaneAmbient) (C:ℝ) (hC:‖Z‖≤C):
    baurMagEnergy Z≤2*C^2 := by
  have H1:=pow_le_pow_left₀ (norm_nonneg Z.2.1) ((norm_fst_le Z.2).trans ((norm_snd_le Z).trans hC)) 2
  have H2:=pow_le_pow_left₀ (norm_nonneg Z.2.2) ((norm_snd_le Z.2).trans ((norm_snd_le Z).trans hC)) 2
  unfold baurMagEnergy
  linarith

theorem baur_closed_graph_seqcompact (B:ℝ) {Ω:Set ℂ} {R:ℝ} (hR:0<R)
    (hΩ:∀ z∈Ω,‖z‖<R) (Z:ℕ→BaurPlaneAmbient)
    (hZ:∀ n,Z n∈baurMagH10 B Ω) (C:ℝ) (hC:∀ n,‖Z n‖≤C):
    ∃ y:BaurPlaneL2,∃ φ:ℕ→ℕ,StrictMono φ ∧ Tendsto (fun n=>(Z (φ n)).1) atTop (𝓝 y) := by
  obtain ⟨f,hf,hErr⟩:=baur_mag_graph_approx_sequence B Ω Z hZ
  have hf2(n:ℕ):ContDiff ℝ 2 (f n):=(hf n).1.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top))
  have hc(n:ℕ):HasCompactSupport (f n):=(hf n).2.1
  have hS(n:ℕ)(z:ℂ)(hz:R≤‖z‖):f n z=0:=image_eq_zero_of_notMem_tsupport
    (fun H=>not_lt_of_ge hz (hΩ z ((hf n).2.2 H)))
  have hBnd(n:ℕ):‖baurMagGraph B (f n)‖≤C+1:=by
    have H:=norm_add_le (baurMagGraph B (f n)-Z n) (Z n)
    rw [sub_add_cancel] at H
    linarith [hErr n,baur_rellich_eps_le n,hC n]
  have hM(n:ℕ):(∫ z:ℂ,‖f n z‖^2)≤(C+1)^2:=by
    have H:=baur_mag_graph_mass_bound _ _ (hBnd n)
    unfold baurMagMass baurMagGraph at H
    rw [baur_plane_ToLp_square ((hf2 n).continuous.memLp_of_hasCompactSupport (hc n))] at H
    exact H
  let K:=4*(C+1)^2+4*(|B| *R)^2*(C+1)^2
  have hK:0≤K:=by dsimp [K];positivity
  have hE(n:ℕ):(∫ z:ℂ,‖baurPlaneD (f n) 1 z‖^2)+(∫ z:ℂ,‖baurPlaneD (f n) Complex.I z‖^2)≤K := by
    have H:=baur_magD_plain_integral_bound B R hR (hf2 n) (hc n) (hS n)
    have h1:=baur_mag_graph_energy_bound _ _ (hBnd n)
    have h2:=baur_mag_graph_mass_bound _ _ (hBnd n)
    dsimp [K]
    calc
      _≤_:=H
      _≤_:=by nlinarith [mul_le_mul_of_nonneg_left h2 (show 0≤4*(|B| *R)^2 by positivity)]
  obtain ⟨y,φ,hφ,hy⟩:=baur_rellich_complex_subsequence f hf2 hc ((C+1)^2) K R hK hR hM hE hS
  have hdist(n:ℕ):dist (baurPlaneToLp (f n)) (Z n).1<baurRellichEps n:=by
    rw [dist_eq_norm]
    exact (norm_fst_le (baurMagGraph B (f n)-Z n)).trans_lt (hErr n)
  have hlim:Tendsto (fun n=>dist (baurPlaneToLp (f (φ n))) (Z (φ n)).1) atTop (𝓝 0):=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (baur_rellich_eps_tendsto.comp hφ.tendsto_atTop)
      (fun _=>dist_nonneg) (fun n=>(hdist (φ n)).le)
  have hY:Tendsto (fun n=>dist (baurPlaneToLp (f (φ n))) y) atTop (𝓝 0):=tendsto_iff_dist_tendsto_zero.mp hy
  refine ⟨y,φ,hφ,tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have T:=hlim.add hY
  simp only [zero_add] at T
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds T (fun _=>dist_nonneg)
    (fun n=>by rw [dist_comm (baurPlaneToLp (f (φ n))) (Z (φ n)).1];exact dist_triangle _ _ _)

theorem baur_physical_form_seqcompact (B:ℝ) {Ω:Set ℂ} (hΩ:IsOpen Ω) {R:ℝ} (hR:0<R)
    (hBound:∀ z∈Ω,‖z‖<R):
    BaurSequentialCompactLinear (E:=baurFormSpace B Ω) (F:=baurPhysicalState Ω) (baurFormInclusion B hΩ.measurableSet) := by
  intro x hx
  obtain ⟨C,hC⟩:=hx
  let Z:=fun n=>baurFormClass (x n)
  have hZ(n:ℕ):Z n∈baurMagH10 B Ω:=baur_form_class_mem (x n)
  have hBnd(n:ℕ):‖Z n‖≤‖baurHilbertEquiv.toContinuousLinearMap‖*C:=
    (baurHilbertEquiv.toContinuousLinearMap.le_opNorm (x n).val).trans
      (mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _))
  obtain ⟨y,φ,hφ,hy⟩:=baur_closed_graph_seqcompact B hR hBound Z hZ _ hBnd
  have hMem: y∈baurPhysicalState Ω:=(baur_physical_state_closed Ω).mem_of_tendsto hy
    (Eventually.of_forall fun n=>(baurFormInclusion B hΩ.measurableSet (x (φ n))).property)
  refine ⟨⟨y,hMem⟩,φ,hφ,tendsto_subtype_rng.mpr ?_⟩
  exact hy

#print axioms baur_mag_graph_approx_sequence
#print axioms baur_closed_graph_seqcompact
#print axioms baur_physical_form_seqcompact
end BaurAnnulus
