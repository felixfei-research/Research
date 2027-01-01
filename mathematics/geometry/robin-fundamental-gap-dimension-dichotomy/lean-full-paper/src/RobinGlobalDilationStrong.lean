import RobinGlobalDilationLp
import RobinDilationAllL2
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology
namespace RobinFull
variable {dim : ℕ}
set_option maxHeartbeats 1000000
theorem global_dilation_bounded_strong (c : Point dim) {s : ℕ→ℝ}
    (hs : ∀ n,0<s n) (h1 : ∀ n,1≤s n) (hS : Tendsto s atTop (𝓝 1))
    (f : BoundedContinuousFunction (Point dim) ℝ) (hf : MemLp f 2 volume) :
    Tendsto (fun n=>globalDilationLp c (s n) (hs n) (hf.toLp f)) atTop (𝓝 (hf.toLp f)) := by
  let U (n : ℕ):=fun z=>f (dilation c (s n) z)
  have hP (n : ℕ) : MemLp (U n) 2 volume:=global_dilation_memLp hf c (hs n)
  have hL : ∀ᵐ z : Point dim ∂volume,Tendsto (fun n=>U n z) atTop (𝓝 (f z)) := by
    filter_upwards with z
    have H : Tendsto (fun n=>dilation c (s n) z) atTop (𝓝 z) := by
      simpa [dilation] using ((tendsto_const_nhds (x:=c)).add (hS.smul_const (z-c)))
    exact f.continuous.continuousAt.tendsto.comp H
  have hE (n : ℕ) : (hP n).toLp (U n)=globalDilationLp c (s n) (hs n) (hf.toLp f) := by
    apply Lp.ext
    exact ((hP n).coeFn_toLp).trans (((global_dilation_qmp c (s n) (hs n)).ae_eq_comp hf.coeFn_toLp).symm.trans
      (global_dilation_ae c (s n) (hs n) (hf.toLp f)).symm)
  have hBound (n : ℕ) : ‖(hP n).toLp (U n)‖≤‖hf.toLp f‖ := by
    rw [hE]
    exact global_dilation_contract c (s n) (hs n) (h1 n) _
  have H:=SharpSteklov.steklov_L2_ae_contract_strong volume f U hf hP hL hBound
  exact H.congr' (Eventually.of_forall hE)
theorem global_dilation_strong (c : Point dim) {s : ℕ→ℝ}
    (hs : ∀ n,0<s n) (h1 : ∀ n,1≤s n) (hS : Tendsto s atTop (𝓝 1))
    (u : Lp ℝ 2 (volume:Measure (Point dim))) :
    Tendsto (fun n=>globalDilationLp c (s n) (hs n) u) atTop (𝓝 u) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let δ:=ε/4
  have hδ : 0<δ:=by dsimp [δ]; positivity
  obtain ⟨f,hf,hfm⟩ := (Lp.memLp u).exists_boundedContinuous_eLpNorm_sub_le
    (by norm_num : (2:ℝ≥0∞)≠⊤) (show ENNReal.ofReal δ ≠ 0 from ENNReal.ofReal_ne_zero_iff.mpr hδ)
  let v:=hfm.toLp (f : Point dim→ℝ)
  have hUV : ‖u-v‖≤δ := by
    rw [show u=(Lp.memLp u).toLp u from (Lp.toLp_coeFn u _).symm,←MemLp.toLp_sub,Lp.norm_toLp]
    simpa [ENNReal.toReal_ofReal hδ.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hf
  have hV:=global_dilation_bounded_strong c hs h1 hS f hfm
  obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp hV (ε/2) (by positivity)
  refine ⟨N,fun n hn=>?_⟩
  let T:=globalDilationLp c (s n) (hs n)
  have hT : ‖T u-T v‖≤δ := by
    rw [←global_dilation_sub]
    exact (global_dilation_contract c (s n) (hs n) (h1 n) _).trans hUV
  have hV' : ‖T v-v‖<ε/2:=by have H:=hN n hn; rwa [dist_eq_norm] at H
  change dist (T u) u<ε
  rw [dist_eq_norm]
  have H:=norm_sub_le_norm_sub_add_norm_sub (T u) (T v) u
  have H':=norm_sub_le_norm_sub_add_norm_sub (T v) v u
  rw [norm_sub_rev v u] at H'
  dsimp [δ] at hT hUV
  linarith
#print axioms global_dilation_bounded_strong
#print axioms global_dilation_strong
end RobinFull
