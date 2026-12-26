import KleinGordonRayNonlinear

open scoped ENNReal NNReal Convolution
open MeasureTheory Set Filter intervalIntegral
namespace KGActual
set_option maxHeartbeats 500000
local instance : (volume : Measure ℝ).IsNegInvariant := ⟨by
  change Measure.map (fun x : ℝ=>-x) volume=volume
  simpa using Real.map_volume_mul_left (a:=(-1:ℝ)) (by norm_num)⟩

local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩

/-- Exact nonlinear source split, with the full convergent infinite series
and justified Bochner interchange. On the continuation window the difference
is an actual linear Volterra integral with kernel formed only from known
prehistory. No truncation, Taylor approximation or assumed tail relation. -/
theorem actual_ray_nonlinear_tail_split (f g : ℝ→Wiener) (hf : BoundedIntegrable f) (hg : BoundedIntegrable g)
    (hfc : Causal f) (hgc : Causal g) (a L : ℝ) (ha : 0≤a) (hL : 1≤L)
    (h : AgreeThrough f g a) (hb : ∀ t∈Icc 0 L, ‖f t‖≤L)
    (hc : ∀ t∈Icc 0 L, ‖g t‖≤L) (c : ℕ→ℂ) (hcoef : ∀ n, ‖c n‖≤L^(n+1))
    (t : ℝ) (ht : t∈Icc a L) (ht2 : t≤2*a) :
    rayNonlinear c f t-rayNonlinear c g t =
      ∫ s in a..t,wienerConvolution ((f-g) s) (rayDerivativeKernel c g (t-s)) := by
  have ht0 : t∈Icc 0 L := ⟨ha.trans ht.1,ht.2⟩
  have hd := boundedIntegrable_sub hf hg
  have hdc := causal_sub f g hfc hgc
  have hdz : ∀ s≤a, (f-g) s=0 := by
    intro s hs
    change f s-g s=0
    rw [h s hs,sub_self]
  let μ : Measure ℝ := volume.restrict (Ioc a t)
  let F : ℕ→ℝ→Wiener := fun n s=>wienerConvolution ((f-g) s) ((c n*((n+3:ℕ):ℂ)) • rayFold g (n+2) (t-s))
  let Lim : ℝ→Wiener := fun s=>wienerConvolution ((f-g) s) (rayDerivativeKernel c g (t-s))
  have hFmeas : ∀ n, AEStronglyMeasurable (F n) μ := by
    intro n
    have hi := boundedIntegrable_smul (rayFold_boundedIntegrable g hg (n+2)) (c n*((n+3:ℕ):ℂ))
    exact (hd.1.aestronglyMeasurable.convolution_integrand_snd wienerConvolutionCLM hi.1.aestronglyMeasurable t).restrict
  have hFbound : ∀ n, ∀ᵐ s ∂μ, ‖F n s‖≤2*L*rayEnvelope L n := by
    intro n
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=a) (b:=t))] with s hs
    have hsL : s∈Icc 0 L := ⟨ha.trans hs.1.le,hs.2.trans ht.2⟩
    have htsL : t-s∈Icc 0 L := ⟨by linarith [hs.2],by linarith [hsL.1,ht.2]⟩
    have hsbd : ‖(f-g) s‖≤2*L := by
      change ‖f s-g s‖≤_
      exact (norm_sub_le _ _).trans (by linarith [hb s hsL,hc s hsL])
    exact (wienerConvolution_norm_le _ _).trans
      (mul_le_mul hsbd (rayKernel_term_bound g hg hgc c L hL hc hcoef (t-s) htsL n)
        (norm_nonneg _) (by linarith))
  have hsum : Summable (fun n=>2*L*rayEnvelope L n) := (rayEnvelope_summable L).mul_left (2*L)
  have hLim : ∀ᵐ s ∂μ, HasSum (fun n=>F n s) (Lim s) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=a) (b:=t))] with s hs
    have htsL : t-s∈Icc 0 L := ⟨by linarith [hs.2],by linarith [ha,hs.1,ht.2]⟩
    have hk := (rayKernel_summable g hg hgc c L hL hc hcoef (t-s) htsL).hasSum
    exact hk.mapL (wienerConvolutionCLM ((f-g) s))
  haveI : IsFiniteMeasure μ := by dsimp [μ];infer_instance
  have hconstant : Integrable (fun _ : ℝ => ∑' n, 2*L*rayEnvelope L n) μ := integrable_const _
  have hbSum : ∀ᵐ s ∂μ, Summable (fun n => 2*L*rayEnvelope L n) := Eventually.of_forall (fun _=>hsum)
  have hi : HasSum (fun n => ∫ s,F n s ∂μ) (∫ s,Lim s ∂μ) := by
    apply MeasureTheory.hasSum_integral_of_dominated_convergence (α:=ℝ) (G:=Wiener) (ι:=ℕ)
      (fun (n:ℕ) (_:ℝ)=>2*L*rayEnvelope L n)
    · exact hFmeas
    · exact hFbound
    · exact hbSum
    · exact hconstant
    · exact hLim
  have hterm : ∀ n, c n • rayFold f (n+3) t-c n • rayFold g (n+3) t = ∫ s, F n s ∂μ := by
    intro n
    have he := actual_rayFold_tail_difference f g a hf hg hfc hgc h (n+3) (by omega) t ht2
    change rayFold f (n+3) t-rayFold g (n+3) t =
      ((n+3:ℕ):ℂ) • rayConv (f-g) (rayFold g (n+3-1)) t at he
    rw [show n+3-1=n+2 by omega] at he
    rw [←smul_sub,he,smul_smul,←Pi.smul_apply,←rayConv_smul_right]
    rw [rayConv_interval _ _ hdc (causal_smul _ (rayFold_causal g hgc _) _) t ht0.1]
    change (∫ s in 0..t,F n s) = ∫ s in Ioc a t,F n s
    have hzero : ∫ s in 0..a,F n s=0 := by
      rw [intervalIntegral.integral_of_le ha]
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=0) (b:=a))] with s hs
      change wienerConvolution ((f-g) s) _=0
      rw [hdz s hs.2,wienerConvolution_zero_left]
    have hInt : Integrable (F n) := by
      exact boundedIntegrable_convolution_exists wienerConvolutionCLM hd
        (boundedIntegrable_smul (rayFold_boundedIntegrable g hg _) _) t
    rw [←intervalIntegral.integral_add_adjacent_intervals (hInt.intervalIntegrable (a:=0) (b:=a))
      (hInt.intervalIntegrable (a:=a) (b:=t)),hzero,zero_add,intervalIntegral.integral_of_le ht.1]
  unfold rayNonlinear
  rw [←(rayNonlinear_summable f hf hfc c L hL hb hcoef t ht0).tsum_sub
    (rayNonlinear_summable g hg hgc c L hL hc hcoef t ht0)]
  calc
    _ = ∑' n,∫ s,F n s ∂μ := tsum_congr hterm
    _ = ∫ s,Lim s ∂μ := hi.tsum_eq
    _ = _ := (intervalIntegral.integral_of_le ht.1).symm

end KGActual

#print axioms KGActual.actual_ray_nonlinear_tail_split
