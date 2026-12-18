import GinibreBulkUniformEval
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

open MeasureTheory Filter Set
open scoped SchwartzMap ENNReal InnerProductSpace ComplexConjugate Topology Real
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 1500000

theorem bulkKernel_joint_tendsto {ι : Type*} {l : Filter ι} {n : ι → ℕ} {u v s t : ι → ℝ}
    {y₀ a u₀ v₀ s₀ t₀ : ℝ} (ha : Real.sqrt 2 ≤ a) (hy : y₀^2 < 2)
    (hn : Tendsto n l atTop) (hu : Tendsto u l (𝓝 u₀)) (hv : Tendsto v l (𝓝 v₀))
    (hs : Tendsto s l (𝓝 s₀)) (ht : Tendsto t l (𝓝 t₀)) :
    Tendsto (fun i => bulkKernelFinite (n i) y₀ a (u i) (v i) (s i) (t i)) l
      (𝓝 (bulkPrintedKernel y₀ a u₀ v₀ s₀ t₀)) := by
  obtain ⟨E,hE⟩ := bulk_actual_finite_evaluations_strong y₀ u₀ v₀
  obtain ⟨F,hF⟩ := bulk_actual_finite_evaluations_strong y₀ s₀ t₀
  let B := bulkLimitInverseSymbol y₀ 2 a (by norm_num) ha
  have hIdent : (((Real.exp (-a*u₀)*Real.exp (-a*s₀) : ℝ):ℂ)*⟪E,B F⟫_ℂ) =
      bulkPrintedKernel y₀ a u₀ v₀ s₀ t₀ :=
    tendsto_nhds_unique
      (bulk_actual_Gram_kernel_strong_evaluations y₀ a u₀ v₀ s₀ t₀ ha E F hE hF)
      (bulk_actual_Gram_kernel_printed y₀ a u₀ v₀ s₀ t₀ ha hy)
  rw [← hIdent]
  let G := fun k => bulkFiniteGram (bulkN k) (bulkN_pos k) y₀ 2 (by norm_num) a
  let c := bulkPositiveBound a 2
  have hc : 0 < c := Real.exp_pos _
  have hG (k : ℕ) (f : BulkL2) : c*‖f‖^2 ≤ RCLike.re ⟪f,G k f⟫_ℂ := by
    apply bulkFiniteGram_coercive _ _ _ _ (by norm_num)
    unfold bulkN
    have hh : 0 ≤ (k:ℝ) := by positivity
    linarith
  have hL := bulkFiniteEval_joint_limit hn hu hv hE
  have hR := bulkFiniteEval_joint_limit hn hs ht hF
  have hfixed : Tendsto (fun i => Ring.inverse (G (n i)) F) l (𝓝 (B F)) :=
    (bulk_actual_gram_inverse_symbol_strong y₀ 2 a (by norm_num) ha F).comp hn
  have hzero : Tendsto (fun i => Ring.inverse (G (n i))
      (bulkFiniteEval (n i) y₀ (s i) (t i) - F)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) (fun i => bulkCoercive_inverse_bound _ _ hc (hG (n i)) _)
    simpa using ((hR.sub (tendsto_const_nhds (x := F))).norm.const_mul c⁻¹)
  have hY : Tendsto (fun i => Ring.inverse (G (n i)) (bulkFiniteEval (n i) y₀ (s i) (t i)))
      l (𝓝 (B F)) := by
    simpa [map_sub] using hzero.add hfixed
  have hI : Tendsto (fun i => (bulkN (n i))⁻¹) l (𝓝 0) := by
    unfold bulkN
    exact (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).comp hn
  have hFac {x : ι → ℝ} {x₀ : ℝ} (hx : Tendsto x l (𝓝 x₀)) :
      Tendsto (fun i => bulkFactor (n i) a (x i)) l (𝓝 (Real.exp (-a*x₀))) := by
    unfold bulkFactor
    simp_rw [show ∀ i : ι, (x i)^2/(2*bulkN (n i)) = ((x i)^2/2)*(bulkN (n i))⁻¹ by intro i; ring]
    simpa using ((hx.const_mul (-a)).sub (((hx.pow 2).div_const 2).mul hI)).rexp
  exact ((Complex.continuous_ofReal.tendsto _).comp ((hFac hu).mul (hFac hs))).mul (hL.inner hY)

theorem bulk_locallyUniform_of_joint {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    (f : ℕ → X → Y) (g : X → Y)
    (h : ∀ x, Tendsto (fun p : ℕ × X => f p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (g x))) :
    TendstoLocallyUniformly f g atTop := by
  have hpoint (x : X) : Tendsto (fun n => f n x) atTop (𝓝 (g x)) :=
    (h x).comp (tendsto_id.prodMk (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x)))
  have hg (x : X) : Tendsto g (𝓝 x) (𝓝 (g x)) := by
    refine Metric.tendsto_nhds.mpr (fun ε he => ?_)
    obtain ⟨P,hP,Q,hQ,hPQ⟩ := eventually_prod_iff.mp
      (Metric.tendsto_nhds.mp (h x) (ε/2) (by positivity))
    filter_upwards [show ∀ᶠ y in 𝓝 x, Q y from hQ] with y hy
    have hj : dist (g y) (g x) ≤ ε/2 := by
      apply le_of_tendsto ((hpoint y).dist tendsto_const_nhds)
      filter_upwards [show ∀ᶠ n in atTop, P n from hP] with n hn
      exact (hPQ hn hy).le
    linarith
  rw [tendstoLocallyUniformly_iff_filter]
  intro x
  rw [tendstoUniformlyOnFilter_iff_tendsto, tendsto_uniformity_iff_dist_tendsto_zero]
  have ht : Tendsto (fun p : ℕ × X => g p.2) (atTop ×ˢ 𝓝 x) (𝓝 (g x)) :=
    (hg x).comp tendsto_snd
  simpa only [dist_self] using ht.dist (h x)

abbrev BulkPair := (ℝ × ℝ) × (ℝ × ℝ)

theorem bulk_actual_kernel_locallyUniform (y₀ a : ℝ) (ha : Real.sqrt 2 ≤ a) (hy : y₀^2 < 2) :
    TendstoLocallyUniformly
      (fun n (p : BulkPair) => bulkKernelFinite n y₀ a p.1.1 p.1.2 p.2.1 p.2.2)
      (fun (p : BulkPair) => bulkPrintedKernel y₀ a p.1.1 p.1.2 p.2.1 p.2.2) atTop := by
  apply bulk_locallyUniform_of_joint
  intro x
  exact bulkKernel_joint_tendsto ha hy tendsto_fst
    ((continuous_fst.comp continuous_fst).continuousAt.tendsto.comp tendsto_snd)
    ((continuous_snd.comp continuous_fst).continuousAt.tendsto.comp tendsto_snd)
    ((continuous_fst.comp continuous_snd).continuousAt.tendsto.comp tendsto_snd)
    ((continuous_snd.comp continuous_snd).continuousAt.tendsto.comp tendsto_snd)

theorem bulk_actual_kernel_uniformOn_compact (y₀ a : ℝ) (ha : Real.sqrt 2 ≤ a) (hy : y₀^2 < 2)
    (K : Set BulkPair) (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun n (p : BulkPair) => bulkKernelFinite n y₀ a p.1.1 p.1.2 p.2.1 p.2.2)
      (fun (p : BulkPair) => bulkPrintedKernel y₀ a p.1.1 p.1.2 p.2.1 p.2.2) atTop K :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
      ((bulk_actual_kernel_locallyUniform y₀ a ha hy).tendstoLocallyUniformlyOn)

#print axioms bulkKernel_joint_tendsto
#print axioms bulk_actual_kernel_locallyUniform
#print axioms bulk_actual_kernel_uniformOn_compact
end
end GinibreWall
