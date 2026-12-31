import LLLLandauMean
import Mathlib.Topology.Sequences
namespace LLLCharge
noncomputable section
open MeasureTheory Complex Set Filter
open scoped Topology
set_option maxHeartbeats 800000

theorem landau_kernel_approximants {L : ℝ} {z : LandauAmbient L} (hz : z∈landauH1 L) :
    ∃ f : ℕ → ℝ × ℝ → ℂ, (∀ n, ContDiff ℝ 2 (f n) ∧ landauTwisted L (f n)) ∧
      Tendsto (fun n=>landauGraph L (f n)) atTop (𝓝 z) := by
  obtain ⟨u,hu,hU⟩ := mem_closure_iff_seq_limit.mp hz
  choose f hf ht hEq using hu
  exact ⟨f,fun n=>⟨hf n,ht n⟩,by simpa only [hEq] using hU⟩

theorem landau_first_cont {L : ℝ} : Continuous (landauGraphFirst (L:=L)) :=
  (continuous_fst.comp continuous_snd).sub (continuous_const.smul (continuous_snd.comp continuous_snd))

theorem landau_kernel_weighted_uniform {L a : ℝ} (hL : 0<L) (hd : a*L=2*Real.pi)
    {z : LandauAmbient L} (hzero : landauGraphFirst z=0)
    {f : ℕ → ℝ × ℝ → ℂ} (hf : ∀ n, ContDiff ℝ 2 (f n) ∧ landauTwisted L (f n))
    (hconv : Tendsto (fun n=>landauGraph L (f n)) atTop (𝓝 z)) (k : ℤ) :
    ∀ ε>0, ∀ᶠ n in atTop, ∀ x∈Icc 0 L,
      ‖landauWeightedCoeff L a k (f n) x-landauWeightedMean a k z.1‖<ε := by
  obtain ⟨C,hC,hb⟩ := landau_IF_bound a L k
  let K : ℝ := C*Real.sqrt ((landauSquareMeasure L) univ).toReal
  have hC1 : Tendsto (fun n=>landauWeightedMean a k (landauToLp L (f n))) atTop
      (𝓝 (landauWeightedMean a k z.1)) :=
    (landau_weighted_mean_cont a k).continuousAt.tendsto.comp (continuous_fst.continuousAt.tendsto.comp hconv)
  have hC2 : Tendsto (fun n=>‖landauGraphFirst (landauGraph L (f n))‖) atTop (𝓝 0) := by
    simpa only [hzero,norm_zero] using continuous_norm.continuousAt.tendsto.comp (landau_first_cont.continuousAt.tendsto.comp hconv)
  have hC3 : Tendsto (fun n=>K*‖landauGraphFirst (landauGraph L (f n))‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hC2
  intro ε hε
  have E₁ := (Metric.tendsto_nhds.mp hC1) (ε/2) (by positivity)
  have E₂ := (Metric.tendsto_nhds.mp hC3) (ε/2) (by positivity)
  filter_upwards [E₁,E₂] with n hn₁ hn₂ x hx
  rw [dist_eq_norm] at hn₁ hn₂
  simp only [sub_zero,Real.norm_eq_abs] at hn₂
  have H := landau_weighted_mean_error (hf n).1 hL hd (hf n).2 k hx
  have I := landau_weighted_residual_L1 (hf n).1 L a k hC hb
  have J := landau_residual_L1_graph (hf n).1 L
  have A : ‖landauWeightedCoeff L a k (f n) x-landauWeightedMean a k (landauToLp L (f n))‖ ≤
      K*‖landauGraphFirst (landauGraph L (f n))‖ := by
    refine H.trans (I.trans ?_)
    have hh := mul_le_mul_of_nonneg_left J hC
    simpa [K,mul_assoc,mul_comm,mul_left_comm] using hh
  have B : K*‖landauGraphFirst (landauGraph L (f n))‖<ε/2 :=
    (le_abs_self _).trans_lt hn₂
  have T := norm_sub_le_norm_sub_add_norm_sub (landauWeightedCoeff L a k (f n) x)
    (landauWeightedMean a k (landauToLp L (f n))) (landauWeightedMean a k z.1)
  exact T.trans_lt (by linarith)

theorem landau_weighted_twist {L a : ℝ} {M : ℕ} (hgrid : (M:ℝ)*a=L)
    {f : ℝ × ℝ → ℂ} (ht : landauTwisted L f) (k : ℤ) :
    landauWeightedCoeff L a k f L=landauWeightedCoeff L a (k-(M:ℤ)) f 0 := by
  have E := landau_coeff_twist ht hgrid k 0
  simp only [zero_add] at E
  unfold landauWeightedCoeff
  rw [E]
  congr 2
  unfold landauIF
  congr 1
  push_cast
  rw [← hgrid]
  ring

theorem landau_kernel_mean_periodic {L a : ℝ} {M : ℕ}
    (hL : 0<L) (hd : a*L=2*Real.pi) (hgrid : (M:ℝ)*a=L)
    {z : LandauAmbient L} (hz : z∈landauH1 L) (hzero : landauGraphFirst z=0)
    (k : ℤ) :
    landauWeightedMean a k z.1=landauWeightedMean a (k-(M:ℤ)) z.1 := by
  obtain ⟨f,hf,hconv⟩ := landau_kernel_approximants hz
  have A : Tendsto (fun n => landauWeightedCoeff L a k (f n) L) atTop (𝓝 (landauWeightedMean a k z.1)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [landau_kernel_weighted_uniform hL hd hzero hf hconv k ε hε] with n hn
    simpa only [dist_eq_norm] using hn L ⟨hL.le,le_rfl⟩
  have B : Tendsto (fun n => landauWeightedCoeff L a k (f n) L) atTop
      (𝓝 (landauWeightedMean a (k-(M:ℤ)) z.1)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [landau_kernel_weighted_uniform hL hd hzero hf hconv (k-(M:ℤ)) ε hε] with n hn
    rw [landau_weighted_twist hgrid (hf n).2]
    simpa only [dist_eq_norm] using hn 0 ⟨le_rfl,hL.le⟩
  exact tendsto_nhds_unique A B

#print axioms landau_kernel_weighted_uniform
#print axioms landau_kernel_mean_periodic
end
end LLLCharge
