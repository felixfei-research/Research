import LiebActualExpandingSmoothCutoff

/-! Genuine distributional Hilbert H¹ implies strong compact-smooth
approximation on the whole Euclidean configuration space. Normalize
the mollifier with radius 1/(n+1) and then multiply by the actual
expanding plateau at radius n+1. All Cartesian derivative fields
converge strongly by the actual bounded multiplier estimates. -/
set_option maxHeartbeats 3500000
noncomputable section
open MeasureTheory Filter Set Topology Metric ContinuousLinearMap Function
open scoped ENNReal ContDiff Convolution Pointwise RealInnerProductSpace
namespace LiebFiniteSpinSewing
variable {N d:ℕ} {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))

theorem actual_whole_space_weak_to_strong (v:X→H) (w:I→X→H)
    (hv:MemLp v 2) (hw:∀ i,MemLp (w i) 2) (hWeak:ActualDistributionalConfigurationPair v w) :
    ActualConfigSmoothDirichletGraph (Set.univ:Set X) v w := by
  let R (n:ℕ):ℝ:=n+1
  let r n:=(R n)⁻¹
  have hR n:0<R n:=by unfold R;positivity
  have hr n:0<r n:=inv_pos.mpr (hR n)
  have hT:Tendsto r atTop (𝓝 0):=by
    simpa only [r,R,←one_div] using tendsto_one_div_add_atTop_nhds_zero_nat
  have hrB n:r n≤1:=inv_le_one_of_one_le₀ (by unfold R; exact le_add_of_nonneg_left (Nat.cast_nonneg n))
  let G n:=actualMollify (r n) (hr n) v
  let J n i:=actualMollify (r n) (hr n) (w i)
  let η n:=actualSpatialCutoff (N:=N) (d:=d) (R n)
  let Dη n (i:I):=actualSpatialCutoffJet (R n) i
  let V n x:=η n x • G n x
  let W n (i:I) (x:X):=η n x • J n i x+Dη n i x • G n x
  have hG n:ContDiff ℝ ∞ (G n):=actual_mollify_arbitrary_smooth v hv (r n) (hr n)
  have hJ n i:ContDiff ℝ ∞ (J n i):=actual_mollify_arbitrary_smooth (w i) (hw i) (r n) (hr n)
  have hη n:ContDiff ℝ ∞ (η n):=actual_spatial_cutoff_smooth (R n)
  have hDη n i x:Dη n i x=fderiv ℝ (η n) x (actualParticleCoordinateDirection i.1 i.2):=
    actual_H1_smooth_graph_jet_identification (η n) (Dη n) (hη n) (actual_spatial_cutoff_jet (R n)) i x
  have hDηs n i:ContDiff ℝ ∞ (Dη n i):=by
    have he:Dη n i=(fun x=>fderiv ℝ (η n) x (actualParticleCoordinateDirection i.1 i.2)):=funext (hDη n i)
    rw [he]
    exact ((hη n).contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hVs n:ContDiff ℝ ∞ (V n):=(hη n).smul (hG n)
  have hWs n i:ContDiff ℝ ∞ (W n i):=((hη n).smul (hJ n i)).add ((hDηs n i).smul (hG n))
  have hηC n:HasCompactSupport (η n):=actual_spatial_cutoff_compact (R n) (hR n)
  have hDηC n i:HasCompactSupport (Dη n i):=by
    rw [show Dη n i=(fun x=>fderiv ℝ (η n) x (actualParticleCoordinateDirection i.1 i.2)) from funext (hDη n i)]
    exact (hηC n).fderiv_apply ℝ (actualParticleCoordinateDirection i.1 i.2)
  have hVC n:HasCompactSupport (V n):=(hηC n).smul_right
  have hWC n i:HasCompactSupport (W n i):=((hηC n).smul_right).add ((hDηC n i).smul_right)
  have hDer n (i:I) Y z t:HasDerivAt (fun t=>V n (i.1.insertNth (i.2.insertNth t z) Y))
      (W n i (i.1.insertNth (i.2.insertNth t z) Y)) t := by
    have hg:HasDerivAt (fun t=>G n (i.1.insertNth (i.2.insertNth t z) Y))
        (J n i (i.1.insertNth (i.2.insertNth t z) Y)) t := by
      have h:=(hG n).differentiable (by simp) (i.1.insertNth (i.2.insertNth t z) Y) |>.hasFDerivAt
      have h':=h.comp_hasDerivAt t (actual_particle_coordinate_path_derivative i.1 i.2 Y z t)
      rw [show fderiv ℝ (G n) (i.1.insertNth (i.2.insertNth t z) Y) (actualParticleCoordinateDirection i.1 i.2)=
        J n i (i.1.insertNth (i.2.insertNth t z) Y) from actual_mollify_weak_derivative v w hv hw hWeak (r n) (hr n) _ i] at h'
      exact h'
    exact (actual_spatial_cutoff_jet (R n) i Y z t).smul hg
  have hGM n:MemLp (G n) 2:=(actual_mollify_arbitrary_L2_contraction v hv (r n) (hr n)).1
  have hJM n i:MemLp (J n i) 2:=(actual_mollify_arbitrary_L2_contraction (w i) (hw i) (r n) (hr n)).1
  have hGS:Tendsto (fun n=>∫ x,‖G n x-v x‖^2) atTop (𝓝 0):=actual_mollify_arbitrary_L2_strong v hv r hr hT 1 (by norm_num) hrB
  have hJS i:Tendsto (fun n=>∫ x,‖J n i x-w i x‖^2) atTop (𝓝 0):=
    actual_mollify_arbitrary_L2_strong (w i) (hw i) r hr hT 1 (by norm_num) hrB
  have hηB n x:|η n x|≤1:=by
    obtain ⟨h1,h2⟩:=actual_spatial_cutoff_bounds (R n) x
    rw [abs_of_nonneg h1]
    exact h2
  have hηT (x:X):=actual_expanding_spatial_cutoff_tendsto R hT x
  have hVS:=actual_varying_Hilbert_multiplier_strong volume η (fun _=>1) G v 1 zero_le_one hηB
    (fun x=>by norm_num) (fun n=>(hη n).continuous.measurable) measurable_const hηT hGM hv hGS
  have hW1 (i:I) := actual_varying_Hilbert_multiplier_strong volume η (fun _=>1) (fun n=>J n i) (w i) 1 zero_le_one
    hηB (fun x=>by norm_num) (fun n=>(hη n).continuous.measurable) measurable_const hηT
    (fun n=>hJM n i) (hw i) (hJS i)
  obtain ⟨C,hC,hDηB⟩:=actual_spatial_cutoff_jet_bound (N:=N) (d:=d)
  have hDηB' n i x:|Dη n i x|≤C:=by
    have h:0≤R n-1:=by unfold R; linarith [Nat.cast_nonneg (α:=ℝ) n]
    exact (show |Dη n i x|≤C/R n by simpa only [Dη,Real.norm_eq_abs] using hDηB (R n) (hR n) i x).trans
      (div_le_self hC (by linarith only [h]))
  have hDηT (i:I) (x:X):=actual_expanding_spatial_cutoff_jet_tendsto R hR hT i x
  have hW2 i := actual_varying_Hilbert_multiplier_strong volume (fun n=>Dη n i) (fun _=>0) G v C hC
    (fun n x=>hDηB' n i x) (fun _=>by simpa using hC) (fun n=>(hDηs n i).continuous.measurable)
    measurable_const (hDηT i) hGM hv hGS
  have hWStrong i := actual_Hilbert_L2_add_mem_strong volume (fun n x=>η n x • J n i x) (fun n x=>Dη n i x • G n x)
    (fun x=>(1:ℝ) • w i x) (fun x=>(0:ℝ) • v x) (hW1 i).1 (hW2 i).1
    (hW1 i).2.1 (hW2 i).2.1 (hW1 i).2.2 (hW2 i).2.2
  let F:ActualPhysicalConfigApprox N d H:=
    {value:=v,jet:=w,approx:=V,approxJet:=W,valueMem:=hv,jetMem:=hw,
     approxContinuous:=fun n=>(hVs n).continuous,approxJetContinuous:=fun n i=>(hWs n i).continuous,
     approxCompact:=hVC,approxJetCompact:=hWC,approxDerivative:=hDer,
     approxStrong:=by simpa only [V,one_smul] using hVS.2.2,
     approxJetStrong:=fun i=>by simpa only [W,one_smul,zero_smul,add_zero] using hWStrong i}
  refine ⟨F,rfl,rfl,?_,hVs,hWs⟩
  intro n
  let K:=tsupport (V n)∪⋃ i:I,tsupport (W n i)
  have hK:IsCompact K:=(hVC n).isCompact.union (isCompact_iUnion fun i=>(hWC n i).isCompact)
  refine ⟨K,hK,subset_univ _,fun x hx=>?_⟩
  constructor
  · by_contra hn
    exact hx (Or.inl (subset_closure hn))
  · intro i
    by_contra hn
    exact hx (Or.inr (mem_iUnion.mpr ⟨i,subset_closure hn⟩))

#print axioms actual_whole_space_weak_to_strong
end LiebFiniteSpinSewing
