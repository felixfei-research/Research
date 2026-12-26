import LondonActualAtomicClosedGap
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter UniformSpace
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 16000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

lemma london_atomic_test_memLp (φ:E→ℝ)(hφ:ContDiff ℝ 1 φ)(hSupp:HasCompactSupport φ)(v:E):
    MemLp (fun x:E=>φ x•v) 2 μ ∧ MemLp (fun x:E=>fderiv ℝ φ x v) 2 μ:=by
  refine ⟨?_,((hφ.continuous_fderiv le_rfl).clm_apply continuous_const).memLp_of_hasCompactSupport (hSupp.fderiv_apply ℝ v)⟩
  have hC:Continuous (fun x:E=>φ x•v):=hφ.continuous.smul continuous_const
  have hS:HasCompactSupport (fun x:E=>φ x•v):=hSupp.comp_left (g:=fun a:ℝ=>a•v) (by simp)
  exact hC.memLp_of_hasCompactSupport hS

lemma london_atomic_l2_inner_vec {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f g:E→F}(hf:MemLp f 2 μ)(hg:MemLp g 2 μ):
    ⟪hf.toLp f,hg.toLp g⟫_ℝ=∫x:E,inner ℝ (f x) (g x) ∂μ:=by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hp hq
  rw [hp,hq]

/-- On the entire closed atomic graph, the vector gradient is the
actual distributional derivative against every compact smooth scalar
test and physical direction. -/
theorem actual_london_atomic_weak_gradient (φ:E→ℝ)(hφ:ContDiff ℝ 1 φ)(hSupp:HasCompactSupport φ)(v:E)
    (u:LondonAtomicH1Graph μ)(hu:u∈londonAtomicClosedH1Set μ):
    let T:=london_atomic_test_memLp μ φ hφ hSupp v
    ⟪T.1.toLp (fun x:E=>φ x•v),u.2⟫_ℝ= -⟪T.2.toLp (fun x:E=>fderiv ℝ φ x v),u.1⟫_ℝ:=by
  intro T
  let φ0:=T.1.toLp (fun x:E=>φ x•v)
  let φ1:=T.2.toLp (fun x:E=>fderiv ℝ φ x v)
  let S: Set (LondonAtomicH1Graph μ):={p | ⟪φ0,p.2⟫_ℝ= -⟪φ1,p.1⟫_ℝ}
  have hC:IsClosed S:=isClosed_eq (continuous_const.inner continuous_snd) (continuous_const.inner continuous_fst).neg
  have hSub:londonAtomicCoreSet μ⊆S:=by
    intro p hp
    obtain ⟨f,hf,hS,rfl⟩:=hp
    change ⟪φ0,(londonAtomicLiteralGraph μ f hf hS).2⟫_ℝ= -⟪φ1,(londonAtomicLiteralGraph μ f hf hS).1⟫_ℝ
    unfold φ0 φ1 londonAtomicLiteralGraph
    rw [london_atomic_l2_inner_vec μ,london_atomic_l2_inner_real μ]
    have hRead:∀x:E,inner ℝ (φ x•v) (londonAtomicGradient f x)=φ x*fderiv ℝ f x v:=by
      intro x
      rw [real_inner_smul_left,((london_atomic_gradient_actual f hf).2 x).fderiv]
      congr 1
      exact real_inner_comm (londonAtomicGradient f x) v
    simp_rw [hRead]
    have hFmem:MemLp f 2 μ:=hf.continuous.memLp_of_hasCompactSupport hS
    have h1:Integrable (fun x:E=>fderiv ℝ φ x v*f x) μ:=T.2.integrable_mul hFmem
    have hFd:MemLp (fun x:E=>fderiv ℝ f x v) 2 μ:=((hf.continuous_fderiv le_rfl).clm_apply continuous_const).memLp_of_hasCompactSupport (hS.fderiv_apply ℝ v)
    have hφLp:MemLp φ 2 μ:=hφ.continuous.memLp_of_hasCompactSupport hSupp
    have h2:Integrable (fun x:E=>φ x*fderiv ℝ f x v) μ:=hφLp.integrable_mul hFd
    have h3:Integrable (fun x:E=>φ x*f x) μ:=hφLp.integrable_mul hFmem
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3 (hφ.differentiable (by norm_num)) (hf.differentiable (by norm_num))
  exact closure_minimal hSub hC hu

lemma london_atomic_grad_component_memLp (d:Lp E 2 μ)(v:E):
    MemLp (fun x:E=>inner ℝ v (d x)) 2 μ:=by
  apply (((Lp.memLp d).norm).const_smul ‖v‖).mono' (aestronglyMeasurable_const.inner (Lp.memLp d).1) -- measurability
  filter_upwards [] with x
  change ‖inner ℝ v (d x)‖≤‖v‖*‖d x‖
  exact abs_real_inner_le_norm _ _

/-- Two closed H¹ graph points with the same L² wavefunction have the
same actual weak gradient. This rules out all artificial independent
gradient or ghost degrees of freedom. -/
theorem actual_london_atomic_graph_unique_gradient
    (hDim:Module.finrank ℝ E=3)
    (u w:LondonAtomicH1Graph μ)(hu:u∈londonAtomicClosedH1Set μ)(hw:w∈londonAtomicClosedH1Set μ)(hEq:u.1=w.1):
    u=w:=by
  let d:=u.2-w.2
  let b:OrthonormalBasis (Fin 3) ℝ E:=(stdOrthonormalBasis ℝ E).reindex (finCongr hDim)
  have hDir(j:Fin 3): (london_atomic_grad_component_memLp μ d (b j)).toLp (fun x:E=>inner ℝ (b j) (d x))=0:=by
    let D: Lp ℝ 2 μ:=(london_atomic_grad_component_memLp μ d (b j)).toLp _
    by_contra hD
    have hp:0<‖D‖:=norm_pos_iff.mpr hD
    obtain ⟨φ,hφ,hS,hφLp,hNear⟩:=actual_london_smooth_compact_L2_dense μ D (‖D‖/2) (by positivity)
    let T:=london_atomic_test_memLp μ φ hφ hS (b j)
    have hU:=actual_london_atomic_weak_gradient μ φ hφ hS (b j) u hu
    have hW:=actual_london_atomic_weak_gradient μ φ hφ hS (b j) w hw
    dsimp only at hU hW
    rw [hEq] at hU
    have hOrthV:⟪T.1.toLp (fun x:E=>φ x•b j),d⟫_ℝ=0:=by
      unfold d
      rw [inner_sub_right,hU,hW,_root_.sub_self]
    have hOrth:⟪hφLp.toLp φ,D⟫_ℝ=0:=by
      unfold D
      rw [london_atomic_l2_inner_real μ]
      rw [L2.inner_def] at hOrthV
      have H:(∫x:E,inner ℝ (T.1.toLp (fun x:E=>φ x•b j) x) (d x) ∂μ)=∫x:E,φ x*inner ℝ (b j) (d x) ∂μ:=by
        apply integral_congr_ae
        filter_upwards [T.1.coeFn_toLp] with x hx
        rw [hx,real_inner_smul_left]
      rw [H] at hOrthV
      exact hOrthV
    have H:=norm_sub_sq_real D (hφLp.toLp φ)
    rw [show ⟪D,hφLp.toLp φ⟫_ℝ=⟪hφLp.toLp φ,D⟫_ℝ from real_inner_comm _ _,hOrth] at H
    have HH:=pow_le_pow_left₀ (norm_nonneg _) hNear.le 2
    nlinarith only [H,HH,sq_nonneg ‖hφLp.toLp φ‖,sq_pos_of_pos hp]
  have hA(j:Fin 3):∀ᵐx:E ∂μ,inner ℝ (b j) (d x)=0:=by
    have H:=(london_atomic_grad_component_memLp μ d (b j)).coeFn_toLp
    rw [hDir j] at H
    filter_upwards [H,Lp.coeFn_zero (E:=ℝ) (p:=2) (μ:=μ)] with x hx h0
    exact hx.symm.trans (by simpa using h0)
  have HA:∀ᵐ x:E ∂μ,∀j:Fin 3,inner ℝ (b j) (d x)=0:=by rw [ae_all_iff];exact hA
  have hZero:d=0:=by
    apply Lp.ext
    filter_upwards [HA,Lp.coeFn_zero (E:=E) (p:=2) (μ:=μ)] with x hx h0
    have H:=b.sum_sq_norm_inner_right (d x)
    simp [hx] at H
    have hz:d x=0:=norm_eq_zero.mp (by nlinarith)
    exact hz.trans (by simpa using h0.symm)
  exact Prod.ext hEq (sub_eq_zero.mp hZero)

#print axioms actual_london_atomic_weak_gradient
#print axioms actual_london_atomic_graph_unique_gradient
end
end LondonLower
