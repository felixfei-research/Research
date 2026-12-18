import WiredVertexResolvent
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open Set Filter Topology Submodule MeasureTheory
open scoped ENNReal InnerProductSpace
namespace WiredTransfer
variable {V E : Type*} [DecidableEq V] [DecidableEq E]

noncomputable def firstLinear : SumHilbert V E →ₗ[ℝ] L2 V where
  toFun z := z.fst
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def firstNormalRange (N : Network V E) : Submodule ℝ (L2 V) :=
  (scaledGraph N 1)ᗮ.map firstLinear

theorem firstNormal_dense (N : Network V E) [Infinite V]
    (hConn : ∀ x y,Relation.ReflTransGen (fun a b=>∃ e,
      (N.head e=a ∧ N.tail e=b) ∨ (N.tail e=a ∧ N.head e=b)) x y) :
    (firstNormalRange N).topologicalClosure = ⊤ := by
  rw [← orthogonal_eq_bot_iff, orthogonal_closure]
  apply eq_bot_iff.2
  intro a ha
  rw [Submodule.mem_bot]
  have hN : WithLp.toLp 2 (a,(0:L2 E))∈(scaledGraph N 1)ᗮᗮ := by
    rw [mem_orthogonal']
    intro q hq
    have hh := (mem_orthogonal' (firstNormalRange N) a).mp ha q.fst ⟨q,hq,rfl⟩
    change ⟪WithLp.toLp 2 (a,(0:L2 E)),q⟫_ℝ=0
    simpa [WithLp.prod_inner_apply] using hh
  rw [orthogonal_orthogonal] at hN
  change ((Real.sqrt 1)⁻¹ • a,(0:L2 E))∈graph N at hN
  simp only [Real.sqrt_one,inv_one,one_smul] at hN
  exact connected_gradient_kernel N hConn hN

noncomputable def massVertex (N : Network V E) (ε : ℝ) (x : L2 V) : L2 V :=
  ((scaledGraph N ε).starProjection (WithLp.toLp 2 (x,0))).fst

theorem massVertex_eq_mul_resolvent (N : Network V E) {ε : ℝ} (hε : 0<ε) (x : L2 V) :
    massVertex N ε x=ε • vertexResolvent N ε x := by
  have hsq := Real.sq_sqrt hε.le
  have hc : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  have hmul : ε*(Real.sqrt ε)⁻¹=Real.sqrt ε := by
    rw [←div_eq_mul_inv]
    exact (div_eq_iff hc).2 (by rw [←pow_two,hsq])
  unfold massVertex vertexResolvent vertexLifted
  rw [smul_smul,hmul,← WithLp.smul_fst,← map_smul]
  congr 2
  change WithLp.toLp 2 (x,(0:L2 E)) =
    WithLp.toLp 2 (Real.sqrt ε • ((Real.sqrt ε)⁻¹ • x),Real.sqrt ε • (0:L2 E))
  simp [smul_smul,mul_inv_cancel₀ hc]

theorem massVertex_norm_le (N : Network V E) (ε : ℝ) (x : L2 V) :
    ‖massVertex N ε x‖≤‖x‖ := by
  unfold massVertex
  refine (WithLp.norm_fst_le (L2 V) _).trans ((scaledGraph N ε).norm_starProjection_apply_le _ |>.trans ?_)
  simp

theorem scaled_normal_mem (N : Network V E) {ε:ℝ} (hε:0<ε)
    (q : SumHilbert V E) (hq : q∈(scaledGraph N 1)ᗮ) :
    WithLp.toLp 2 (q.fst,(Real.sqrt ε) • q.snd)∈(scaledGraph N ε)ᗮ := by
  rw [mem_orthogonal']
  intro z hz
  let w : SumHilbert V E := WithLp.toLp 2 ((Real.sqrt ε)⁻¹ • z.fst,z.snd)
  have hw : w∈scaledGraph N 1 := by
    change ((Real.sqrt 1)⁻¹ • ((Real.sqrt ε)⁻¹ • z.fst),z.snd)∈graph N
    simpa only [Real.sqrt_one,inv_one,one_smul] using hz
  have H := (mem_orthogonal' (scaledGraph N 1) q).mp hq w hw
  change ⟪q,w⟫_ℝ=0 at H
  have hh := congrArg (fun r : ℝ=>Real.sqrt ε*r) H
  simp only [WithLp.prod_inner_apply,WithLp.ofLp_toLp,real_inner_smul_right,mul_add,
    ←mul_assoc,mul_inv_cancel₀ (Real.sqrt_pos.mpr hε).ne',one_mul,mul_zero,w] at hh
  simpa [WithLp.prod_inner_apply,real_inner_smul_left] using hh

theorem massVertex_dense_bound (N : Network V E) {ε:ℝ} (hε:0<ε)
    (x : L2 V) (q : SumHilbert V E) (hq : q∈(scaledGraph N 1)ᗮ) :
    ‖massVertex N ε x‖≤‖x-q.fst‖ + Real.sqrt ε * ‖q.snd‖ := by
  let z : SumHilbert V E := WithLp.toLp 2 (q.fst,Real.sqrt ε • q.snd)
  let a : SumHilbert V E := WithLp.toLp 2 (x,0)
  let P := (scaledGraph N ε).starProjection
  have hproj : P z=0 := ((scaledGraph N ε).starProjection_apply_eq_zero_iff).2 (scaled_normal_mem N hε q hq)
  have hEq : P a = P (a-z) := by rw [map_sub,hproj,sub_zero]
  change ‖(P a).fst‖≤_
  calc
    ‖(P a).fst‖ ≤ ‖P a‖ := WithLp.norm_fst_le (L2 V) _
    _ = ‖P (a-z)‖ := by rw [hEq]
    _ ≤ ‖a-z‖ := (scaledGraph N ε).norm_starProjection_apply_le _
    _ ≤ ‖x-q.fst‖ + Real.sqrt ε * ‖q.snd‖ := by
      have hs : a-z= WithLp.toLp 2 (x-q.fst,(0:L2 E)) +
          WithLp.toLp 2 ((0:L2 V),-(Real.sqrt ε • q.snd)) := by
        apply (WithLp.ofLp_injective 2)
        ext <;> simp [a,z]
      rw [hs]
      refine (norm_add_le _ _).trans ?_
      simp [norm_smul,abs_of_pos (Real.sqrt_pos.mpr hε)]

theorem actual_mass_vertex_strong_zero (N : Network V E) [Infinite V]
    (hConn : ∀ x y,Relation.ReflTransGen (fun a b=>∃ e,
      (N.head e=a ∧ N.tail e=b) ∨ (N.tail e=a ∧ N.head e=b)) x y) (x : L2 V) :
    Tendsto (fun ε=> ε • vertexResolvent N ε x) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun ε=> massVertex N ε x) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hD : x∈closure (firstNormalRange N : Set (L2 V)) := by
      change x ∈ (firstNormalRange N).topologicalClosure
      rw [firstNormal_dense N hConn]
      trivial
    obtain ⟨a,ha,hNear⟩ := (Metric.mem_closure_iff.mp hD) (δ/2) (by positivity)
    obtain ⟨q,hq,rfl⟩ := ha
    change dist x q.fst<δ/2 at hNear
    rw [dist_eq_norm] at hNear
    have hS : Tendsto (fun ε : ℝ=>Real.sqrt ε * ‖q.snd‖) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((Real.continuous_sqrt.continuousAt (x:=(0:ℝ))).tendsto.mul_const ‖q.snd‖)
        |>.mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0),hS.eventually_lt_const (half_pos hδ)] with ε hε hS'
    simp only [dist_zero_right]
    exact (massVertex_dense_bound N hε x q hq).trans_lt (by linarith)
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with ε hε
  exact massVertex_eq_mul_resolvent N hε x

noncomputable def rootMass (N : Network V E) (o : V) (ε : ℝ) : ℝ :=
  ⟪vertexDelta o,ε • vertexResolvent N ε (vertexDelta o)⟫_ℝ

theorem rootMass_norm_le_one (N : Network V E) (o : V) {ε : ℝ} (hε : 0<ε) :
    ‖rootMass N o ε‖≤1 := by
  have hδ : ‖vertexDelta o‖=1 := by
    exact (lp.norm_single (E:=fun _ : V=>ℝ) (by norm_num : (0:ENNReal)<2) o (1:ℝ)).trans (by norm_num)
  unfold rootMass
  rw [←massVertex_eq_mul_resolvent N hε,Real.norm_eq_abs]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [hδ,one_mul,←hδ]
  exact massVertex_norm_le N ε _

theorem root_mass_nhds_zero (N : Network V E) [Infinite V]
    (hConn : ∀ x y,Relation.ReflTransGen (fun a b=>∃ e,
      (N.head e=a ∧ N.tail e=b) ∨ (N.tail e=a ∧ N.head e=b)) x y) (o : V) :
    Tendsto (rootMass N o) (𝓝[>] 0) (𝓝 0) := by
  have h := ((vertexEval V o).continuous.continuousAt (x:=(0:L2 V))).tendsto.comp
    (actual_mass_vertex_strong_zero N hConn (vertexDelta o))
  have h' : Tendsto (fun ε => (ε • vertexResolvent N ε (vertexDelta o)) o) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def] using h
  exact h'.congr (fun ε => (edge_basis_pairing _ o).symm)

theorem expected_root_mass_nhds_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] [Infinite V]
    (net : Ω→Network V E) (o : Ω→V)
    (hConn : ∀ᵐ ω ∂μ, ∀ x y,Relation.ReflTransGen (fun a b=>∃ e,
      ((net ω).head e=a ∧ (net ω).tail e=b) ∨
        ((net ω).tail e=a ∧ (net ω).head e=b)) x y)
    (hMeas : ∀ ε>0,AEStronglyMeasurable (fun ω=>rootMass (net ω) (o ω) ε) μ) :
    Tendsto (fun ε=> ∫ ω,rootMass (net ω) (o ω) ε ∂μ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hPos : ∀ᶠ ε : ℝ in 𝓝[>] 0,0<ε := self_mem_nhdsWithin
  have hMeas' := hPos.mono hMeas
  have hB : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᵐ ω ∂μ, ‖rootMass (net ω) (o ω) ε‖≤1 :=
    hPos.mono (fun ε hε => Filter.Eventually.of_forall (fun ω=>rootMass_norm_le_one (net ω) (o ω) hε))
  have hL := hConn.mono (fun ω hω=> root_mass_nhds_zero (net ω) hω (o ω))
  simpa using (MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun _ : Ω => (1:ℝ)) hMeas' hB (integrable_const 1) hL)

end WiredTransfer
