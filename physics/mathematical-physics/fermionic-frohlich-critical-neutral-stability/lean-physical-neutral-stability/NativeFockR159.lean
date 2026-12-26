import NativeFockR158
noncomputable section
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι]
local instance (n:ℕ):Measure.IsAddHaarMeasure (physicalSectorMeasure ι n):=physical_sector_measure_haar n
local instance (n:ℕ):(physicalSectorMeasure ι n).Regular:=physical_sector_measure_regular n

theorem physical_readout_norm_sq {q:ℕ}(u:ComplexSpinTensor ι q):
    (∑ k:PhysicalReadIndex ι q, (physicalScalarRead k u)^2)=‖u‖^2:=by
  rw [Fintype.sum_prod_type, EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro s _
  simp only [Fintype.sum_bool,physical_scalar_read_re,physical_scalar_read_im,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem physical_readout_l2_error {q n:ℕ}
    (u:PhysicalJointSpace ι n→ComplexSpinTensor ι q)(hu:MemLp u 2 (physicalSectorMeasure ι n))
    (v:PhysicalSectorL2 ι q n):
    ‖hu.toLp u-v‖^2=∑ k:PhysicalReadIndex ι q,∫ x,(physicalScalarRead k (u x)-physicalScalarRead k (v x))^2 ∂physicalSectorMeasure ι n:=by
  let μ:=physicalSectorMeasure ι n
  letI:InnerProductSpace ℝ (ComplexSpinTensor ι q):=InnerProductSpace.rclikeToReal ℂ _
  have hv:MemLp (fun x=>v x) 2 μ:=Lp.memLp v
  let w:=hu.toLp u-v
  change ‖w‖^2=_
  have hw:(Lp.memLp w).toLp (fun x=>w x)=w:=by
    apply Lp.ext
    exact (Lp.memLp w).coeFn_toLp
  rw [←hw,lp_sq_norm_actual_integral]
  change (∫ x,‖w x‖^2 ∂μ)=_
  calc
    (∫ x, ‖(hu.toLp u-v) x‖^2 ∂μ)=∫ x, ‖u x-v x‖^2 ∂μ:=by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (hu.toLp u) v, hu.coeFn_toLp] with x h1 h2
      rw [h1]
      change ‖hu.toLp u x-v x‖^2=‖u x-v x‖^2
      rw [h2]
    _=∫ x, ∑ k:PhysicalReadIndex ι q,(physicalScalarRead k (u x)-physicalScalarRead k (v x))^2 ∂μ:=by
      apply integral_congr_ae
      filter_upwards with x
      rw [←physical_readout_norm_sq (u x-v x)]
      simp only [map_sub]
    _=_:=by
      rw [integral_finset_sum]
      intro k _
      have h:MemLp (fun x=>physicalScalarRead k (u x)-physicalScalarRead k (v x)) 2 μ:=
        ((physicalScalarRead k).comp_memLp' hu).sub ((physicalScalarRead k).comp_memLp' hv)
      simpa only [Real.norm_eq_abs,sq_abs] using h.integrable_norm_pow (by norm_num: (2:ℕ) ≠ 0)

theorem physical_weak_joint_graph_reverse [Nonempty ι]{q n:ℕ}(g:PhysicalSectorGraph ι q n)
    (hW:physicalWeakJointGraph g)(hA:physicalAEFermionic g.1)(hB:physicalAEBosonic g.1):
    g∈physicalSectorKineticDomain ι q n:=by
  unfold physicalSectorKineticDomain
  apply Metric.mem_closure_iff.mpr
  intro ε he
  let K:=PhysicalReadIndex ι q
  let C:ℝ:=Fintype.card K+1
  have hC:0<C:=by dsimp [C];positivity
  let δ:ℝ:=(ε/2)^2/C
  have hd:0<δ:=div_pos (sq_pos_of_pos (half_pos he)) hC
  obtain ⟨F,hF,hJ⟩:=physical_weak_joint_graph_smooth_approx g hW hA hB hd
  have hBnd(f:K→ℝ)(hf:∀ k,f k<δ):(∑ k,f k)≤(ε/2)^2:=by
    calc
      (∑ k,f k)≤∑ _k:K,δ:=Finset.sum_le_sum (fun k _=>(hf k).le)
      _=(Fintype.card K:ℝ)*δ:=by simp [nsmul_eq_mul]
      _≤C*δ:=mul_le_mul_of_nonneg_right (by dsimp [C];linarith) hd.le
      _=(ε/2)^2:=by dsimp [δ]; field_simp
  have h1:‖F.graph.1-g.1‖≤ε/2:=by
    change ‖(physical_sector_test_memLp F).1.toLp F.value-g.1‖≤ε/2
    have h:=physical_readout_l2_error F.value (physical_sector_test_memLp F).1 g.1
    have H:=hBnd _ hF
    exact (sq_le_sq₀ (norm_nonneg _) (half_pos he).le).mp (h.trans_le H)
  have h2(j:ι×Fin 3):‖F.graph.2 j-g.2 j‖≤ε/2:=by
    change ‖((physical_sector_test_memLp F).2 j).toLp (F.jet j)-g.2 j‖≤ε/2
    have h:=physical_readout_l2_error (F.jet j) ((physical_sector_test_memLp F).2 j) (g.2 j)
    have H:=hBnd _ (fun k=>hJ k j)
    exact (sq_le_sq₀ (norm_nonneg _) (half_pos he).le).mp (h.trans_le H)
  refine ⟨F.graph,⟨F,rfl⟩,?_⟩
  rw [dist_comm,dist_eq_norm]
  have hb:‖F.graph-g‖≤ε/2:=by
    rw [Prod.norm_def,max_le_iff]
    refine ⟨h1,?_⟩
    apply (pi_norm_le_iff_of_nonneg (half_pos he).le).mpr
    exact h2
  exact hb.trans_lt (by linarith)

theorem physical_weak_joint_fock_reverse [Nonempty ι]{q:ℕ}(g:∀n,PhysicalSectorGraph ι q n)
    (hW:∀ n,physicalWeakJointGraph (g n))
    (hA:∀ n,physicalAEFermionic (g n).1)(hB:∀ n,physicalAEBosonic (g n).1)
    (hS:Summable (fun n=>physicalSectorGraphNormSq (g n))):
    g∈physicalFockFormDomain ι q:=
  ⟨fun n=>physical_weak_joint_graph_reverse (g n) (hW n) (hA n) (hB n),hS⟩

end NeutralFrohlichFock
