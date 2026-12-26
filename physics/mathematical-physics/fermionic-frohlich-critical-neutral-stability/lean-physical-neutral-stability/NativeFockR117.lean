import NativeFockR116
import NativeFockR114

/-! Actual collision cutoff convergence of the physical electronic
kinetic quadratic form and mass. The dominating singularity is
integrable for every compact smooth state by the already proved
non-uniform physical Hardy estimate, without fermionic LT. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι][Nontrivial ι]
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][CompleteSpace E]

theorem collision_cutoff_eventually_local_one (X:ι→PhysSpace)(hx:Function.Injective X)
    (δ:ℕ→ℝ)(hδ:∀ n,0<δ n)(hlim:Tendsto δ atTop (𝓝 0)):
    ∀ᶠ n in atTop,(collisionCutoff (δ n)=ᶠ[𝓝 X] fun _=>1) := by
  have hpair(i j:ι):∀ᶠ n in atTop,i≠j→cutoffB<‖X i-X j‖^2/(δ n)^2:=by
    by_cases hij:i=j
    · simp [hij]
    have hR:0<‖X i-X j‖:=norm_pos_iff.mpr (sub_ne_zero.mpr (hx.ne hij))
    have hB:cutoffB≤1:=by norm_num [cutoffB]
    filter_upwards [hlim (gt_mem_nhds hR)] with n hn
    change δ n < ‖X i-X j‖ at hn
    intro _
    apply hB.trans_lt
    exact (lt_div_iff₀ (sq_pos_of_pos (hδ n))).mpr (by simpa using pow_lt_pow_left₀ hn (hδ n).le (by norm_num : (2:ℕ) ≠ 0))
  have hf:∀ᶠ n in atTop,∀ i j:ι,i≠j→cutoffB<‖X i-X j‖^2/(δ n)^2:=
    eventually_all.mpr (fun i=>eventually_all.mpr (fun j=>hpair i j))
  filter_upwards [hf] with n hn
  have hlocal(i j:ι):∀ᶠ Y in 𝓝 X,i≠j→cutoffB≤‖Y i-Y j‖^2/(δ n)^2:=by
    by_cases hij:i=j
    · simp [hij]
    have hcont:Continuous (fun Y:ι→PhysSpace=>‖Y i-Y j‖^2/(δ n)^2):=
      (((continuous_apply i).sub (continuous_apply j)).norm.pow 2).div_const _
    filter_upwards [hcont.continuousAt (lt_mem_nhds (hn i j hij))] with Y hY
    exact fun _=>hY.le
  have hG:∀ᶠ Y in 𝓝 X,∀ i j:ι,i≠j→cutoffB≤‖Y i-Y j‖^2/(δ n)^2:=
    eventually_all.mpr (fun i=>eventually_all.mpr (fun j=>hlocal i j))
  filter_upwards [hG] with Y hY
  exact collision_cutoff_one _ Y hY

theorem collision_cut_sector_fermionic {n q:ℕ}(δ:ℝ)(F:(ι→PhysSpace)×Sector n→FiniteSpinTensor ι q)
    (hP:SimultaneousFermionic F):SimultaneousFermionic (collisionCutSector δ F) := by
  intro X t s i j hij
  unfold collisionCutSector
  rw [collision_cutoff_perm δ X (Equiv.swap i j)]
  change collisionCutoff δ X*F (X∘Equiv.swap i j,t) (s∘Equiv.swap i j)=
    -(collisionCutoff δ X*F (X,t) s)
  rw [hP X t s i j hij,mul_neg]

theorem collision_cut_partial {n:ℕ}(δ:ℝ)(F:(ι→PhysSpace)×Sector n→E)
    (hF:ContDiff ℝ 1 F)(X w:ι→PhysSpace)(z:Sector n):
    jointPartial (collisionCutSector δ F) X w z=
      collisionCutoff δ X•jointPartial F X w z+
      (fderiv ℝ (collisionCutoff δ) X w)•F (X,z) := by
  have hL:HasDerivAt (fun t:ℝ=>X+t•w) w 0:=by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add X
  have hC:HasFDerivAt (collisionCutoff δ) (fderiv ℝ (collisionCutoff δ) X) (X+(0:ℝ)•w):=by
    simpa using ((collision_cutoff_C1 δ).differentiable le_rfl X).hasFDerivAt
  have h1:=hC.comp_hasDerivAt 0 hL
  have hL2:HasDerivAt (fun t:ℝ=>(X+t•w,z)) (w,(0:Sector n)) 0:=by
    convert (((hasDerivAt_id (0:ℝ)).smul_const (w,(0:Sector n))).const_add (X,z)) using 1
    all_goals first | (funext t; simp) | simp
  have h2:HasDerivAt (fun t:ℝ=>F (X+t•w,z)) (jointPartial F X w z) 0:=by
    have hd:HasFDerivAt F (fderiv ℝ F (X,z)) (X+(0:ℝ)•w,z):=by
      simpa using (hF.differentiable le_rfl (X,z)).hasFDerivAt
    exact hd.comp_hasDerivAt 0 hL2
  have h3:HasDerivAt (fun t:ℝ=>collisionCutSector δ F (X+t•w,z))
      (jointPartial (collisionCutSector δ F) X w z) 0:=by
    have hd:HasFDerivAt (collisionCutSector δ F) (fderiv ℝ (collisionCutSector δ F) (X,z)) (X+(0:ℝ)•w,z):=by
      simpa using ((collision_cut_sector_C1 δ F hF).differentiable le_rfl (X,z)).hasFDerivAt
    exact hd.comp_hasDerivAt 0 hL2
  have H:=h1.smul h2
  change HasDerivAt (fun t:ℝ=>collisionCutSector δ F (X+t•w,z)) _ 0 at H
  simpa only [Function.comp_apply,zero_smul,add_zero,add_comm] using h3.deriv.symm.trans H.deriv

def collisionDirectionalConstant (w:ι→PhysSpace):ℝ :=
  (Fintype.card ι:ℝ)^2*(4*cutoffMass⁻¹*‖w‖)

theorem collision_cut_partial_energy_bound {n:ℕ}(δ:ℝ)(hδ:0<δ)(F:(ι→PhysSpace)×Sector n→E)
    (hF:ContDiff ℝ 1 F)(hc:HasCompactSupport F)(X w:ι→PhysSpace)(hx:Function.Injective X):
    sectorEnergy (jointPartial (collisionCutSector δ F) X w)≤
      2*sectorEnergy (jointPartial F X w)+2*(collisionDirectionalConstant w)^2*
        nearestSquareSum X*sectorEnergy (fun z=>F (X,z)) := by
  let A:=collisionDirectionalConstant w
  let J:=nearestSquareSum X
  have hJ:0≤J:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hA:0≤A:=by unfold A collisionDirectionalConstant;have hcm:=cutoff_mass_pos;positivity
  have hD:|fderiv ℝ (collisionCutoff δ) X w|≤A*√J:=by
    have H:=collision_cutoff_directional_bound δ hδ X w hx
    convert H using 1 <;> unfold A collisionDirectionalConstant J <;> ring
  have hθ:=collision_cutoff_bounds δ X
  have hu:=joint_partial_memLp (μ:=ν n) F hF hc X w
  have hv:=joint_slice_memLp (μ:=ν n) F hF.continuous hc X
  have hcF:=collision_cut_sector_compact δ F hc
  have hsF:=collision_cut_sector_C1 δ F hF
  have hw:=joint_partial_memLp (μ:=ν n) (collisionCutSector δ F) hsF hcF X w
  have hiu:Integrable (fun z=>‖jointPartial F X w z‖^2) (ν n):=hu.integrable_norm_pow (by norm_num)
  have hiv:Integrable (fun z=>‖F (X,z)‖^2) (ν n):=hv.integrable_norm_pow (by norm_num)
  have hiw:Integrable (fun z=>‖jointPartial (collisionCutSector δ F) X w z‖^2) (ν n):=hw.integrable_norm_pow (by norm_num)
  have hb(z:Sector n):‖jointPartial (collisionCutSector δ F) X w z‖^2≤
      2*‖jointPartial F X w z‖^2+(2*A^2*J)*‖F (X,z)‖^2:=by
    rw [collision_cut_partial δ F hF X w z]
    have H1:=norm_add_le (collisionCutoff δ X•jointPartial F X w z)
      ((fderiv ℝ (collisionCutoff δ) X w)•F (X,z))
    simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hθ.1] at H1
    have H2:=mul_le_mul_of_nonneg_right hθ.2 (norm_nonneg (jointPartial F X w z))
    have H3:=mul_le_mul_of_nonneg_right hD (norm_nonneg (F (X,z)))
    have H4:‖collisionCutoff δ X•jointPartial F X w z+(fderiv ℝ (collisionCutoff δ) X w)•F (X,z)‖≤
        ‖jointPartial F X w z‖+A*√J*‖F (X,z)‖:=by linarith
    have H5:=pow_le_pow_left₀ (norm_nonneg _) H4 2
    calc
      _≤(‖jointPartial F X w z‖+A*√J*‖F (X,z)‖)^2:=H5
      _≤2*‖jointPartial F X w z‖^2+2*(A*√J*‖F (X,z)‖)^2:=by nlinarith [sq_nonneg (‖jointPartial F X w z‖-A*√J*‖F (X,z)‖)]
      _=_:=by rw [mul_pow,mul_pow,Real.sq_sqrt hJ];ring
  unfold sectorEnergy
  have H:=integral_mono hiw ((hiu.const_mul 2).add (hiv.const_mul (2*A^2*J))) hb
  simp only [Pi.add_apply] at H
  rw [integral_add (hiu.const_mul 2) (hiv.const_mul (2*A^2*J)),integral_const_mul,integral_const_mul] at H
  exact H

theorem collision_cut_sector_kinetic_limit {n:ℕ}(δ:ℕ→ℝ)(hδ:∀ j,0<δ j)
    (hlim:Tendsto δ atTop (𝓝 0))(F:(ι→PhysSpace)×Sector n→E)
    (hF:ContDiff ℝ 1 F)(hc:HasCompactSupport F)(w:ι→PhysSpace):
    Tendsto (fun j=>∫ X,sectorEnergy (jointPartial (collisionCutSector (δ j) F) X w) ∂particleVolume ι)
      atTop (𝓝 (∫ X,sectorEnergy (jointPartial F X w) ∂particleVolume ι)) := by
  let A:=collisionDirectionalConstant w
  let D:=fun X=>2*sectorEnergy (jointPartial F X w)+(2*A^2)*(nearestSquareSum X*sectorEnergy (fun z=>F (X,z)))
  have hi:Integrable D (particleVolume ι):=by
    have H:Integrable (fun X=>sectorEnergy (jointPartial F X w)) (particleVolume ι):=by
      rw [particleVolume_eq_volume];exact compact_joint_partial_energy_integrable F hF hc w
    exact (H.const_mul 2).add ((sector_nearest_square_integrable F hF hc).const_mul (2*A^2))
  apply tendsto_integral_of_dominated_convergence D
  · intro j
    rw [particleVolume_eq_volume]
    exact (compact_joint_partial_energy_integrable _ (collision_cut_sector_C1 _ F hF) (collision_cut_sector_compact _ F hc) w).aestronglyMeasurable
  · exact hi
  · intro j
    filter_upwards [particleVolume_collision_free (ι:=ι)] with X hx
    have h:=collision_cut_partial_energy_bound (δ j) (hδ j) F hF hc X w hx
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤sectorEnergy (jointPartial (collisionCutSector (δ j) F) X w) from integral_nonneg (fun _=>sq_nonneg _))]
    convert h using 1
    unfold D A
    ring
  · filter_upwards [particleVolume_collision_free (ι:=ι)] with X hx
    have H:=collision_cutoff_eventually_local_one X hx δ hδ hlim
    apply tendsto_const_nhds.congr'
    filter_upwards [H] with j hj
    have he:collisionCutoff (δ j) X=1:=hj.self_of_nhds
    have hd:fderiv ℝ (collisionCutoff (δ j)) X=0:=by rw [hj.fderiv_eq];simp
    change sectorEnergy (jointPartial F X w)=sectorEnergy (jointPartial (collisionCutSector (δ j) F) X w)
    congr 1
    funext z
    rw [collision_cut_partial _ F hF X w z,he,hd]
    simp

end NeutralFrohlichFock
