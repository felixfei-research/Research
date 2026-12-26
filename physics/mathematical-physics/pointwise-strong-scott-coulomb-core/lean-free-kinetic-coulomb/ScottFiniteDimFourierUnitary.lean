import ScottFiniteDimFourierAdjoint
import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace FourierTransform ComplexConjugate Topology
variable {d:ℕ} {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "L" => Lp H 2 (volume:Measure (Space d))
set_option maxHeartbeats 1200000

def l1l2Domain : Submodule ℂ L where
  carrier:={u|Integrable (u:(Space d)→H) (volume:Measure (Space d))}
  zero_mem':=(integrable_zero (Space d) H (volume:Measure (Space d))).congr (Lp.coeFn_zero H 2 volume).symm
  add_mem' := by
    intro u v hu hv
    change Integrable (u:(Space d)→H) volume at hu
    change Integrable (v:(Space d)→H) volume at hv
    exact (hu.add hv).congr (Lp.coeFn_add _ _).symm
  smul_mem' := by
    intro c u hu
    change Integrable (u:(Space d)→H) volume at hu
    exact (hu.smul c).congr (Lp.coeFn_smul _ _).symm

theorem l1l2_dense : Dense (l1l2Domain (H:=H) (d:=d):Set L):=by
  apply (Lp.simpleFunc.dense (E:=H) (μ:=volume) (p:=2) (by simp)).mono
  intro f hf
  let g:Lp.simpleFunc H 2 (volume:Measure (Space d)):=⟨f,hf⟩
  have hi:Integrable (Lp.simpleFunc.toSimpleFunc g) volume:=
    (SimpleFunc.memLp_iff_integrable (by norm_num: (2:ℝ≥0∞)≠0) (by simp)).mp (Lp.simpleFunc.memLp g)
  exact hi.congr (Lp.simpleFunc.toSimpleFunc_eq_toFun g)

def denseFourierLinear : (l1l2Domain (H:=H) (d:=d))→ₗ[ℂ] L where
  toFun u:= (actual_hilbert_plancherel (u:L) u.prop (Lp.memLp _)).1.toLp (𝓕 (u:L))
  map_add' u v:=by
    rw [←MemLp.toLp_add]
    apply MemLp.toLp_congr
    apply ae_of_all
    intro k
    have he:=Lp.coeFn_add (u:L) (v:L)
    change 𝓕 ((↑(u+v):L):(Space d)→H) k=𝓕 (u:L) k+𝓕 (v:L) k
    rw [canonicalFourier_eq,canonicalFourier_eq,canonicalFourier_eq,←integral_add]
    · apply integral_congr_ae
      filter_upwards [he] with x hx
      change canonicalPhase k x • ((u:L)+(v:L)) x=_
      rw [hx,Pi.add_apply,smul_add]
    · exact phase_density_integrable _ u.prop k
    · exact phase_density_integrable _ v.prop k
  map_smul' c u:=by
    rw [←MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    apply ae_of_all
    intro k
    have he:=Lp.coeFn_smul c (u:L)
    change 𝓕 ((↑(c • u):L):(Space d)→H) k=c • 𝓕 (u:L) k
    rw [canonicalFourier_eq,canonicalFourier_eq,←integral_smul]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    change canonicalPhase k x • (c • (u:L)) x=_
    rw [hx,Pi.smul_apply,smul_comm]

theorem dense_fourier_norm (u:l1l2Domain (d:=d) (H:=H)):
    ‖denseFourierLinear u‖=‖(u:L)‖:=by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖(actual_hilbert_plancherel (u:L) u.prop (Lp.memLp _)).1.toLp (𝓕 (u:L))‖^2=‖(u:L)‖^2
  rw [l2_norm_sq_physical,(actual_hilbert_plancherel (u:L) u.prop (Lp.memLp _)).2,
    ←l2_norm_sq_physical (u:L) (Lp.memLp _),Lp.toLp_coeFn]

def denseFourierCLM : (l1l2Domain (H:=H) (d:=d))→L[ℂ] L:=
  denseFourierLinear.mkContinuous 1 (fun u=>by simpa [one_mul] using (dense_fourier_norm u).le)

def fullFourierCLM : L→L[ℂ] L:=
  denseFourierCLM.extend (l1l2Domain (H:=H) (d:=d)).subtypeL
    l1l2_dense.denseRange_val isUniformEmbedding_subtype_val.isUniformInducing

theorem full_fourier_on_dense (u:l1l2Domain (d:=d) (H:=H)):
    fullFourierCLM (u:L)=denseFourierLinear u:=
  ContinuousLinearMap.extend_eq _ _ _ _ _

theorem full_fourier_norm (u:L):‖fullFourierCLM u‖=‖u‖:=by
  refine DenseRange.induction_on (e:=fun v:l1l2Domain (H:=H) (d:=d)=>(v:L))
    l1l2_dense.denseRange_val (p:=fun v:L=>‖fullFourierCLM v‖=‖v‖) u ?_ ?_
  · exact isClosed_eq ((fullFourierCLM (d:=d) (H:=H)).continuous.norm) continuous_norm
  · intro v
    rw [full_fourier_on_dense,dense_fourier_norm]

def fullFourierIsometry : L→ₗᵢ[ℂ] L where
  toLinearMap:=fullFourierCLM.toLinearMap
  norm_map':=full_fourier_norm

-- The adjoint is norm-preserving on the dense L¹∩L² subspace by the
-- actual inverse integral, hence everywhere.
theorem full_fourier_adjoint_on_dense (v:l1l2Domain (d:=d) (H:=H)):
    fullFourierCLM.adjoint (v:L)=
      (inverse_hilbert_plancherel (v:L) v.prop (Lp.memLp _)).1.toLp (𝓕⁻ (v:L)):=by
  let w: L := (inverse_hilbert_plancherel (v:L) v.prop (Lp.memLp _)).1.toLp (𝓕⁻ (v:L))
  have hd:Dense (l1l2Domain (H:=H) (d:=d):Set L):=l1l2_dense
  refine hd.eq_of_inner_right (𝕜:=ℂ) ?_
  intro u
  change ⟪(u:L),fullFourierCLM.adjoint (v:L)⟫_ℂ=⟪(u:L),w⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_right,full_fourier_on_dense]
  have hu:(Lp.memLp (u:L)).toLp (u:L)=(u:L):=Lp.toLp_coeFn _ _
  have hv:(Lp.memLp (v:L)).toLp (v:L)=(v:L):=Lp.toLp_coeFn _ _
  change ⟪(actual_hilbert_plancherel (u:L) u.prop (Lp.memLp _)).1.toLp (𝓕 (u:L)),(v:L)⟫_ℂ=_
  have h1:=l2_inner_physical (𝓕 (u:L)) (v:L) (actual_hilbert_plancherel (u:L) u.prop (Lp.memLp _)).1 (Lp.memLp (v:L))
  have h2:=l2_inner_physical (u:L) (𝓕⁻ (v:L)) (Lp.memLp (u:L)) (inverse_hilbert_plancherel (v:L) v.prop (Lp.memLp _)).1
  rw [hv] at h1
  rw [hu] at h2
  rw [h1,show w=(inverse_hilbert_plancherel (v:L) v.prop (Lp.memLp _)).1.toLp _ from rfl,h2]
  exact (actual_fourier_adjoint (u:L) (v:L) u.prop v.prop).symm

theorem full_fourier_adjoint_norm (v:L):‖fullFourierCLM.adjoint v‖=‖v‖:=by
  refine DenseRange.induction_on (e:=fun v:l1l2Domain (H:=H) (d:=d)=>(v:L))
    l1l2_dense.denseRange_val (p:=fun v:L=>‖fullFourierCLM.adjoint v‖=‖v‖) v ?_ ?_
  · exact isClosed_eq ((fullFourierCLM (d:=d) (H:=H)).adjoint.continuous.norm) continuous_norm
  · intro u
    rw [full_fourier_adjoint_on_dense]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [l2_norm_sq_physical,(inverse_hilbert_plancherel (u:L) u.prop (Lp.memLp _)).2,
      ←l2_norm_sq_physical (u:L) (Lp.memLp _),Lp.toLp_coeFn]

theorem full_fourier_surjective : Function.Surjective (fullFourierIsometry (d:=d) (H:=H)):=by
  intro y
  let F:=fullFourierCLM (d:=d) (H:=H)
  refine ⟨F.adjoint y,?_⟩
  change F (F.adjoint y)=y
  have hnorm:‖F (F.adjoint y)‖=‖y‖:=(full_fourier_norm _).trans (full_fourier_adjoint_norm _)
  have hpair:⟪F (F.adjoint y),y⟫_ℂ=⟪F.adjoint y,F.adjoint y⟫_ℂ:=(ContinuousLinearMap.adjoint_inner_right _ _ _).symm
  have hp:(⟪F (F.adjoint y),y⟫_ℂ).re=‖y‖^2:=by
    rw [hpair]
    exact (norm_sq_eq_re_inner (𝕜:=ℂ) (F.adjoint y)).symm.trans (congrArg (fun x:ℝ=>x^2) (full_fourier_adjoint_norm _))
  have hs:=norm_sub_sq (𝕜:=ℂ) (F (F.adjoint y)) y
  change ‖F (F.adjoint y)-y‖^2=‖F (F.adjoint y)‖^2-2*(⟪F (F.adjoint y),y⟫_ℂ).re+‖y‖^2 at hs
  rw [hnorm,hp] at hs
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (F (F.adjoint y)-y)]))

def actualFourierUnitary : L≃ₗᵢ[ℂ] L:=
  LinearIsometryEquiv.ofSurjective fullFourierIsometry full_fourier_surjective

end
end ScottKinetic
#print axioms ScottKinetic.l1l2_dense
#print axioms ScottKinetic.full_fourier_adjoint_on_dense
#print axioms ScottKinetic.full_fourier_surjective
