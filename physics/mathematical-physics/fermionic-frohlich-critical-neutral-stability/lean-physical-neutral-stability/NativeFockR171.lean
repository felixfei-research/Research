import NativeFockR170
noncomputable section
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace FourierTransform SchwartzMap
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X][FiniteDimensional ℝ X][MeasurableSpace X][BorelSpace X]
variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℝ V][FiniteDimensional ℝ V][MeasurableSpace V][BorelSpace V]
variable (μ:Measure X)[μ.IsAddHaarMeasure]
local instance :InnerProductSpace ℝ ℂ:=InnerProductSpace.rclikeToReal ℂ _

def physicalJointDilation (r:ℝ)(z:X×V):X×V:=(z.1,r•z.2)

theorem physical_joint_dilation_map {r:ℝ}(hr:0<r):
    Measure.map (physicalJointDilation r) (μ.prod (volume:Measure V))=
      ENNReal.ofReal ((r^Module.finrank ℝ V)⁻¹) • μ.prod (volume:Measure V):=by
  change Measure.map (Prod.map id (fun y:V=>r•y)) _=_
  rw [←Measure.map_prod_map μ (volume:Measure V) measurable_id (by fun_prop),Measure.map_id,
    Measure.map_addHaar_smul (volume:Measure V) hr.ne',abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _)),
    Measure.prod_smul_right]

theorem physical_joint_dilation_quasi {r:ℝ}(hr:0<r):
    Measure.QuasiMeasurePreserving (physicalJointDilation r) (μ.prod (volume:Measure V)) (μ.prod (volume:Measure V)):=by
  refine ⟨by unfold physicalJointDilation;fun_prop,?_⟩
  rw [physical_joint_dilation_map μ hr]
  exact Measure.smul_absolutelyContinuous

def physicalDilationFactor (V:Type*)[NormedAddCommGroup V][NormedSpace ℝ V](r:ℝ):ℝ:=
  Real.sqrt (r^Module.finrank ℝ V)

theorem physical_dilation_factor_sq {r:ℝ}(hr:0<r):
    (physicalDilationFactor V r)^2=r^Module.finrank ℝ V:=
  Real.sq_sqrt (pow_nonneg hr.le _)

theorem physical_dilation_factor_inverse {r:ℝ}(hr:0<r):
    physicalDilationFactor V r*physicalDilationFactor V r⁻¹=1:=by
  unfold physicalDilationFactor
  rw [inv_pow,Real.sqrt_inv,mul_inv_cancel₀]
  exact (Real.sqrt_pos.mpr (pow_pos hr _)).ne'

def physicalDilationRaw (r:ℝ)(f:JointComplexL2 X V μ)(z:X×V):ℂ:=
  (physicalDilationFactor V r:ℂ) • f (physicalJointDilation r z)

theorem physical_dilation_memLp {r:ℝ}(hr:0<r)(f:JointComplexL2 X V μ):
    MemLp (physicalDilationRaw μ r f) 2 (μ.prod (volume:Measure V)):=by
  have hf:MemLp (f:X×V→ℂ) 2 ((ENNReal.ofReal ((r^Module.finrank ℝ V)⁻¹)) • μ.prod volume):=
    (Lp.memLp f).smul_measure ENNReal.ofReal_ne_top
  rw [←physical_joint_dilation_map μ hr] at hf
  exact (hf.comp_of_map (physical_joint_dilation_quasi μ hr).measurable.aemeasurable).const_smul (physicalDilationFactor V r:ℂ)

def physicalDilationLp {r:ℝ}(hr:0<r)(f:JointComplexL2 X V μ):JointComplexL2 X V μ:=
  (physical_dilation_memLp μ hr f).toLp (physicalDilationRaw μ r f)

theorem physical_dilation_ae {r:ℝ}(hr:0<r)(f:JointComplexL2 X V μ):
    physicalDilationLp μ hr f=ᵐ[μ.prod (volume:Measure V)]physicalDilationRaw μ r f:=
  (physical_dilation_memLp μ hr f).coeFn_toLp

theorem physical_dilation_norm {r:ℝ}(hr:0<r)(f:JointComplexL2 X V μ):
    ‖physicalDilationLp μ hr f‖=‖f‖:=by
  let ν:=μ.prod (volume:Measure V)
  let d:=Module.finrank ℝ V
  have hd:0<r^d:=pow_pos hr _
  have H1:‖physicalDilationLp μ hr f‖^2=∫z,‖physicalDilationRaw μ r f z‖^2 ∂ν:=
    lp_sq_norm_actual_integral _ (physical_dilation_memLp μ hr f)
  have H2:‖f‖^2=∫z,‖f z‖^2 ∂ν:=by
    have H:=lp_sq_norm_actual_integral (fun z=>f z) (Lp.memLp f)
    have hf:(Lp.memLp f).toLp (fun z=>f z)=f:=by apply Lp.ext;exact (Lp.memLp f).coeFn_toLp
    rwa [hf] at H
  have him: AEStronglyMeasurable (fun z=>‖f z‖^2) (Measure.map (physicalJointDilation r) ν):=by
    rw [physical_joint_dilation_map μ hr]
    exact ((Lp.memLp f).smul_measure ENNReal.ofReal_ne_top).aestronglyMeasurable.norm.pow 2
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [H1,H2]
  have hpt(z:X×V):‖physicalDilationRaw μ r f z‖^2=(r^d)*‖f (physicalJointDilation r z)‖^2:=by
    unfold physicalDilationRaw
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0≤physicalDilationFactor V r from Real.sqrt_nonneg _),mul_pow,physical_dilation_factor_sq hr]
  simp_rw [hpt]
  rw [integral_const_mul,←integral_map (physical_joint_dilation_quasi μ hr).measurable.aemeasurable him,
    physical_joint_dilation_map μ hr,integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr hd.le),smul_eq_mul]
  change r^d*((r^d)⁻¹*(∫z,‖f z‖^2 ∂ν))=_
  rw [←mul_assoc,mul_inv_cancel₀ hd.ne',one_mul]

def physicalDilationIsometry {r:ℝ}(hr:0<r):JointComplexL2 X V μ→ₗᵢ[ℂ]JointComplexL2 X V μ where
  toFun:=physicalDilationLp μ hr
  map_add':=by
    intro f g
    apply Lp.ext
    have H:∀ᵐ z ∂μ.prod (volume:Measure V),(f+g) (physicalJointDilation r z)=f (physicalJointDilation r z)+g (physicalJointDilation r z):=
      (physical_joint_dilation_quasi μ hr).ae_eq_comp (Lp.coeFn_add f g)
    filter_upwards [H,physical_dilation_ae μ hr (f+g),physical_dilation_ae μ hr f,physical_dilation_ae μ hr g,
      Lp.coeFn_add (physicalDilationLp μ hr f) (physicalDilationLp μ hr g)] with z h0 h1 h2 h3 h4
    rw [h1,h4]
    change physicalDilationRaw μ r (f+g) z=physicalDilationLp μ hr f z+physicalDilationLp μ hr g z
    rw [h2,h3]
    unfold physicalDilationRaw
    rw [h0,smul_add]
  map_smul':=by
    intro c f
    apply Lp.ext
    have H:∀ᵐ z ∂μ.prod (volume:Measure V),(c•f) (physicalJointDilation r z)=c•f (physicalJointDilation r z):=
      (physical_joint_dilation_quasi μ hr).ae_eq_comp (Lp.coeFn_smul c f)
    filter_upwards [H,physical_dilation_ae μ hr (c•f),physical_dilation_ae μ hr f,Lp.coeFn_smul c (physicalDilationLp μ hr f)] with z h0 h1 h2 h3
    change physicalDilationLp μ hr (c•f) z=(c•physicalDilationLp μ hr f) z
    rw [h1,h3]
    change physicalDilationRaw μ r (c•f) z=c•physicalDilationLp μ hr f z
    rw [h2]
    unfold physicalDilationRaw
    rw [h0,smul_comm]
  norm_map':=physical_dilation_norm μ hr

theorem physical_dilation_right_inverse {r:ℝ}(hr:0<r)(f:JointComplexL2 X V μ):
    physicalDilationIsometry μ hr (physicalDilationIsometry μ (inv_pos.mpr hr) f)=f:=by
  let g:=physicalDilationIsometry μ (inv_pos.mpr hr) f
  have hG:g=ᵐ[μ.prod (volume:Measure V)]physicalDilationRaw μ r⁻¹ f:=physical_dilation_ae μ (inv_pos.mpr hr) f
  have hG':∀ᵐ z ∂μ.prod (volume:Measure V),g (physicalJointDilation r z)=physicalDilationRaw μ r⁻¹ f (physicalJointDilation r z):=
    (physical_joint_dilation_quasi μ hr).ae_eq_comp hG
  apply Lp.ext
  filter_upwards [hG',physical_dilation_ae μ hr g] with z hz h1
  change physicalDilationLp μ hr g z=f z
  rw [h1]
  unfold physicalDilationRaw at *
  rw [hz,smul_smul]
  have hE:((physicalDilationFactor V r:ℂ)*(physicalDilationFactor V r⁻¹:ℂ))=1:=by
    exact_mod_cast physical_dilation_factor_inverse (V:=V) hr
  rw [hE,one_smul]
  have hD:physicalJointDilation r⁻¹ (physicalJointDilation r z)=z:=by
    apply Prod.ext
    · rfl
    · change r⁻¹•(r•z.2)=z.2
      rw [smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
  rw [hD]

def physicalDilationUnitary {r:ℝ}(hr:0<r):JointComplexL2 X V μ≃ₗᵢ[ℂ]JointComplexL2 X V μ:=
  LinearIsometryEquiv.ofSurjective (physicalDilationIsometry μ hr) (fun f=>⟨physicalDilationIsometry μ (inv_pos.mpr hr) f,physical_dilation_right_inverse μ hr f⟩)

end NeutralFrohlichFock
