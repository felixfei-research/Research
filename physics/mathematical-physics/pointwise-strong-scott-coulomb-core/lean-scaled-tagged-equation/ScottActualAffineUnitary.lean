import ScottIonicOffsetActual

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {d:ℕ}{H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
local notation "L" => Lp H 2 (volume:Measure (Space d))
set_option maxHeartbeats 1500000

def affineCoordinate (a:ℝ)(b:Space d)(x:Space d):Space d:=a • (x-b)

theorem affine_coordinate_measurable (a:ℝ)(b:Space d):Measurable (affineCoordinate a b):=by
  unfold affineCoordinate
  fun_prop

theorem affine_coordinate_measure {a:ℝ}(ha:0<a)(b:Space d):
    Measure.map (affineCoordinate a b) (volume:Measure (Space d))=
      ENNReal.ofReal ((a^d)⁻¹) • volume:=by
  let μ:Measure (Space d):=volume
  have h:MeasurePreserving (fun x:Space d=> -b+x) μ μ:=measurePreserving_add_left μ (-b)
  have he:affineCoordinate a b=(fun x:Space d=>a • x) ∘ (fun x:Space d=> -b+x):=by
    funext x
    simp [affineCoordinate,sub_eq_add_neg,add_comm]
  rw [he,←Measure.map_map (measurable_const_smul a) h.measurable,h.map_eq,
    Measure.map_addHaar_smul μ ha.ne']
  simp [μ,abs_of_nonneg (by positivity:0≤(a^d)⁻¹)]

theorem affine_coordinate_quasi {a:ℝ}(ha:0<a)(b:Space d):
    Measure.QuasiMeasurePreserving (affineCoordinate a b) (volume:Measure (Space d)) volume:=by
  refine ⟨affine_coordinate_measurable a b,?_⟩
  rw [affine_coordinate_measure ha b]
  exact Measure.smul_absolutelyContinuous

theorem affine_l2_mem {a:ℝ}(ha:0<a)(b:Space d)(u:L):
    MemLp (fun x=>u (affineCoordinate a b x)) 2 volume:=by
  have h:= (Lp.memLp u).smul_measure (c:=ENNReal.ofReal ((a^d)⁻¹)) ENNReal.ofReal_ne_top
  have h':MemLp (u:L) 2 (Measure.map (affineCoordinate a b) volume):=by
    rw [affine_coordinate_measure ha b]
    exact h
  exact h'.comp_of_map (affine_coordinate_measurable a b).aemeasurable

def affineAmplitude (a:ℝ)(d:ℕ):ℝ:=Real.sqrt (a^d)

theorem affine_amplitude_sq {a:ℝ}(ha:0<a)(d:ℕ):affineAmplitude a d^2=a^d:=
  Real.sq_sqrt (by positivity)

def affineL2Map {a:ℝ}(ha:0<a)(b:Space d):L→ₗ[ℂ] L where
  toFun u:=(affineAmplitude a d:ℂ) • (affine_l2_mem ha b u).toLp _
  map_add' u v:=by
    let c:ℂ:=affineAmplitude a d
    change c • (affine_l2_mem ha b (u+v)).toLp _=
      c • (affine_l2_mem ha b u).toLp _+c • (affine_l2_mem ha b v).toLp _
    rw [←smul_add]
    congr 1
    apply Lp.ext
    have h0:=(affine_l2_mem ha b (u+v)).coeFn_toLp
    have h1:=(affine_l2_mem ha b u).coeFn_toLp
    have h2:=(affine_l2_mem ha b v).coeFn_toLp
    have h3:=Lp.coeFn_add ((affine_l2_mem ha b u).toLp _) ((affine_l2_mem ha b v).toLp _)
    have h4:=(affine_coordinate_quasi ha b).ae_eq_comp (Lp.coeFn_add u v)
    filter_upwards [h0,h1,h2,h3,h4] with x h0 h1 h2 h3 h4
    rw [h0,h3,Pi.add_apply,h1,h2]
    exact h4
  map_smul' z u:=by
    let c:ℂ:=affineAmplitude a d
    change c • (affine_l2_mem ha b (z • u)).toLp _=
      z • (c • (affine_l2_mem ha b u).toLp _)
    rw [smul_comm z c]
    congr 1
    apply Lp.ext
    have h0:=(affine_l2_mem ha b (z • u)).coeFn_toLp
    have h1:=(affine_l2_mem ha b u).coeFn_toLp
    have h2:=Lp.coeFn_smul z ((affine_l2_mem ha b u).toLp _)
    have h3:=(affine_coordinate_quasi ha b).ae_eq_comp (Lp.coeFn_smul z u)
    filter_upwards [h0,h1,h2,h3] with x h0 h1 h2 h3
    rw [h0,h2,Pi.smul_apply,h1]
    exact h3

theorem affine_l2_map_ae {a:ℝ}(ha:0<a)(b:Space d)(u:L):
    affineL2Map ha b u=ᵐ[volume] (fun x=>(affineAmplitude a d:ℂ) • u (affineCoordinate a b x)):=by
  let c:ℂ:=affineAmplitude a d
  change (c • (affine_l2_mem ha b u).toLp _)=ᵐ[volume] _
  filter_upwards [Lp.coeFn_smul c ((affine_l2_mem ha b u).toLp _),(affine_l2_mem ha b u).coeFn_toLp] with x hx hy
  rw [hx,Pi.smul_apply,hy]

theorem affine_l2_isometry {a:ℝ}(ha:0<a)(b:Space d)(u:L):‖affineL2Map ha b u‖=‖u‖:=by
  have h0:‖affineL2Map ha b u‖^2=‖u‖^2:=by
    let c:ℂ:=affineAmplitude a d
    change ‖c • (affine_l2_mem ha b u).toLp _‖^2=‖u‖^2
    rw [norm_smul,mul_pow,l2_norm_sq_physical]
    have hc:‖c‖^2=a^d:=by simp [c,Complex.norm_real,affineAmplitude,Real.sq_sqrt (by positivity:0≤a^d)]
    rw [hc,show (∫ x,‖u (affineCoordinate a b x)‖^2)= (a^d)⁻¹*(∫ x,‖u x‖^2) from
      affine_integral_scaling (fun x=>‖u x‖^2) ha b]
    have hu:‖u‖^2=∫ x,‖u x‖^2:=by
      simpa using l2_norm_sq_physical (u:Space d→H) (Lp.memLp u)
    rw [←hu,←mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ ha.ne'),one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h0

def affineL2Isometry {a:ℝ}(ha:0<a)(b:Space d):L→ₗᵢ[ℂ] L where
  toLinearMap:=affineL2Map ha b
  norm_map':=affine_l2_isometry ha b

theorem affine_l2_inverse {a:ℝ}(ha:0<a)(b:Space d)(u:L):
    affineL2Isometry ha b (affineL2Isometry (inv_pos.mpr ha) (-a • b) u)=u:=by
  apply Lp.ext
  have h1:=affine_l2_map_ae ha b (affineL2Isometry (inv_pos.mpr ha) (-a • b) u)
  have h2:=(affine_coordinate_quasi ha b).ae_eq_comp
    (affine_l2_map_ae (inv_pos.mpr ha) (-a • b) u)
  filter_upwards [h1,h2] with x hx hy
  change affineL2Isometry ha b (affineL2Isometry (inv_pos.mpr ha) (-a • b) u) x=
      (affineAmplitude a d:ℂ) • affineL2Isometry (inv_pos.mpr ha) (-a • b) u (affineCoordinate a b x) at hx
  change affineL2Isometry (inv_pos.mpr ha) (-a • b) u (affineCoordinate a b x)=
    (affineAmplitude a⁻¹ d:ℂ) • u (affineCoordinate a⁻¹ (-a • b) (affineCoordinate a b x)) at hy
  rw [hx,hy,smul_smul]
  have he:affineCoordinate a⁻¹ (-a • b) (affineCoordinate a b x)=x:=by
    simp only [affineCoordinate,smul_sub,neg_smul,sub_neg_eq_add,sub_add_cancel,smul_smul,inv_mul_cancel₀ ha.ne',one_smul]
  have hprod:affineAmplitude a d*affineAmplitude a⁻¹ d=1:=by
    unfold affineAmplitude
    rw [←Real.sqrt_mul (by positivity:0≤a^d),←mul_pow,mul_inv_cancel₀ ha.ne',one_pow,Real.sqrt_one]
  rw [he,←Complex.ofReal_mul,hprod,Complex.ofReal_one,one_smul]

/-- Actual unitary change of all Euclidean coordinates with the exact
positive square-root Jacobian in L². -/
def affineL2Unitary {a:ℝ}(ha:0<a)(b:Space d):L≃ₗᵢ[ℂ] L:=
  LinearIsometryEquiv.ofSurjective (affineL2Isometry ha b) (fun u=>⟨_,affine_l2_inverse ha b u⟩)

end
end ScottKinetic
#print axioms ScottKinetic.affine_coordinate_measure
#print axioms ScottKinetic.affine_l2_map_ae
#print axioms ScottKinetic.affine_l2_isometry
#print axioms ScottKinetic.affine_l2_inverse
