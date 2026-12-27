import ChasmanActualRadialGroundTransform

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1100000

lemma plate_radial_ae_interior:∀ᵐr∂volume.restrict (Ioc (0:ℝ) 1),r∈Ioo (0:ℝ) 1:=by
  rw [←Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ:=volume) (a:=(0:ℝ)) (b:=1))]
  exact ae_restrict_mem measurableSet_Ioo

lemma plate_scalar_test_sub_derivative (T U:PlateScalarTest):
    deriv (T.sub U).f=(fun x=>deriv T.f x-deriv U.f x):=
  funext (fun x=>((((T.smooth.differentiable plate_smooth_order_one) x).hasDerivAt).sub
    (((U.smooth.differentiable plate_smooth_order_one) x).hasDerivAt)).deriv)

lemma plate_scalar_test_scale_derivative (T:PlateScalarTest)(c:ℝ):
    deriv (T.scale c).f=(fun x=>c*deriv T.f x):=
  funext (fun x=>((((T.smooth.differentiable plate_smooth_order_one) x).hasDerivAt).const_mul c).deriv)

lemma plate_scalar_test_derivative_sub_scale_pair {w:ℝ→ℝ}(hw:PlateScalarLocallyIntegrable w)
    (T U:PlateScalarTest)(c:ℝ):
    (∫r in Ioc (0:ℝ) 1,w r*deriv (T.sub (U.scale c)).f r)=
    (∫r in Ioc (0:ℝ) 1,w r*deriv T.f r)-c*(∫r in Ioc (0:ℝ) 1,w r*deriv U.f r):=by
  rw [plate_scalar_test_sub_derivative,plate_scalar_test_scale_derivative]
  have E:(fun x=>w x*(deriv T.f x-c*deriv U.f x))=
    (fun x=>w x*deriv T.f x-c*(w x*deriv U.f x)):=by funext x;ring
  have IT:Integrable (fun x=>w x*deriv T.f x) (volume.restrict (Ioc (0:ℝ) 1)):=
    plate_scalar_local_test_integrableOn hw T.derivative
  have IU:Integrable (fun x=>w x*deriv U.f x) (volume.restrict (Ioc (0:ℝ) 1)):=
    plate_scalar_local_test_integrableOn hw U.derivative
  rw [E,integral_sub IT (IU.const_mul c),integral_const_mul]

/-- A true local integrable scalar distribution with zero derivative
has a constant representative, derived from compact mean-zero
primitives and the proved scalar test annihilator. -/
theorem plate_scalar_distribution_constant {w:ℝ→ℝ}(hw:PlateScalarLocallyIntegrable w)
    (hD:∀T:PlateScalarTest,(∫r in Ioc (0:ℝ) 1,w r*deriv T.f r)=0):
    ∃c:ℝ,w=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] (fun _=>c):=by
  obtain ⟨T0,hT0,_⟩:=plate_scalar_normalized_test
  let c:ℝ:=∫r in Ioc (0:ℝ) 1,w r*T0.f r
  have hTest(T:PlateScalarTest):(∫r in Ioc (0:ℝ) 1,w r*T.f r)=
      c*(∫r in Ioc (0:ℝ) 1,T.f r):=by
    let t:ℝ:=∫r in Ioc (0:ℝ) 1,T.f r
    let Q:=T.sub (T0.scale t)
    have hZero:(∫r in Ioc (0:ℝ) 1,Q.f r)=0:=by
      change (∫r in Ioc (0:ℝ) 1,T.f r-t*T0.f r)=0
      rw [integral_sub (plate_scalar_test_integrable T).integrableOn
        ((plate_scalar_test_integrable T0).const_mul t).integrableOn,integral_const_mul,hT0,mul_one]
      exact sub_self _
    obtain ⟨P,hP⟩:=plate_scalar_zero_mean_primitive Q hZero
    have E:=hD P
    rw [hP,plate_scalar_weak_pair_sub hw T (T0.scale t),plate_scalar_weak_pair_scale T0 t] at E
    change _=c*t
    linarith only [E,mul_comm t c]
  have hC:PlateScalarLocallyIntegrable (fun _:ℝ=>c):=plate_scalar_local_integrable_continuous continuousOn_const
  have hZero:=plate_scalar_test_annihilator (plate_scalar_local_integrable_sub hw hC) (by
    intro h hh hS hSub
    let T:PlateScalarTest:=⟨h,hh,hS,hSub⟩
    have E:=hTest T
    change (∫r in Ioc (0:ℝ) 1,(w r-c)*T.f r)=0
    simp_rw [sub_mul]
    rw [integral_sub (plate_scalar_local_test_integrableOn hw T)
      ((plate_scalar_test_integrable T).const_mul c).integrableOn,integral_const_mul]
    linarith only [E])
  refine ⟨c,?_⟩
  filter_upwards [hZero] with r hr
  exact sub_eq_zero.mp hr

/-- Continuous interior antiderivative of a smooth local weight. Its
definition outside the open interval has no mathematical role. -/
def plateInteriorPrimitive (A:ℝ→ℝ)(r:ℝ):ℝ:=∫t in (1/2:ℝ)..r,A t

lemma plate_interior_primitive_hasDeriv {A:ℝ→ℝ}(hM:Measurable A)
    (hA:ContinuousOn A (Ioo (0:ℝ) 1)){r:ℝ}(hr:r∈Ioo (0:ℝ) 1):
    HasDerivAt (plateInteriorPrimitive A) (A r) r:=by
  have hMid:(1/2:ℝ)∈Ioo 0 1:=by norm_num
  have hSub:uIcc (1/2:ℝ) r⊆Ioo 0 1:=by
    intro t ht
    exact ⟨(lt_min hMid.1 hr.1).trans_le ht.1,ht.2.trans_lt (max_lt hMid.2 hr.2)⟩
  have I:IntervalIntegrable A volume (1/2:ℝ) r:=
    ((hA.mono hSub).integrableOn_compact isCompact_uIcc).intervalIntegrable
  exact intervalIntegral.integral_hasDerivAt_right I hM.stronglyMeasurable.stronglyMeasurableAtFilter
    (hA.continuousAt (isOpen_Ioo.mem_nhds hr))

lemma plate_interior_primitive_smooth {A:ℝ→ℝ}(hM:Measurable A)
    (hA:ContDiffOn ℝ plateSmoothOrder A (Ioo (0:ℝ) 1)):
    ContDiffOn ℝ plateSmoothOrder (plateInteriorPrimitive A) (Ioo 0 1):=by
  have hD:∀r∈Ioo (0:ℝ) 1,HasDerivAt (plateInteriorPrimitive A) (A r) r:=
    fun r hr=>plate_interior_primitive_hasDeriv hM hA.continuousOn hr
  have hDiff:DifferentiableOn ℝ (plateInteriorPrimitive A) (Ioo 0 1):=
    fun r hr=>(hD r hr).differentiableAt.differentiableWithinAt
  apply contDiffOn_infty.mpr
  intro n
  cases n with
  | zero=>exact contDiffOn_zero.mpr hDiff.continuousOn
  | succ n=>
    have H:(↑(n+1):WithTop ℕ∞)=(n:WithTop ℕ∞)+1:=by exact_mod_cast rfl
    rw [H]
    apply (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mpr
    refine ⟨hDiff,?_,?_⟩
    · intro he;norm_cast at he
    · exact (contDiffOn_infty.mp hA n).congr (fun x hx=>(hD x hx).deriv)

lemma plate_interior_primitive_ibp {A:ℝ→ℝ}(hM:Measurable A)
    (hA:ContDiffOn ℝ plateSmoothOrder A (Ioo (0:ℝ) 1))(T:PlateScalarTest):
    (∫r in Ioc (0:ℝ) 1,plateInteriorPrimitive A r*deriv T.f r)=
      -(∫r in Ioc (0:ℝ) 1,A r*T.f r):=by
  let J:=plateInteriorPrimitive A
  have hJ:=plate_interior_primitive_smooth hM hA
  let P:=T.mulLocal J hJ
  have Z:=plate_scalar_derivative_integral_zero P
  have E:deriv P.f=ᵐ[volume.restrict (Ioc (0:ℝ) 1)] (fun r=>A r*T.f r+J r*deriv T.f r):=by
    filter_upwards [plate_radial_ae_interior] with r hr
    exact (plate_scalar_mulLocal_derivative T hJ hr).trans (by rw [(plate_interior_primitive_hasDeriv hM hA.continuousOn hr).deriv])
  have IT:Integrable (fun r=>A r*T.f r) (volume.restrict (Ioc (0:ℝ) 1)):=
    plate_scalar_local_test_integrableOn (plate_scalar_local_integrable_continuous hA.continuousOn) T
  have IJ:Integrable (fun r=>J r*deriv T.f r) (volume.restrict (Ioc (0:ℝ) 1)):=
    plate_scalar_local_test_integrableOn (plate_scalar_local_integrable_continuous hJ.continuousOn) T.derivative
  rw [integral_congr_ae E,integral_add IT IJ] at Z
  linarith only [Z]

#print axioms plate_scalar_distribution_constant
#print axioms plate_interior_primitive_hasDeriv
#print axioms plate_interior_primitive_smooth
#print axioms plate_interior_primitive_ibp
end
end ChasmanFreePlate
