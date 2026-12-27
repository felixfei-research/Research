import ChasmanRadialScalarPrimitive

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 700000

def PlateScalarTest.mulLocal (T:PlateScalarTest)(a:ℝ→ℝ)
    (ha:ContDiffOn ℝ plateSmoothOrder a (Ioo (0:ℝ) 1)):PlateScalarTest where
  f:=fun x=>a x*T.f x
  smooth:=by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx:x∈Ioo (0:ℝ) 1
    · exact (ha.contDiffAt (isOpen_Ioo.mem_nhds hx)).mul T.smooth.contDiffAt
    · have hx':x∈(tsupport T.f)ᶜ:=fun H=>hx (T.inside H)
      apply (contDiffAt_const (c:=0)).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.eventually_mem hx'] with y hy
      have H:T.f y=0:=by by_contra J;exact hy (subset_tsupport _ J)
      simp [H]
  compact:=T.compact.mul_left
  inside:=tsupport_mul_subset_right.trans T.inside

def PlateScalarTest.sub (T U:PlateScalarTest):PlateScalarTest where
  f:=fun x=>T.f x-U.f x
  smooth:=T.smooth.sub U.smooth
  compact:=T.compact.sub U.compact
  inside:=by
    have H:tsupport (fun x=>T.f x-U.f x)⊆tsupport T.f∪tsupport U.f:=by
      apply closure_minimal _ (isClosed_closure.union isClosed_closure)
      intro x hx
      by_contra H
      have H1:T.f x=0:=by by_contra J;exact H (Or.inl (subset_tsupport _ J))
      have H2:U.f x=0:=by by_contra J;exact H (Or.inr (subset_tsupport _ J))
      exact hx (by simp [H1,H2])
    exact H.trans (union_subset T.inside U.inside)

def PlateScalarTest.scale (T:PlateScalarTest)(c:ℝ):PlateScalarTest:=
  T.mulLocal (fun _=>c) contDiffOn_const

lemma plate_scalar_test_integrable (T:PlateScalarTest):Integrable T.f volume:=
  T.smooth.continuous.integrable_of_hasCompactSupport T.compact

def PlateScalarLocallyIntegrable (f:ℝ→ℝ):Prop:=
  ∀a b:ℝ,0<a→b<1→IntegrableOn f (Icc a b) volume

lemma plate_scalar_local_integrable_mul {f g:ℝ→ℝ}
    (hf:PlateScalarLocallyIntegrable f)(hg:Measurable g)
    (hG:ContinuousOn g (Ioo (0:ℝ) 1)):
    PlateScalarLocallyIntegrable (fun x=>f x*g x):=by
  intro a b ha hb
  have hSub:Icc a b⊆Ioo (0:ℝ) 1:=fun _ hx=>⟨ha.trans_le hx.1,hx.2.trans_lt hb⟩
  obtain ⟨C,hC⟩:=isCompact_Icc.exists_bound_of_continuousOn (hG.mono hSub)
  have hI:=hf a b ha hb
  have B:Integrable (fun x=>max C 0*‖f x‖) (volume.restrict (Icc a b)):=
    hI.norm.const_mul _
  apply B.mono' (hI.aestronglyMeasurable.mul hg.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  change ‖f x*g x‖≤_
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left ((hC x hx).trans (le_max_left _ _)) (norm_nonneg _)).trans_eq (mul_comm _ _)

lemma plate_scalar_local_integrable_continuous {f:ℝ→ℝ}
    (hf:ContinuousOn f (Ioo (0:ℝ) 1)):PlateScalarLocallyIntegrable f:=by
  intro a b ha hb
  exact (hf.mono (fun _ hx=>⟨ha.trans_le hx.1,hx.2.trans_lt hb⟩)).integrableOn_compact isCompact_Icc

lemma plate_scalar_local_integrable_add {f g:ℝ→ℝ}(hf:PlateScalarLocallyIntegrable f)(hg:PlateScalarLocallyIntegrable g):
    PlateScalarLocallyIntegrable (fun x=>f x+g x):=
  fun a b ha hb=>(hf a b ha hb).add (hg a b ha hb)

lemma plate_scalar_local_integrable_sub {f g:ℝ→ℝ}(hf:PlateScalarLocallyIntegrable f)(hg:PlateScalarLocallyIntegrable g):
    PlateScalarLocallyIntegrable (fun x=>f x-g x):=
  fun a b ha hb=>(hf a b ha hb).sub (hg a b ha hb)

lemma plate_scalar_local_integrable_const_mul {f:ℝ→ℝ}(hf:PlateScalarLocallyIntegrable f)(c:ℝ):
    PlateScalarLocallyIntegrable (fun x=>c*f x):=
  fun a b ha hb=>(hf a b ha hb).const_mul c

lemma plate_scalar_local_test_integrable {f:ℝ→ℝ}
    (hf:PlateScalarLocallyIntegrable f)(T:PlateScalarTest):
    Integrable (fun r=>f r*T.f r) volume:=by
  obtain ⟨a,b,ha,_,hb,hSub⟩:=T.local_bounds
  have H:=plate_scalar_local_integrable_mul hf T.smooth.continuous.measurable T.smooth.continuous.continuousOn
  have K:Integrable ((Icc a b).indicator (fun r=>f r*T.f r)) volume:=
    (H a b ha hb).integrable_indicator measurableSet_Icc
  apply K.congr
  exact Eventually.of_forall (fun x=>by
    by_cases hx:x∈Icc a b
    · simp [hx]
    · have H:T.f x=0:=by by_contra J;exact hx (hSub (subset_tsupport _ J))
      simp [hx,H])

lemma plate_scalar_local_test_integrableOn {f:ℝ→ℝ}
    (hf:PlateScalarLocallyIntegrable f)(T:PlateScalarTest):
    IntegrableOn (fun r=>f r*T.f r) (Ioc (0:ℝ) 1) volume:=
  (plate_scalar_local_test_integrable hf T).integrableOn

lemma plate_scalar_weak_pair_sub {f:ℝ→ℝ}(hf:PlateScalarLocallyIntegrable f)(T U:PlateScalarTest):
    (∫r in Ioc (0:ℝ) 1,f r*(T.sub U).f r)=
      (∫r in Ioc (0:ℝ) 1,f r*T.f r)-(∫r in Ioc (0:ℝ) 1,f r*U.f r):=by
  change (∫r in Ioc (0:ℝ) 1,f r*(T.f r-U.f r))=_
  simp_rw [mul_sub]
  exact integral_sub (plate_scalar_local_test_integrableOn hf T) (plate_scalar_local_test_integrableOn hf U)

lemma plate_scalar_weak_pair_scale {f:ℝ→ℝ}(T:PlateScalarTest)(c:ℝ):
    (∫r in Ioc (0:ℝ) 1,f r*(T.scale c).f r)=c*(∫r in Ioc (0:ℝ) 1,f r*T.f r):=by
  change (∫r in Ioc (0:ℝ) 1,f r*(c*T.f r))=_
  have H:(fun r=>f r*(c*T.f r))=(fun r=>c*(f r*T.f r)):=by funext r;ring
  rw [H,integral_const_mul]

/-- A local continuous multiplier has the ordinary product derivative
on the interior. Smooth compact test support has not been enlarged. -/
lemma plate_scalar_mulLocal_derivative (T:PlateScalarTest){a:ℝ→ℝ}
    (ha:ContDiffOn ℝ plateSmoothOrder a (Ioo (0:ℝ) 1)){r:ℝ}(hr:r∈Ioo (0:ℝ) 1):
    deriv (T.mulLocal a ha).f r=deriv a r*T.f r+a r*deriv T.f r:=by
  have hda:HasDerivAt a (deriv a r) r:=((ha.contDiffAt (isOpen_Ioo.mem_nhds hr)).differentiableAt plate_smooth_order_one).hasDerivAt
  exact (hda.mul ((T.smooth.differentiable plate_smooth_order_one) r).hasDerivAt).deriv

#print axioms PlateScalarTest.mulLocal
#print axioms plate_scalar_local_test_integrable
#print axioms plate_scalar_weak_pair_sub
#print axioms plate_scalar_mulLocal_derivative
end
end ChasmanFreePlate
