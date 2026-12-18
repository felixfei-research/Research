import MZSingularCriterion
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace MZResidue
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

theorem h8_orbit_unfold (S : ℝ→V→L[ℂ] V) (x : V) (t : ℝ) (ht : 0≤t) :
    feedbackOrbit S x t=S t x := by simp [feedbackOrbit,max_eq_left ht]

theorem h8_generator_orbit_commutes
    (A : V →ₗ.[ℂ] V) (S : ℝ→V→L[ℂ] V) (hS : MZRawDyson.SemigroupOnPositive S)
    (hG : MZRawDyson.GeneratedBy A S) {x y : V} (hxy : (x,y)∈A.graph) (t : ℝ) (ht : 0≤t) :
    (S t x,S t y)∈A.graph := by
  apply (hG _ _).mpr
  let Q : V→L[ℝ] V := (S t).restrictScalars ℝ
  have hh := Q.hasFDerivAt.comp_hasDerivWithinAt (0:ℝ) ((hG _ _).mp hxy)
  apply hh.congr _ _
  · intro s hs
    change S s (S t x)=S t (S s x)
    rw [hS.2.2 s hs t ht,hS.2.2 t ht s hs,add_comm s t]
  · change S 0 (S t x)=S t (S 0 x)
    simp only [hS.2.1]

theorem h8_generator_orbit_deriv
    (A : V →ₗ.[ℂ] V) (hA : A.IsClosed)
    (S : ℝ→V→L[ℂ] V) (hS : MZRawDyson.SemigroupOnPositive S)
    (hG : MZRawDyson.GeneratedBy A S) {x y : V} (hxy : (x,y)∈A.graph) (t : ℝ) (ht : 0<t) :
    HasDerivAt (feedbackOrbit S x) (S t y) t := by
  let u := feedbackOrbit S x
  let v := feedbackOrbit S y
  have hu := feedbackOrbit_continuous S hS.1 x
  have hv := feedbackOrbit_continuous S hS.1 y
  have hE (s : ℝ) (hs : 0<s) : u s=x+primitive v s := by
    have hO := MZRawDyson.ambient_primitive_graph A S hS hG x hs.le
    have hPrim : MZRawDyson.primitiveU S s x=primitive u s := by
      apply intervalIntegral.integral_congr
      intro a ha
      rw [uIcc_of_le hs.le] at ha
      exact (h8_orbit_unfold S x a ha.1).symm
    rw [hPrim,← h8_orbit_unfold S x s hs.le] at hO
    have hA' : (primitive u s,primitive v s)∈A.graph := by
      apply MZRawDyson.graph_interval_integral A.graph hA hs u v
        (hu.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (hv.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc (0:ℝ) s) measurableSet_Ioc] with a ha
      change (feedbackOrbit S x a,feedbackOrbit S y a)∈A.graph
      rw [h8_orbit_unfold S x a ha.1.le,h8_orbit_unfold S y a ha.1.le]
      exact h8_generator_orbit_commutes A S hS hG hxy a ha.1.le
    have h := MZRawDyson.graph_is_functional A hO hA'
    rw [←h]
    abel
  have hvD : HasDerivAt (fun s=>x+primitive v s) (v t) t := (MZRaw.prim_der hv t).const_add x
  change HasDerivAt u (S t y) t
  rw [← h8_orbit_unfold S y t ht.le]
  apply hvD.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact hE s hs

theorem h8_generated_domain_dense
    (A : V →ₗ.[ℂ] V) (S : ℝ→V→L[ℂ] V) (hS : MZRawDyson.SemigroupOnPositive S)
    (hG : MZRawDyson.GeneratedBy A S) : Dense (A.domain:Set V) := by
  intro g
  let u := feedbackOrbit S g
  have hu := feedbackOrbit_continuous S hS.1 g
  have hh := MZRaw.prim_der hu (0:ℝ)
  change HasDerivAt (primitive u) (S (max 0 0) g) 0 at hh
  rw [max_self,hS.2.1] at hh
  rw [hasDerivAt_iff_tendsto_slope] at hh
  have ht : Tendsto (slope (primitive u) 0) (𝓝[>] (0:ℝ)) (𝓝 g) :=
    hh.mono_left (nhdsWithin_mono _ (fun a ha => by simpa using ne_of_gt (show (0:ℝ)<a from ha)))
  apply isClosed_closure.mem_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0<s := hs
  apply subset_closure
  have he : primitive u s=MZRawDyson.primitiveU S s g := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hs'.le] at hr
    exact h8_orbit_unfold S g r hr.1
  obtain ⟨d,hd,_⟩ := A.mem_graph_iff.mp (MZRawDyson.ambient_primitive_graph A S hS hG g hs'.le)
  have hmem : MZRawDyson.primitiveU S s g∈A.domain := by
    change (d:V)=MZRawDyson.primitiveU S s g at hd
    rw [← hd]; exact d.2
  change (s-0)⁻¹ • (primitive u s-primitive u 0)∈A.domain
  simp only [sub_zero,show primitive u 0=0 by simp [primitive]]
  rw [he]
  exact (A.domain.restrictScalars ℝ).smul_mem _ hmem

theorem h8_dissipative_generated_contractive
    (A : V →ₗ.[ℂ] V) (hA : A.IsClosed)
    (S : ℝ→V→L[ℂ] V) (hS : MZRawDyson.SemigroupOnPositive S)
    (hG : MZRawDyson.GeneratedBy A S)
    (hd : ∀ {x y}, (x,y)∈A.graph → (inner ℂ x y).re≤0) :
    ∀ t≥0, ∀ x, ‖S t x‖≤‖x‖ := by
  intro t ht
  have hC : IsClosed {x : V | ‖S t x‖≤‖x‖} := isClosed_le (S t).continuous.norm continuous_norm
  intro x
  apply hC.closure_subset
  apply closure_mono _ (h8_generated_domain_dense A S hS hG x)
  intro v hv
  let q : A.domain := ⟨v,hv⟩
  have hq := A.mem_graph q
  let z := feedbackOrbit S v
  have hz := feedbackOrbit_continuous S hS.1 v
  have he := MZRaw.norm_energy (⊤ : Submodule ℂ V) A.graph
    (ω:=0) (fun {_ _} h=>by simpa using hd h) z hz.continuousOn
    (fun _ _=>Submodule.mem_top) (fun s hs=>?_) ht
  · simpa only [z,h8_orbit_unfold S v t ht,h8_orbit_unfold S v 0 le_rfl,hS.2.1,
      zero_mul,Real.exp_zero,one_mul] using he
  · refine ⟨S s (A q),?_,?_⟩
    · rw [show z s=S s v from h8_orbit_unfold S v s hs.1.le]
      exact h8_generator_orbit_commutes A S hS hG hq s hs.1.le
    · simpa only [Submodule.starProjection_top,ContinuousLinearMap.id_apply] using
        h8_generator_orbit_deriv A hA S hS hG hq s hs.1

#print axioms h8_dissipative_generated_contractive
#print axioms h8_generator_orbit_deriv
end MZResidue
