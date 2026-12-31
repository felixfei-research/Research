import CircumradiusPerronSub

namespace Circumradius
open Set Filter Metric
open scoped Topology InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

/-- A genuine uniformly concave quadratic supporting function at each boundary
point, not the weak Lean predicate StrictConvex on an open set. -/
def HasPhysicalQuadraticBoundary (D : Set E) : Prop :=
  ∀ y∈closure D,y∉D → ∃ (q : E→ℝ) (c : ℝ), 0<c ∧ ContDiff ℝ 2 q ∧
    q y=0 ∧ (∀ z∈closure D,0≤q z) ∧
    ∀ z e : E,‖e‖=1 → deriv (deriv (fun t : ℝ=>q (z+t • e))) 0= -c

set_option maxHeartbeats 1800000 in
theorem physicalPerron_quadratic_barrier_member (D : Set E) (hO : IsOpen D)
    (μ b A c M : ℝ) (hμ : 0≤μ) (hA : 0≤A) (hCap : μ*M≤A*c)
    (u q : E→ℝ) (hu : u∈physicalPerronFamily D μ b)
    (hU : ∀ z∈D,u z≤M) (hq : ContDiff ℝ 2 q) (hq0 : ∀ z∈closure D,0≤q z)
    (hQ : ∀ z e : E,‖e‖=1 → deriv (deriv (fun t : ℝ=>q (z+t • e))) 0= -c) :
    ∃ w∈physicalPerronFamily D μ b,
      ∀ y∈closure D,w y=min (u y) (b+A*q y) := by
  classical
  let χ := fun z=>b+A*q z
  let w := fun z=>if z∈closure D then min (u z) (χ z) else b
  have hb : b≤1 := ((hu.2.1 0).1).trans (hu.2.1 0).2
  have hχ : ContDiff ℝ 2 χ := contDiff_const.add (hq.const_smul A)
  have hEq (y : E) (hy : y∈closure D) : w y=min (u y) (χ y) := if_pos hy
  have hE (y : E) (hy : y∈D) : w =ᶠ[𝓝 y] (fun z=>min (u z) (χ z)) :=
    (show ∀ᶠ z in 𝓝 y,z∈D from hO.mem_nhds hy).mono fun z hz=>hEq z (subset_closure hz)
  have hc₂ (y e : E) (he : ‖e‖=1) :
      deriv (deriv (fun t : ℝ=>χ (y+t • e))) 0= -(A*c) := by
    have hD : deriv (fun t : ℝ=>χ (y+t • e))=deriv (fun t : ℝ=>A*q (y+t • e)) := by
      funext t
      exact deriv_const_add b
    rw [hD,axis_second_const_mul q y e hq.contDiffAt A,hQ y e he]
    ring
  refine ⟨w,⟨?_,?_,?_⟩,hEq⟩
  · have huC := hu.1
    have hχC := hχ.continuous.continuousOn (s:=closure D)
    have hMin : ContinuousOn (fun z=>min (u z) (χ z)) (closure D) := by
      have hEq' : (fun z=>min (u z) (χ z))=(fun z=>(u z+χ z-|u z-χ z|)/2) := by
        funext z
        rcases le_total (u z) (χ z) with h|h
        · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)];ring
        · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)];ring
      rw [hEq']; fun_prop
    exact hMin.congr hEq
  · intro y
    by_cases hy : y∈closure D
    · rw [hEq y hy]
      exact ⟨le_min (hu.2.1 y).1 (by dsimp [χ];nlinarith [mul_nonneg hA (hq0 y hy)]),
        (min_le_left _ _).trans (hu.2.1 y).2⟩
    · simp [w,hy,hb]
  · intro y hy φ hφ hT e he
    change _+μ*w y≤0
    have hEv := hE y hy
    by_cases h : u y≤χ y
    · rw [hEq y (subset_closure hy),min_eq_left h]
      exact hu.2.2 y hy φ hφ ⟨hT.1.trans ((hEq y (subset_closure hy)).trans (min_eq_left h)),
        (hT.2.and hEv).mono fun z hz=>hz.1.trans (hz.2.le.trans (min_le_left _ _))⟩ e he
    · have hWy : w y=χ y := (hEq y (subset_closure hy)).trans (min_eq_right (le_of_not_ge h))
      rw [hWy]
      have hT' : LowerTestAtH χ φ y := ⟨hT.1.trans hWy,
        (hT.2.and hEv).mono fun z hz=>hz.1.trans (hz.2.le.trans (min_le_right _ _))⟩
      have h1 := smooth_directional_lower_test χ φ y e hχ.contDiffAt hφ hT'
      rw [hc₂ y e he] at h1
      have h2 := mul_le_mul_of_nonneg_left ((le_of_not_ge h).trans (hU y hy)) hμ
      linarith only [h1,h2,hCap]

theorem physicalPerron_envelope_boundary_control (D : Set E) (hO : IsOpen D)
    (μ b A c M : ℝ) (hμ : 0≤μ) (hA : 0≤A) (hCap : μ*M≤A*c)
    (u q : E→ℝ) (hu : u∈physicalPerronFamily D μ b)
    (hU : ∀ z∈D,u z≤M) (hq : ContDiff ℝ 2 q) (hq0 : ∀ z∈closure D,0≤q z)
    (hQ : ∀ z e : E,‖e‖=1 → deriv (deriv (fun t : ℝ=>q (z+t • e))) 0= -c)
    (y : E) (hy : y∈closure D) :
    physicalPerronEnvelope D μ b y≤b+A*q y := by
  obtain ⟨w,hw,hEq⟩ := physicalPerron_quadratic_barrier_member D hO μ b A c M hμ hA hCap u q hu hU hq hq0 hQ
  exact (physicalPerron_le_member D μ b w hw y).trans ((hEq y hy).le.trans (min_le_right _ _))

set_option maxHeartbeats 1800000 in
theorem physicalPerron_envelope_member_of_quadratic (D : Set E)
    (hO : IsOpen D) (hC : Convex ℝ D) (hQ : HasPhysicalQuadraticBoundary D)
    (μ b : ℝ) (hμ : 0<μ) (hb : 0<b)
    (hN : (physicalPerronFamily D μ b).Nonempty) :
    physicalPerronEnvelope D μ b∈physicalPerronFamily D μ b ∧
      (∀ y∈closure D,y∉D → physicalPerronEnvelope D μ b y=b) := by
  classical
  let v := physicalPerronEnvelope D μ b
  have hvBd := physicalPerron_bounds D μ b hN
  have hvC := (physicalPerron_envelope_concave D hO hC μ b hμ.le hb hN).continuousOn hO
  have hB (y : E) (hy : y∈closure D) (hyD : y∉D) :
      v y=b ∧ ContinuousWithinAt v (closure D) y := by
    obtain ⟨q,c,hc,hq,hq0,hqP,hqD⟩ := hQ y hy hyD
    obtain ⟨u,hu⟩ := hN
    let A := μ/c
    have hA : 0≤A := div_nonneg hμ.le hc.le
    have hCap : μ*1≤A*c := by dsimp [A]; rw [div_mul_cancel₀ _ hc.ne'];simp
    have hbound (z : E) (hz : z∈closure D) : v z≤b+A*q z :=
      physicalPerron_envelope_boundary_control D hO μ b A c 1 hμ.le hA hCap u q hu
        (fun z _=>(hu.2.1 z).2) hq hqP hqD z hz
    have heq : v y=b := le_antisymm (by simpa [hq0] using hbound y hy) (hvBd y).1
    refine ⟨heq,?_⟩
    rw [ContinuousWithinAt,heq]
    have hT : Tendsto (fun z=>b+A*q z) (𝓝[closure D] y) (𝓝 b) := by
      have ht : Continuous (fun z=>b+A*q z) := continuous_const.add (continuous_const.mul hq.continuous)
      simpa [hq0] using ((ht.continuousAt (x:=y)).continuousWithinAt (s:=closure D)).tendsto
    apply tendsto_order.mpr
    constructor
    · intro a ha
      exact .of_forall fun z=>ha.trans_le (hvBd z).1
    · intro a ha
      filter_upwards [self_mem_nhdsWithin,(tendsto_order.mp hT).2 a ha] with z hz hza
      exact (hbound z hz).trans_lt hza
  refine ⟨⟨?_,hvBd,physicalPerron_envelope_super D hO hC μ b hμ.le hb hN⟩,
    fun y hy hyD=>(hB y hy hyD).1⟩
  intro y hy
  by_cases hyD : y∈D
  · exact ((hvC y hyD).continuousAt (hO.mem_nhds hyD)).continuousWithinAt
  · exact (hB y hy hyD).2

#print axioms physicalPerron_quadratic_barrier_member
#print axioms physicalPerron_envelope_boundary_control
#print axioms physicalPerron_envelope_member_of_quadratic
end
end Circumradius
