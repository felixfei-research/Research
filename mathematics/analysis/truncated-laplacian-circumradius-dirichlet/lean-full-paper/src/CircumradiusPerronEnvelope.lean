import CircumradiusPerronMin

namespace Circumradius
open Set Filter Metric
open scoped Topology InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

def physicalPerronFamily (D : Set E) (μ b : ℝ) : Set (E→ℝ) :=
  {u | ContinuousOn u (closure D) ∧ (∀ x,u x∈Icc b 1) ∧
    LargestHessianViscositySuper D μ u}

def physicalPerronEnvelope (D : Set E) (μ b : ℝ) (x : E) : ℝ :=
  sInf ((fun u : E→ℝ=>u x) '' physicalPerronFamily D μ b)

theorem physicalPerron_values_bdd (D : Set E) (μ b : ℝ) (x : E) :
    BddBelow ((fun u : E→ℝ=>u x) '' physicalPerronFamily D μ b) := by
  refine ⟨b,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  exact (hu.2.1 x).1

theorem physicalPerron_le_member (D : Set E) (μ b : ℝ) (u : E→ℝ)
    (hu : u∈physicalPerronFamily D μ b) (x : E) :
    physicalPerronEnvelope D μ b x≤u x :=
  csInf_le (physicalPerron_values_bdd D μ b x) ⟨u,hu,rfl⟩

theorem physicalPerron_bounds (D : Set E) (μ b : ℝ)
    (hN : (physicalPerronFamily D μ b).Nonempty) (x : E) :
    physicalPerronEnvelope D μ b x∈Icc b 1 := by
  refine ⟨?_,?_⟩
  · apply le_csInf (hN.image _)
    rintro _ ⟨u,hu,rfl⟩
    exact (hu.2.1 x).1
  · obtain ⟨u,hu⟩ := hN
    exact (physicalPerron_le_member D μ b u hu x).trans (hu.2.1 x).2

theorem physicalPerron_member_min (D : Set E) (μ b : ℝ) (u v : E→ℝ)
    (hu : u∈physicalPerronFamily D μ b) (hv : v∈physicalPerronFamily D μ b) :
    (fun x=>min (u x) (v x))∈physicalPerronFamily D μ b := by
  refine ⟨?_,?_,viscosity_super_min D μ u v hu.2.2 hv.2.2⟩
  · have huC := hu.1
    have hvC := hv.1
    have hEq : (fun x=>min (u x) (v x))=(fun x=>(u x+v x-|u x-v x|)/2) := by
      funext x
      rcases le_total (u x) (v x) with h|h
      · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]; ring
    rw [hEq]
    fun_prop
  · intro x
    exact ⟨le_min (hu.2.1 x).1 (hv.2.1 x).1,(min_le_left _ _).trans (hu.2.1 x).2⟩

theorem physicalPerron_member_concave (D : Set E) (hO : IsOpen D) (hC : Convex ℝ D)
    (μ b : ℝ) (hμ : 0≤μ) (hb : 0<b) (u : E→ℝ)
    (hu : u∈physicalPerronFamily D μ b) : ConcaveOn ℝ D u :=
  largest_hessian_super_concave D hO hC μ hμ u
    (hu.1.mono subset_closure).lowerSemicontinuousOn
      (fun x _=>hb.trans_le (hu.2.1 x).1) hu.2.2

theorem physicalPerron_envelope_concave (D : Set E) (hO : IsOpen D) (hC : Convex ℝ D)
    (μ b : ℝ) (hμ : 0≤μ) (hb : 0<b)
    (hN : (physicalPerronFamily D μ b).Nonempty) :
    ConcaveOn ℝ D (physicalPerronEnvelope D μ b) := by
  refine ⟨hC,?_⟩
  intro x hx y hy a c ha hc hac
  apply le_csInf (hN.image _)
  rintro _ ⟨u,hu,rfl⟩
  exact (add_le_add
    (mul_le_mul_of_nonneg_left (physicalPerron_le_member D μ b u hu x) ha)
    (mul_le_mul_of_nonneg_left (physicalPerron_le_member D μ b u hu y) hc)).trans
      ((physicalPerron_member_concave D hO hC μ b hμ hb u hu).2 hx hy ha hc hac)

theorem physicalPerron_exists_near_value (D : Set E) (μ b : ℝ)
    (hN : (physicalPerronFamily D μ b).Nonempty) (x : E) (ε : ℝ) (hε : 0<ε) :
    ∃ u∈physicalPerronFamily D μ b,
      u x<physicalPerronEnvelope D μ b x+ε := by
  have hh : sInf ((fun u : E→ℝ=>u x) '' physicalPerronFamily D μ b) <
      physicalPerronEnvelope D μ b x+ε := by
    change physicalPerronEnvelope D μ b x<physicalPerronEnvelope D μ b x+ε
    linarith
  obtain ⟨_,⟨u,hu,rfl⟩,h⟩ := exists_lt_of_csInf_lt (hN.image _) hh
  exact ⟨u,hu,h⟩

#print axioms physicalPerron_member_min
#print axioms physicalPerron_envelope_concave
#print axioms physicalPerron_exists_near_value
end
end Circumradius
