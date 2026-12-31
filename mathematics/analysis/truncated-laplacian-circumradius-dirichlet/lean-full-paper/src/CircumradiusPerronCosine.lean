import CircumradiusPerronBoundary

namespace Circumradius
open Set Filter Metric
open scoped Topology InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

set_option maxHeartbeats 1300000 in
theorem physicalPerron_subcritical_family (D : Set E) (hO : IsOpen D)
    (c : E) (R k : ℝ) (hR : 0<R) (hk : 0<k) (hRange : k*R<Real.pi/2)
    (hIn : ∀ x∈closure D,‖x-c‖≤R) :
    0<Real.cos (k*R) ∧
      (physicalPerronFamily D (k^2) (Real.cos (k*R))).Nonempty := by
  classical
  let b := Real.cos (k*R)
  have hb : 0<b := Real.cos_pos_of_mem_Ioo ⟨(by linarith [Real.pi_pos] : -(Real.pi/2)<0).trans_le
    (mul_nonneg hk.le hR.le),hRange⟩
  have hb1 : b≤1 := Real.cos_le_one _
  let r := Real.pi/(2*k)
  have hr : 0<r := by dsimp [r]; positivity
  have hRr : R<r := by
    apply (lt_div_iff₀ (by positivity : (0:ℝ)<2*k)).mpr
    nlinarith only [hRange]
  have he : Real.pi/(2*r)=k := by dsimp [r];field_simp [hk.ne',Real.pi_ne_zero]
  let U := radialCosine k c
  have hU : LargestHessianViscositySuper D (k^2) U := by
    have h := radial_cosine_actual_viscosity_supersolution D r hr c
      (fun x hx=>(hIn x (subset_closure hx)).trans_lt hRr)
    dsimp only at h
    rw [he] at h
    exact h.2.2
  let u := fun x=>if x∈closure D then U x else b
  have hEq (x : E) (hx : x∈closure D) : u x=U x := if_pos hx
  refine ⟨hb,⟨u,?_,?_,?_⟩⟩
  · have hUC : Continuous U := by unfold U radialCosine; fun_prop
    exact hUC.continuousOn.congr hEq
  · intro x
    by_cases hx : x∈closure D
    · rw [hEq x hx]
      change Real.cos (k*‖x-c‖)∈Icc b 1
      have h1 : k*‖x-c‖≤k*R := mul_le_mul_of_nonneg_left (hIn x hx) hk.le
      have h0 : 0≤k*‖x-c‖ := by positivity
      have hπ : k*R≤Real.pi := by linarith [Real.pi_pos]
      exact ⟨Real.strictAntiOn_cos.antitoneOn ⟨h0,h1.trans hπ⟩
        ⟨mul_nonneg hk.le hR.le,hπ⟩ h1,Real.cos_le_one _⟩
    · change u x∈Icc b 1
      simp [u,hx,hb1]
  · exact viscosity_super_locally_eq D (k^2) U u
      (fun x hx=>(show ∀ᶠ y in 𝓝 x,y∈D from hO.mem_nhds hx).mono
        fun y hy=>(hEq y (subset_closure hy)).symm) hU

theorem physicalPerron_subcritical_solution (D : Set E) (hO : IsOpen D) (hC : Convex ℝ D)
    (hQuad : HasPhysicalQuadraticBoundary D)
    (c : E) (R k : ℝ) (hR : 0<R) (hk : 0<k) (hRange : k*R<Real.pi/2)
    (hIn : ∀ x∈closure D,‖x-c‖≤R) :
    let b := Real.cos (k*R)
    let v := physicalPerronEnvelope D (k^2) b
    v∈physicalPerronFamily D (k^2) b ∧
      (∀ y∈closure D,y∉D → v y=b) ∧ LargestHessianViscositySolution D (k^2) v := by
  dsimp only
  obtain ⟨hb,hN⟩ := physicalPerron_subcritical_family D hO c R k hR hk hRange hIn
  obtain ⟨hv,hTrace⟩ := physicalPerron_envelope_member_of_quadratic D hO hC hQuad _ _
    (sq_pos_of_pos hk) hb hN
  exact ⟨hv,hTrace,hv.2.2,physicalPerron_envelope_sub_of_member D hO _ _
    (sq_pos_of_pos hk) hb hv⟩

#print axioms physicalPerron_subcritical_family
#print axioms physicalPerron_subcritical_solution
end
end Circumradius
