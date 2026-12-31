import CircumradiusGaugeQuadratic

namespace Circumradius
open Set Filter Metric
open scoped Topology InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

theorem viscosity_sub_locally_eq (D : Set E) (μ : ℝ) (u v : E→ℝ)
    (hEq : ∀ x∈D, u =ᶠ[𝓝 x] v)
    (h : LargestHessianViscositySub D μ u) :
    LargestHessianViscositySub D μ v := by
  intro x hx φ hφ hT
  have hE := hEq x hx
  have hEx := hE.self_of_nhds
  obtain ⟨e,he,h0⟩ := h x hx φ hφ ⟨hEx.trans hT.1,
    (hT.2.and hE).mono fun y hy=>hy.2.le.trans hy.1⟩
  exact ⟨e,he,by rw [←hEx];exact h0⟩

set_option maxHeartbeats 2300000 in
theorem physicalPerron_normalized_solution (D : Set E) (hO : IsOpen D) (hC : Convex ℝ D)
    (hK : IsCompact (closure D)) (hN : D.Nonempty) (hQuad : HasPhysicalQuadraticBoundary D)
    (c : E) (R k : ℝ) (hR : 0<R) (hk : 0<k) (hRange : k*R<Real.pi/2)
    (hIn : ∀ x∈closure D,‖x-c‖≤R) :
    ∃ (U : E→ℝ) (β : ℝ), ContinuousOn U (closure D) ∧ (∀ x,U x∈Icc (0:ℝ) 1) ∧
      (∃ x∈D,U x=1) ∧ 0<β ∧ β≤1 ∧ (∀ x∈D,0<U x) ∧
      (∀ x∈closure D,x∉D → U x=β) ∧ LargestHessianViscositySolution D (k^2) U ∧
      (∀ (q : E→ℝ) (a : ℝ), 0<a → ContDiff ℝ 2 q → (∀ z∈closure D,0≤q z) →
        (∀ z e : E,‖e‖=1 → deriv (deriv (fun t : ℝ=>q (z+t • e))) 0= -a) →
        ∀ y∈closure D,U y≤β+k^2/a*q y) := by
  classical
  let b := Real.cos (k*R)
  let v := physicalPerronEnvelope D (k^2) b
  have hb : 0<b := (physicalPerron_subcritical_family D hO c R k hR hk hRange hIn).1
  obtain ⟨hv,hTrace,hSol⟩ := physicalPerron_subcritical_solution D hO hC hQuad c R k hR hk hRange hIn
  obtain ⟨x,hx,hxmax⟩ := hK.exists_isMaxOn (hN.mono subset_closure) hv.1
  let M := v x
  have hM : 0<M := hb.trans_le (hv.2.1 x).1
  have hM1 : M≤1 := (hv.2.1 x).2
  have hUnit : ∃ e : E,‖e‖=1 := by
    obtain ⟨e,he⟩ := (NormedSpace.sphere_nonempty (x:=(0:E)) (r:=1)).mpr (by norm_num)
    exact ⟨e,by simpa [mem_sphere,dist_eq_norm] using he⟩
  have hlt (y : E) (hy : y∈D) : b<v y :=
    viscosity_super_constant_contact D (k^2) b (sq_pos_of_pos hk) hb v hSol.1 y hy hUnit
      (.of_forall fun z=>(hv.2.1 z).1)
  have hxD : x∈D := by
    by_contra hn
    obtain ⟨y,hy⟩ := hN
    exact ((hlt y hy).trans_le (hxmax (subset_closure hy))).ne' (hTrace x hx hn)
  let β := b/M
  let V := fun y=>v y/M
  let U := (closure D).indicator V
  have hβ : 0<β := div_pos hb hM
  have hβ1 : β≤1 := (div_le_one hM).mpr (hv.2.1 x).1
  have hEq (y : E) (hy : y∈closure D) : U y=V y := indicator_of_mem hy _
  have hUBd (y : E) : U y∈Icc (0:ℝ) 1 := by
    by_cases hy : y∈closure D
    · rw [hEq y hy]
      exact ⟨div_nonneg (hb.le.trans (hv.2.1 y).1) hM.le,(div_le_one hM).mpr (hxmax hy)⟩
    · simp [U,indicator_of_notMem hy]
  have hVC : ContinuousOn V (closure D) := hv.1.div_const M
  have hVS : LargestHessianViscositySolution D (k^2) V := by
    simpa [V,div_eq_inv_mul] using viscosity_solution_positive_rescale D (k^2) M⁻¹
      (inv_pos.mpr hM) v hSol
  have hEv (y : E) (hy : y∈D) : V =ᶠ[𝓝 y] U :=
    (show ∀ᶠ z in 𝓝 y,z∈D from hO.mem_nhds hy).mono fun z hz=>(hEq z (subset_closure hz)).symm
  have hUS : LargestHessianViscositySolution D (k^2) U := ⟨
    viscosity_super_locally_eq D (k^2) V U hEv hVS.1,
    viscosity_sub_locally_eq D (k^2) V U hEv hVS.2⟩
  refine ⟨U,β,hVC.congr hEq,hUBd,⟨x,hxD,?_⟩,hβ,hβ1,?_,?_,hUS,?_⟩
  · rw [hEq x hx]
    exact div_self hM.ne'
  · intro y hy
    rw [hEq y (subset_closure hy)]
    exact div_pos (hb.trans (hlt y hy)) hM
  · intro y hy hyD
    rw [hEq y hy]
    change v y/M=b/M
    exact congrArg (fun t : ℝ=>t/M) (hTrace y hy hyD)
  · intro q a ha hq hq0 hqD y hy
    let A := k^2*M/a
    have hA : 0≤A := by dsimp [A]; positivity
    have hCap : k^2*M≤A*a := by dsimp [A];rw [div_mul_cancel₀ _ ha.ne']
    have hBound := physicalPerron_envelope_boundary_control D hO (k^2) b A a M (sq_nonneg _) hA hCap
      v q hv (fun z hz=>hxmax (subset_closure hz)) hq hq0 hqD y hy
    rw [hEq y hy]
    change v y/M≤b/M+k^2/a*q y
    apply (div_le_iff₀ hM).mpr
    have hEq' : (b/M+k^2/a*q y)*M=b+A*q y := by
      dsimp [A];field_simp [hM.ne',ha.ne']
    rw [hEq']
    exact hBound

#print axioms viscosity_sub_locally_eq
#print axioms physicalPerron_normalized_solution
end
end Circumradius
