import CircumradiusDirichletCapParametersDraft

namespace Circumradius
open Set Filter Metric
open scoped Topology InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

def CapParameters.boundConstant {n x₀ c : E} {R k0 : ℝ} (P : CapParameters n x₀ c R k0) : ℝ :=
    (P.s0^(P.α*(1/2))*P.w0^(1-P.α))⁻¹

set_option maxHeartbeats 2100000 in
theorem subsolutions_explicit_cap_bound {n x₀ c : E} {R k0 : ℝ} (P : CapParameters n x₀ c R k0)
    (hn : ‖n‖=1) {D : Set E} (hD : IsOpen D) (hK : IsCompact (closure D))
    (hIn : ∀ x∈closure D,0 ≤ inwardCoordinate n x₀ x ∧ ‖x-c‖≤R)
    (μ : ℝ) (hμ : μ≤P.lam) (U : E→ℝ) (hU : ContinuousOn U (closure D))
    (hS : LargestHessianViscositySub D μ U) (hU1 : ∀ x∈closure D,U x≤1)
    (h0 : ∀ x∈closure D, x∉D → U x=0) :
    ∀ x∈closure D, 0 < inwardCoordinate n x₀ x → inwardCoordinate n x₀ x<P.s0 →
      U x≤P.boundConstant*(2*inwardCoordinate n x₀ x)^(P.α*(1/2)) := by
  intro x hx hxs hxs'
  let s := inwardCoordinate n x₀
  let δ := s x
  let η := P.α*(1/2)
  let w := capWeight n c P.θ P.k
  let b := capBarrier n x₀ c P.θ P.k P.α (1/2) δ
  let C := P.boundConstant
  let K := closure D ∩ {y | s y≤P.s0}
  have hsC : Continuous s := by
    change Continuous (fun y=>innerSL ℝ n (y-x₀))
    fun_prop
  have hKC : IsCompact K := hK.inter_right (isClosed_le hsC continuous_const)
  have hxK : x∈K := ⟨hx,hxs'.le⟩
  have hη : 0<η := mul_pos P.hα.1 (by norm_num)
  have h1α : 0<1-P.α := sub_pos.mpr P.hα.2
  have hC : 0<C := by
    unfold C CapParameters.boundConstant
    exact inv_pos.mpr (mul_pos (Real.rpow_pos_of_pos P.hs0 _) (Real.rpow_pos_of_pos P.hw0 _))
  have hb0 (y : E) (hy : y∈K) : 0<b y := by
    have hh := P.hRange y (hIn y hy.1).2 hy.2
    exact mul_pos (Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos (hIn y hy.1).1 hxs) _)
      (Real.rpow_pos_of_pos (P.hw0.trans_le hh.2.1) _)
  have hbC : ContinuousOn b K := by
    intro y hy
    have he : 0<s y+δ := add_pos_of_nonneg_of_pos (hIn y hy.1).1 hxs
    have ww : 0<w y := P.hw0.trans_le (P.hRange y (hIn y hy.1).2 hy.2).2.1
    change ContinuousWithinAt (fun z=>(s z+δ)^η*(w z)^(1-P.α)) K y
    exact ((hsC.continuousAt.add continuousAt_const).rpow_const (.inl he.ne')).continuousWithinAt.mul
      (((capWeight_contDiffAt n c y P.θ P.k hn P.hθ.ne').continuousAt).rpow_const (.inl ww.ne')).continuousWithinAt
  have hB (y : E) (hy : y∈K) (hy' : y∉interior K ∨ y∉D) : U y≤C*b y := by
    by_cases hDy : y∈D
    · have hh : s y=P.s0 := by
        apply le_antisymm hy.2
        by_contra! hh
        have ho : IsOpen (D∩{z | s z<P.s0}) := hD.inter (isOpen_lt hsC continuous_const)
        have hsub : D∩{z | s z<P.s0}⊆K := fun z hz=>⟨subset_closure hz.1,(show s z<P.s0 from hz.2).le⟩
        have hnear : D∩{z | s z<P.s0} ∈ 𝓝 y := ho.mem_nhds ⟨hDy,hh⟩
        have hi : y∈interior K := mem_interior_iff_mem_nhds.mpr (mem_of_superset hnear hsub)
        exact hy'.elim (fun h=>h hi) (fun h=>h hDy)
      have hlow : P.s0^η*P.w0^(1-P.α)≤b y := by
        refine mul_le_mul (Real.rpow_le_rpow P.hs0.le ?_ hη.le)
          (Real.rpow_le_rpow P.hw0.le (P.hRange y (hIn y hy.1).2 hy.2).2.1 h1α.le)
          (Real.rpow_nonneg P.hw0.le _) (Real.rpow_nonneg (by linarith) _)
        linarith [hh,hxs]
      apply (hU1 y hy.1).trans
      have hE : C*(P.s0^η*P.w0^(1-P.α))=1 :=
        inv_mul_cancel₀ (mul_pos (Real.rpow_pos_of_pos P.hs0 _) (Real.rpow_pos_of_pos P.hw0 _)).ne'
      rw [←hE]
      exact mul_le_mul_of_nonneg_left hlow hC.le
    · rw [h0 y hy.1 hDy]
      exact mul_nonneg hC.le (hb0 y hy).le
  have hStrict (y : E) (hy : y∈interior K) (_ : y∈D) (e : E) (he : ‖e‖=1) :
      ContDiffAt ℝ 2 b y ∧ deriv (deriv (fun t : ℝ=>b (y+t • e))) 0+μ*b y<0 := by
    have hyK := interior_subset hy
    have hs' := (hIn y hyK.1).1
    obtain ⟨hCd,hlt⟩ := capBarrier_strict_curvature n x₀ c y e P.θ P.k P.α (1/2) δ P.lam
      hn he P.hθ.ne' P.hk P.hα (add_pos_of_nonneg_of_pos hs' hxs)
      (P.hRange y (hIn y hyK.1).2 hyK.2).1 (P.hNormal (s y) δ hs' hyK.2 hxs hxs') P.hTangent
    exact ⟨hCd,lt_of_le_of_lt (add_le_add_left (mul_le_mul_of_nonneg_right hμ (hb0 y hyK).le) _) hlt⟩
  have hBnd := subsolution_cap_barrier_comparison hKC ⟨x,hxK⟩ hD (hU.mono inter_subset_left) hbC hb0 hC.le hS
    hB (fun y hy hyD=> (hStrict y hy hyD n hn).1) (fun y hy hyD e he=>(hStrict y hy hyD e he).2) x hxK
  apply hBnd.trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  change (s x+δ)^η*w x^(1-P.α)≤(2*s x)^η
  have hw := (P.hRange x (hIn x hx).2 hxs'.le).2
  have hww := Real.rpow_le_one (P.hw0.le.trans hw.1) hw.2 h1α.le
  rw [show s x+δ=2*s x by dsimp [δ]; ring]
  exact mul_le_of_le_one_right (Real.rpow_nonneg (by linarith : 0≤2*s x) _) hww

#print axioms subsolutions_explicit_cap_bound
end
end Circumradius
