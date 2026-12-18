import MZResidueAngular
import MZResidueMeromorphic
import MZResidueRange
import Mathlib.LinearAlgebra.Matrix.PosDef

open Matrix Filter Set
open scoped Topology BigOperators Matrix.Norms.Elementwise ComplexOrder
namespace MZResidue
set_option maxHeartbeats 800000

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def probe (x : EuclideanSpace ℂ I) : Matrix I I ℂ →ₗ[ℂ] ℂ where
  toFun M := inner ℂ x (M.toEuclideanLin x)
  map_add' A B := by simp [inner_add_right]
  map_smul' c A := by simp [inner_smul_right]

theorem probe_detects (A : Matrix I I ℂ) (hA : A≠0) : ∃ x,probe x A≠0 := by
  by_contra! hs
  apply hA
  apply Matrix.toEuclideanLin.injective
  simp only [map_zero]
  apply (inner_map_self_eq_zero _).mp
  intro x
  rw [← inner_conj_symm]
  change star (probe x A)=0
  rw [hs,star_zero]

theorem residue_positive {A : Matrix I I ℂ}
    (h : ∀ x : EuclideanSpace ℂ I, 0≤(probe x A).re ∧ (probe x A).im=0) :
    A.PosSemidef := by
  constructor
  · apply Matrix.isHermitian_iff_isSymmetric.mpr
    apply (LinearMap.isSymmetric_iff_inner_map_self_real _).mpr
    intro x
    apply Complex.conj_eq_iff_im.mpr
    rw [←inner_conj_symm ((Matrix.toEuclideanLin A) x) x]
    change (star (probe x A)).im=0
    simpa using (h x).2
  · intro x
    have hx := h (WithLp.toLp 2 x)
    have he : probe (WithLp.toLp 2 x) A = star x ⬝ᵥ (A *ᵥ x) := by
      simp only [probe,LinearMap.coe_mk,AddHom.coe_mk,toEuclideanLin_apply_piLp_toLp,
        EuclideanSpace.inner_eq_star_dotProduct,WithLp.ofLp_toLp,dotProduct_comm]
    rw [←he,Complex.nonneg_iff]
    exact ⟨hx.1,hx.2.symm⟩

theorem positive_simple_inverse_residue (G : ℂ → Matrix I I ℂ)
    (analytic : ∀ i j,AnalyticAt ℂ (fun z => G z i j) 0)
    (singular : (G 0).det=0)
    (inv : ∀ z,0<z.re → (G z).det≠0)
    (positive : ∀ z,0<z.re → ∀ x : EuclideanSpace ℂ I, 0≤(probe x ((G z)⁻¹)).re) :
    ∃ R : ℂ → Matrix I I ℂ,
      AnalyticAt ℂ R 0 ∧ R 0≠0 ∧ (R 0).PosSemidef ∧
      (∀ᶠ z : ℂ in 𝓝[≠] 0, R z=z • ((G z)⁻¹)) ∧
      Set.range (R 0).mulVec = {a | (G 0) *ᵥ a=0} := by
  let F := fun z => (G z)⁻¹
  have hHor : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    · simpa using (Complex.continuous_ofReal.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0<t := ht
      change (t:ℂ)≠0
      exact_mod_cast ht'.ne'
  have hd : ∃ᶠ z in 𝓝 0, (G z).det≠0 := by
    apply (hHor.mono_right nhdsWithin_le_nhds).frequently
    have he : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), (G (t:ℂ)).det≠0 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0<t := ht
      exact inv t (by simpa using ht')
    exact he.frequently
  have hDet : ∀ᶠ z : ℂ in 𝓝[≠] 0, (G z).det≠0 := by
    -- The scalar isolated zero theorem applies to the determinant.
    exact (analytic_det analytic).eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (fun he => hd (he.mono (fun _ h => not_not_intro h)))
  have hF : MeromorphicAt F 0 := inverse_meromorphic analytic hd
  haveI : Nonempty I := by
    by_contra h
    letI : IsEmpty I := ⟨fun i => h ⟨i⟩⟩
    simp [Matrix.det_isEmpty] at singular
  have htop : meromorphicOrderAt F 0 ≠ ⊤ := by
    intro H
    obtain ⟨z,hzero,hdet⟩ := ((meromorphicOrderAt_eq_top_iff.mp H).and hDet).exists
    have hin := Matrix.nonsing_inv_mul (G z) (isUnit_iff_ne_zero.mpr hdet)
    change (G z)⁻¹=0 at hzero
    rw [hzero,zero_mul] at hin
    let i : I := Classical.choice inferInstance
    have he := congrArg (fun A : Matrix I I ℂ => A i i) hin
    simp at he
  obtain ⟨l,hl⟩ := WithTop.ne_top_iff_exists.mp htop
  obtain ⟨R,hRa,hRn,hloc⟩ := (meromorphicOrderAt_eq_int_iff hF).mp hl.symm
  have hneg : l<0 := by
    by_contra! hh
    let B := fun z : ℂ => z^(Int.toNat l) • R z
    have hB : ContinuousAt B 0 := by
      unfold B
      exact (continuousAt_id.pow _).smul hRa.continuousAt
    have HB : ∀ᶠ z : ℂ in 𝓝[≠] 0, B z * G z = 1 := by
      filter_upwards [hloc,hDet] with z hloc hz
      have hBz : B z=F z := calc
        _ = z ^ ((l.toNat:ℕ):ℤ) • R z := by unfold B; rw [zpow_natCast]
        _ = z ^ l • R z := by rw [Int.toNat_of_nonneg hh]
        _ = _ := by simpa only [sub_zero] using hloc.symm
      rw [hBz]
      exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hz)
    have hGc : ContinuousAt G 0 :=
      (AnalyticAt.pi (fun i => AnalyticAt.pi (analytic i))).continuousAt
    have hCon : ContinuousAt (fun z => B z * G z) 0 := by
      apply continuousAt_pi.2
      intro i
      apply continuousAt_pi.2
      intro j
      simp only [Matrix.mul_apply]
      apply tendsto_finset_sum
      intro k _
      exact (continuousAt_pi.1 (continuousAt_pi.1 hB i) k).tendsto.mul
        (continuousAt_pi.1 (continuousAt_pi.1 hGc k) j).tendsto
    exact (Matrix.det_ne_zero_of_left_inverse <| tendsto_nhds_unique_of_eventuallyEq
      hCon.continuousWithinAt tendsto_const_nhds HB) singular
  let m := (-l).toNat
  have hm : 1≤m := by dsimp [m]; omega
  have hml : -(m:ℤ)=l := by dsimp [m]; omega
  have hpole (x : EuclideanSpace ℂ I) (hx : probe x (R 0)≠0) :
      m=1 ∧ (probe x (R 0)).im=0 ∧ 0<(probe x (R 0)).re := by
    refine scalar_principal_order hm (fun z => probe x (F z)) (fun z => probe x (R z)) ?_ hx ?_ ?_
    · exact (LinearMap.continuous_of_finiteDimensional (probe x)).continuousAt.comp hRa.continuousAt
    · exact fun z hz => positive z hz x
    · filter_upwards [hloc] with z h
      change probe x (F z) = z^(-(m:ℤ))*probe x (R z)
      rw [h,sub_zero,←hml]
      simp [smul_eq_mul]
  obtain ⟨x,hx⟩ := probe_detects (R 0) hRn
  have hm1 := (hpole x hx).1
  have heq : ∀ᶠ z : ℂ in 𝓝[≠] 0, R z = z • ((G z)⁻¹) := by
    filter_upwards [hloc,self_mem_nhdsWithin] with z h hz
    have hl' : l=(-1:ℤ) := by rw [←hml,hm1]; norm_num
    change z≠0 at hz
    simp only [sub_zero,hl',_root_.zpow_neg_one] at h
    change R z = z • F z
    rw [h,smul_smul,mul_inv_cancel₀ hz,one_smul]
  refine ⟨R,hRa,hRn,residue_positive ?_,heq,?_⟩
  · intro x
    by_cases h : probe x (R 0)=0
    · simp [h]
    · have hp := hpole x h
      exact ⟨hp.2.2.le,hp.2.1⟩
  apply inverse_residue_range (fun i j => (analytic i j).differentiableAt)
  · exact fun i j => continuousAt_pi.1 (continuousAt_pi.1 hRa.continuousAt i) j
  · filter_upwards [heq,hDet] with z he hz
    rw [he,Matrix.mul_smul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hz)]
  · filter_upwards [heq,hDet] with z he hz
    rw [he,Matrix.smul_mul,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hz)]

end MZResidue
