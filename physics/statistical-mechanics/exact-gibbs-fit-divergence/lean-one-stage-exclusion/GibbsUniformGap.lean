import GibbsBondStrip
import GibbsUnique
open scoped BigOperators
open Filter Set Metric
namespace GibbsFit.Binary
variable {k : ℕ}
local notation "S" => @src k
local notation "T" => @dst k
local notation "A" => Block k → ℝ
theorem contrast_coercive_on_distinguished (r : A) (hr : Flow S T r)
    (hrp : ∀ e, 0 < r e) (Z : Submodule ℝ A)
    (hsep : ∀ f : Z, f ≠ 0 → ∃ q, Flow S T q ∧ mean q f.val ≠ mean r f.val) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : Z, f ≠ 0 → c * ‖f‖ ≤
      exactBinaryObjective r hr f.val + Real.log 2 := by
  have hnorm (f : Z) (hf : f ≠ 0) : ‖(‖f‖⁻¹ : ℝ) • f‖ = 1 := by
    change ‖(‖f.val‖⁻¹ : ℝ) • f.val‖ = 1
    have hfn : ‖f.val‖ ≠ 0 := norm_ne_zero_iff.mpr (fun h => hf (Subtype.ext h))
    rw [norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg f.val)) f.val, inv_mul_cancel₀ hfn]
  by_cases he : (sphere (0 : Z) 1).Nonempty
  swap
  · refine ⟨1,zero_lt_one,fun f hf => ?_⟩
    exact (he ⟨_,mem_sphere_zero_iff_norm.mpr (hnorm f hf)⟩).elim
  have hp (f : Z) (hf : f ∈ sphere (0 : Z) 1) : 0 < contrast S T r f.val := by
    have hne : f ≠ 0 := by intro h; simpa [h] using mem_sphere_zero_iff_norm.mp hf
    obtain ⟨w,hw,hdiff⟩ := hsep f hne
    obtain ⟨p,hp,-,hdec⟩ := full_support_strict_descent hr hrp hw hdiff
    linarith [contrast_lower S T r hr f.val p hp]
  obtain ⟨f₀,hf₀,hmin⟩ := (isCompact_sphere (0 : Z) 1).exists_isMinOn he
    ((contrast_continuous S T r hr).comp continuous_subtype_val).continuousOn
  let c := contrast S T r f₀.val
  refine ⟨c,hp f₀ hf₀,fun f hf => ?_⟩
  let x : Z := ‖f‖⁻¹ • f
  have hxn : x ∈ sphere (0 : Z) 1 := mem_sphere_zero_iff_norm.mpr (hnorm f hf)
  have hh : c ≤ contrast S T r x.val := hmin hxn
  have hx : x.val = ‖f‖⁻¹ • f.val := rfl
  rw [hx,contrast_smul S T r hr _ (inv_pos.mpr (norm_pos_iff.mpr hf))] at hh
  have hcb : c * ‖f‖ ≤ contrast S T r f.val := by
    have hh := mul_le_mul_of_nonneg_right hh (norm_nonneg f)
    refine hh.trans_eq ?_
    calc
      ‖f‖⁻¹ * contrast S T r f.val * ‖f‖ = (‖f‖⁻¹ * ‖f‖) * contrast S T r f.val := by ring
      _ = _ := by rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hf),one_mul]
  unfold exactBinaryObjective
  linarith [hcb,pressure_plus_mean_ge_contrast S T (source_surjective k) r hr f.val]

theorem exact_objective_continuous (r : A) (hr : Flow S T r) :
    Continuous (exactBinaryObjective r hr) := by
  unfold exactBinaryObjective
  apply ((pressure_lipschitz S T (source_surjective k) r hr).continuous.sub continuous_const).add
  unfold mean
  exact continuous_finset_sum _ (fun j _ => continuous_const.mul (continuous_apply j))

theorem stationary_minimizer_uniform_strip_gap (r : A) (hr : Flow S T r)
    (hrp : ∀ e, 0 < r e) (W : Submodule ℝ A) (u : W)
    (hu : ∀ f : W, exactBinaryObjective r hr u.val ≤ exactBinaryObjective r hr f.val)
    (L : A →ₗ[ℝ] ℝ) (hL : ∀ f : A, (∀ q, Flow S T q → mean q f = mean r f) → L f = 0)
    (B : ℝ) (hB : 0 ≤ B) (hBu : B < |L u.val|) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ f : W, |L f.val| ≤ B →
      exactBinaryObjective r hr u.val + γ ≤ exactBinaryObjective r hr f.val := by
  classical
  let N := nullDirections r W
  obtain ⟨U,hU⟩ := N.exists_isCompl
  let Z := U.map W.subtype
  have hse (f : Z) (hf : f ≠ 0) : ∃ q, Flow S T q ∧ mean q f.val ≠ mean r f.val := by
    by_contra! hh
    obtain ⟨u,hu,heq⟩ := Submodule.mem_map.mp f.property
    have hn : u ∈ N := by
      intro q hq
      change mean q u.val = mean r u.val
      have he : u.val = f.val := heq
      rw [he]
      exact hh q hq
    have hzero : u = 0 := by
      have hm : u ∈ N ⊓ U := ⟨hn,hu⟩
      rw [hU.inf_eq_bot] at hm
      simpa using hm
    apply hf
    apply Subtype.ext
    rw [← heq,hzero]
    rfl
  obtain ⟨c,hcp,hcc⟩ := contrast_coercive_on_distinguished r hr hrp Z hse
  let obj := exactBinaryObjective r hr
  let R : ℝ := (|obj u.val|+|Real.log 2|+1)/c + 1
  have hRp : 0 ≤ R := by dsimp only [R]; positivity
  let K : Set Z := closedBall (0:Z) R ∩ {z : Z | |L z.val| ≤ B}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le ((L.continuous_of_finiteDimensional.comp continuous_subtype_val).abs) continuous_const)
  have hn : K.Nonempty := ⟨0,⟨by simpa using hRp,by simpa using hB⟩⟩
  obtain ⟨z,hz,hzmin⟩ := hK.exists_isMinOn hn
    ((exact_objective_continuous r hr).comp continuous_subtype_val).continuousOn
  have zw : z.val ∈ W := by
    obtain ⟨y,_,hy⟩ := Submodule.mem_map.mp z.property
    rw [← hy]; exact y.property
  let P : W := ⟨z.val,zw⟩
  have hstrict : obj u.val < obj z.val := by
    apply lt_of_le_of_ne (hu P)
    intro hEq
    have hP (f : W) : exactBinaryObjective r hr P.val ≤ exactBinaryObjective r hr f.val :=
      hEq ▸ hu f
    obtain ⟨a,h,hh⟩ := minimizers_differ_by_vertex_coboundary r hr W u P hu hP
    have hphys (q : A) (hq : Flow S T q) : mean q (u.val-P.val) = mean r (u.val-P.val) := by
      have hp₁ := coboundary_mean_difference u.val P.val a h hh q hq
      have hp₂ := coboundary_mean_difference u.val P.val a h hh r hr
      unfold mean at *
      simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
      linarith
    have hsame := hL (u.val-P.val) hphys
    rw [map_sub,sub_eq_zero] at hsame
    have hz' := hz.2
    change |L P.val| ≤ B at hz'
    have hhB := hBu
    rw [hsame] at hhB
    exact (not_lt_of_ge hz') hhB
  let γ := min (obj z.val-obj u.val) 1
  have hγ : 0 < γ := lt_min (sub_pos.mpr hstrict) zero_lt_one
  refine ⟨γ,hγ,?_⟩
  intro f hf
  have hfNU : f ∈ N ⊔ U := by rw [hU.sup_eq_top]; trivial
  obtain ⟨n,hn',v,hv,hf'⟩ := Submodule.mem_sup.mp hfNU
  let y : Z := ⟨v.val,Submodule.mem_map.mpr ⟨v,hv,rfl⟩⟩
  have hnull : ∀ q, Flow S T q → mean q n.val=mean r n.val := hn'
  have hlast : f.val = y.val+n.val := by rw [← hf']; exact add_comm _ _
  have hEq : obj f.val = obj y.val := by
    unfold obj exactBinaryObjective
    rw [hlast,mean_add,pressure_add_flow_constant _ hr _ _ _ hnull]
    ring
  have hLy : |L y.val| ≤ B := by
    rw [hlast,map_add,hL _ hnull,add_zero] at hf
    exact hf
  rw [show exactBinaryObjective r hr f.val = obj f.val by rfl,hEq]
  by_cases hy : y ∈ closedBall (0:Z) R
  · have h := hzmin (show y ∈ K from ⟨hy,hLy⟩)
    change obj z.val ≤ obj y.val at h
    linarith [show γ ≤ obj z.val-obj u.val from min_le_left _ _]
  · have hnorm : R < ‖y‖ := lt_of_not_ge (fun hy' => hy (mem_closedBall_zero_iff.mpr hy'))
    have hy0 : y ≠ 0 := by intro he; rw [he,norm_zero] at hnorm; linarith
    have h := hcc y hy0
    have hrb := mul_lt_mul_of_pos_left hnorm hcp
    have h₁ : c*R = |obj u.val|+|Real.log 2|+1+c := by
      dsimp only [R]
      field_simp
    rw [h₁] at hrb
    change |obj u.val|+|Real.log 2|+1+c < c*‖y‖ at hrb
    exact le_of_lt (by
      have hle : γ ≤ 1 := min_le_right _ _
      linarith [le_abs_self (obj u.val),le_abs_self (Real.log 2)])
#print axioms stationary_minimizer_uniform_strip_gap
end GibbsFit.Binary
