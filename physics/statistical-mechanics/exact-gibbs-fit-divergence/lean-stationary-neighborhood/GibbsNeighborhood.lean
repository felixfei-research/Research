import GibbsContrastQ
open scoped BigOperators
open Filter Set MeasureTheory Metric
namespace GibbsFit.Binary
variable {k : ℕ}
local notation "S" => @src k
local notation "T" => @dst k
local notation "A" => Block k → ℝ
theorem contrast_real_coercivity_on_distinguished (r : A) (hr : Flow S T r)
    (hrp : ∀ e, 0 < r e) (Z : Submodule ℝ A)
    (hsep : ∀ f : Z, f ≠ 0 → ∃ q, Flow S T q ∧ mean q f.val ≠ mean r f.val) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : Z, f ≠ 0 → c * ‖f‖ ≤
      contrast S T r f.val := by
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
  exact hcb


theorem contrast_add_null (r : A) (f n : A)
    (hnull : ∀ p, Flow S T p → mean p n = mean r n) :
    contrast S T r (f+n)=contrast S T r f := by
  unfold contrast
  congr 1
  ext u
  simp only [mem_setOf_eq,mean_add]
  constructor
  · rintro ⟨p,hp,he⟩
    exact ⟨p,hp, by linarith [hnull p hp]⟩
  · rintro ⟨p,hp,he⟩
    exact ⟨p,hp, by linarith [hnull p hp]⟩

theorem expected_change_abs_le (r p f : A) :
    |mean r f-mean p f| ≤ (Fintype.card (Block k):ℝ)*‖r-p‖*‖f‖ := by
  classical
  have he : mean r f-mean p f = ∑ e, (r e-p e)*f e := by
    simp [mean,sub_mul,Finset.sum_sub_distrib]
  rw [he]
  calc
    _ ≤ ∑ e, |(r e-p e)*f e| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _e : Block k, ‖r-p‖*‖f‖ := by
      apply Finset.sum_le_sum
      intro e _
      rw [abs_mul]
      have h1 : |r e-p e| ≤ ‖r-p‖ := by
        exact (Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm (r-p) e)
      have h2 : |f e| ≤ ‖f‖ := by simpa using norm_le_pi_norm f e
      exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp;ring

theorem actual_cylinder_neighborhood_of_uniform_exclusion
    (r : A) (hr : Flow S T r) (hrp : ∀ e,0<r e)
    (W : Submodule ℝ A) (base : A) (test : W) (M δ : ℝ) (hM : 0≤M) (hδ : 0<δ)
    (hgap : ∀ f : W, quotientNorm (blockInteraction (f.val-base)) ≤ 2*M →
      exactBinaryObjective r hr test.val+δ ≤ exactBinaryObjective r hr f.val) :
    ∃ ε : ℝ, 0<ε ∧ ∀ q (hq : Flow S T q), ‖q-r‖<ε →
      ∀ f : W, quotientNorm (blockInteraction (f.val-base)) ≤ 2*M →
      exactBinaryObjective q hq test.val+δ/2 ≤ exactBinaryObjective q hq f.val := by
  classical
  let N := nullDirections r W
  obtain ⟨U,hU⟩ := N.exists_isCompl
  let Z := U.map W.subtype
  have hse (f : Z) (hf : f ≠ 0) : ∃ q, Flow S T q ∧ mean q f.val ≠ mean r f.val := by
    by_contra! hh
    obtain ⟨v,hv,heq⟩ := Submodule.mem_map.mp f.property
    have hn : v ∈ N := by
      intro q hq
      change mean q v.val = mean r v.val
      have he : v.val = f.val := heq
      rw [he]
      exact hh q hq
    have hz : v=0 := by
      have hm : v ∈ N ⊓ U := ⟨hn,hv⟩
      rw [hU.inf_eq_bot] at hm
      simpa using hm
    apply hf
    apply Subtype.ext
    rw [← heq,hz]
    rfl
  obtain ⟨c,hc,hco⟩ := contrast_real_coercivity_on_distinguished r hr hrp Z hse
  let B : ℝ := 4*M+2*‖base‖
  have hB : 0≤B := by dsimp [B]; positivity
  let D : ℝ := (Fintype.card (Block k):ℝ)*(B/c+‖test.val‖+1)
  have hD : 0<D := by
    have hn : (0:ℝ)<Fintype.card (Block k) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Block k))
    dsimp only [D]
    positivity
  let ε := δ/(2*D)
  have hε : 0<ε := by dsimp [ε]; positivity
  refine ⟨ε,hε,fun q hq hnear f hQ => ?_⟩
  have hfNU : f ∈ N ⊔ U := by rw [hU.sup_eq_top]; trivial
  obtain ⟨n,hn,v,hv,hfv⟩ := Submodule.mem_sup.mp hfNU
  let y : Z := ⟨v.val,Submodule.mem_map.mpr ⟨v,hv,rfl⟩⟩
  have hnull : ∀ p, Flow S T p → mean p n.val=mean r n.val := hn
  have hEq : f.val=y.val+n.val := by rw [← hfv]; exact add_comm _ _
  have hcontrast : contrast S T r y.val ≤ B := by
    have h := contrast_diff S T r hr f.val (f.val-base)
    rw [sub_sub_cancel] at h
    have hQ' := contrast_le_physical_quotient r hr (f.val-base)
    have he : contrast S T r f.val = contrast S T r y.val :=
      (congrArg (contrast S T r) hEq).trans (contrast_add_null r y.val n.val hnull)
    rw [he] at h
    dsimp only [B]
    linarith
  have hy : ‖y.val‖ ≤ B/c := by
    by_cases hy0 : y=0
    · simp [hy0,div_nonneg hB hc.le]
    · have hh := (hco y hy0).trans hcontrast
      change c*‖y.val‖ ≤ B at hh
      apply (le_div_iff₀ hc).2
      simpa [mul_comm] using hh
  have hObj (s : A) (hs : Flow S T s) :
      exactBinaryObjective s hs f.val = exactBinaryObjective s hs y.val := by
    unfold exactBinaryObjective
    rw [hEq,pressure_add_flow_constant s hs _ _ _ hnull,mean_add,hnull s hs]
    ring
  have hpressure (g : A) : pressure S T (source_surjective k) r hr g =
    pressure S T (source_surjective k) q hq g :=
    tendsto_nhds_unique (pressure_tendsto S T (source_surjective k) r hr g)
      (pressure_tendsto S T (source_surjective k) q hq g)
  have hn1 : ‖q-r‖ < δ/(2*D) := hnear
  have hh : ((Fintype.card (Block k):ℝ)*‖q-r‖*‖y.val‖) +
      ((Fintype.card (Block k):ℝ)*‖q-r‖*‖test.val‖) < δ/2 := by
    have hk : 0≤(Fintype.card (Block k):ℝ) := by positivity
    have h₁ : (Fintype.card (Block k):ℝ)*‖q-r‖*‖y.val‖ ≤
        (Fintype.card (Block k):ℝ)*‖q-r‖*(B/c) :=
      mul_le_mul_of_nonneg_left hy (mul_nonneg hk (norm_nonneg _))
    have h₂ : ‖q-r‖*D < δ/2 := by
      have h := (lt_div_iff₀ (show 0<2*D by positivity)).mp hn1
      nlinarith
    have h₃ : (Fintype.card (Block k):ℝ)*‖q-r‖ ≤
        (Fintype.card (Block k):ℝ)*‖q-r‖ + (Fintype.card (Block k):ℝ)*‖q-r‖ := by
      linarith [mul_nonneg hk (norm_nonneg (q-r))]
    dsimp only [D] at h₂
    nlinarith
  have h₁ := (abs_le.mp (expected_change_abs_le q r y.val)).1
  have h₂ := (abs_le.mp (expected_change_abs_le q r test.val)).2
  have h := hgap f hQ
  rw [hObj r hr] at h
  rw [hObj q hq]
  unfold exactBinaryObjective at h ⊢
  rw [← hpressure test.val,← hpressure y.val]
  linarith
#print axioms actual_cylinder_neighborhood_of_uniform_exclusion
end GibbsFit.Binary
