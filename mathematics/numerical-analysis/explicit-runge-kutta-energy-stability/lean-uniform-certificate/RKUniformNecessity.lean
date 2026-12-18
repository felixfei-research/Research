import RKStrictGram
import RKGramDual

open Set Metric MeasureTheory Filter
namespace RKUniform
open RKCertificateDual
open scoped Matrix BigOperators InnerProductSpace ContDiff Topology
noncomputable section
variable {n : ℕ}

theorem q_on_actual_gram {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : Tableau n) (ρ : ℝ) (e : Edges A) (p : Fin n → H) :
    frobenius (q A ρ e) (gram p) =
      (ρ * ‖rayStageVec A p e.val.1-rayStageVec A p e.val.2‖)^2 -
        ‖p e.val.1-p e.val.2‖^2 := by
  rw [frobenius_gram_pairing,q_pairing,mul_pow]
  simp [rowDiff,rayStageVec,sub_smul,Finset.sum_sub_distrib]

theorem strict_gram_exists_for_reduced (A : Tableau n) (hred : ReducedKeys A) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ G : Matrix (Fin n) (Fin n) ℝ, G.PosSemidef ∧ ∀ e, 0 < frobenius (q A ρ e) G := by
  obtain ⟨p,hp,hstrict⟩ := strict_stage_witness_existing (H:=EuclideanSpace ℝ (Fin n)) A hred ρ hρ (by simp)
  refine ⟨gram p,gram_psd p,fun e => ?_⟩
  have hh := hstrict e.val.1 e.val.2 (ne_of_lt e.property.1) e.property.2
  simp only [dist_eq_norm] at hh
  rw [q_on_actual_gram]
  have h0 : 0 ≤ ‖p e.val.1-p e.val.2‖ := norm_nonneg _
  have h1 : 0 < ρ * ‖rayStageVec A p e.val.1-rayStageVec A p e.val.2‖ :=
    lt_of_le_of_lt h0 hh
  change ‖p e.val.1-p e.val.2‖ < ρ * ‖rayStageVec A p e.val.1-rayStageVec A p e.val.2‖ at hh
  nlinarith [mul_pos (sub_pos.mpr hh) (add_pos_of_pos_of_nonneg h1 h0)]

theorem fixed_step_counterexample_of_strict_gram
    (A : Tableau n) (ρ : ℝ) (hρ : 0<ρ) (t h : ℝ) (hh : 0<h)
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosSemidef)
    (hstrict : ∀ e, 0 < frobenius (q A ρ e) G) (r : Fin n → ℝ) (hr : ∀ i, r i≤0)
    (hbad : 0 < 2*h*(∑ i,A.b i*r i)-h^2*frobenius (uniformM A) G) :
    ∃ f : ℝ × EuclideanSpace ℝ (Option (Fin n)) → EuclideanSpace ℝ (Option (Fin n)),
      ∃ u : EuclideanSpace ℝ (Option (Fin n)), ‖u‖=1 ∧ ContDiff ℝ ∞ f ∧
      (∀ s x, ⟪x,f (s,x)⟫_ℝ ≤ 0) ∧
      (∀ s x y, ‖f (s,x)-f (s,y)‖ ≤ (ρ/h)*‖x-y‖) ∧
      ‖u‖ < ‖step A t h u (fun s x => f (s,x))‖ := by
  obtain ⟨u,p,hu,huo,he⟩ := gram_with_unit_of_psd G hG
  let H := EuclideanSpace ℝ (Option (Fin n))
  borelize H
  have hρh : 0<ρ/h := div_pos hρ hh
  have hstep (i j : Fin n) (hne : i≠j) (hc : A.c i=A.c j) :
      ‖p i-p j‖ < (ρ/h)*‖h • (rayStageVec A p i-rayStageVec A p j)‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hh,← mul_assoc,div_mul_cancel₀ _ (ne_of_gt hh)]
    have haux (e : Edges A) : ‖p e.val.1-p e.val.2‖ <
        ρ*‖rayStageVec A p e.val.1-rayStageVec A p e.val.2‖ := by
      have hh := hstrict e
      rw [← he,q_on_actual_gram] at hh
      nlinarith [norm_nonneg (p e.val.1-p e.val.2),mul_nonneg hρ.le
        (norm_nonneg (rayStageVec A p e.val.1-rayStageVec A p e.val.2))]
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact haux ⟨(i,j),hlt,hc⟩
    · simpa only [norm_sub_rev (p j) (p i),norm_sub_rev (rayStageVec A p j) (rayStageVec A p i)]
        using haux ⟨(j,i),hlt,hc.symm⟩
  have hbad' : 0 < 2*h*(∑ i,A.b i*r i)-h^2*pairing (uniformM A) p := by
    rw [← frobenius_gram_pairing,he]
    exact hbad
  obtain ⟨f,hfs,hF,hLip,hg⟩ := strict_gram_vectors_grow_actual_step
    (Measure.addHaar : Measure H) A t h (ρ/h) hh hρh u p r hu huo hr hstep hbad'
  exact ⟨f,u,hu,hfs,hF,hLip,hg⟩

def ActualUniform (A : Tableau n) (ρ : ℝ) : Prop :=
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (t h L : ℝ) (u : H) (f : ℝ → H → H),
    0 ≤ h → 0 ≤ L → h*L ≤ ρ →
    (∀ s x, ⟪x,f s x⟫_ℝ ≤ 0) →
    (∀ s x y, ‖f s x-f s y‖ ≤ L*‖x-y‖) →
    ‖step A t h u f‖ ≤ ‖u‖

theorem exact_uniform_criterion_for_reduced (A : Tableau n) (hred : ReducedKeys A)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ActualUniform A ρ ↔ (∀ i, 0 ≤ A.b i) ∧
      ∃ γ : Edges A → ℝ, (∀ e, 0 ≤ γ e) ∧ (certificate A ρ γ).PosSemidef := by
  classical
  constructor
  · intro hs
    obtain ⟨G₀,hG₀,hStrict⟩ := strict_gram_exists_for_reduced A hred ρ hρ
    have hNo (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosSemidef)
        (hStr : ∀ e, 0 < frobenius (q A ρ e) G) (r : Fin n → ℝ) (hr : ∀ i, r i≤0) :
        2*(∑ i,A.b i*r i) - frobenius (uniformM A) G ≤ 0 := by
      by_contra! hp
      obtain ⟨f,u,_,_,hSem,hL,hGrowth⟩ :=
        fixed_step_counterexample_of_strict_gram A ρ hρ 0 1 zero_lt_one G hG hStr r hr (by simpa using hp)
      exact (not_lt_of_ge (hs _ 0 1 ρ u (fun s x => f (s,x)) (by norm_num) hρ.le (by simp) hSem
        (fun s x y => by simpa using hL s x y))) hGrowth
    have hb (i : Fin n) : 0 ≤ A.b i := by
      by_contra! hbi
      let s : ℝ := (|frobenius (uniformM A) G₀|+1)/A.b i
      have hn : s ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by positivity) hbi.le
      let r (j : Fin n) := if j=i then s else 0
      have hr (j) : r j≤0 := by dsimp [r]; split_ifs <;> simp [hn]
      have he : (∑ j,A.b j*r j) = A.b i*s := by simp [r,mul_ite]
      have hmul : A.b i*s=|frobenius (uniformM A) G₀|+1 := by
        dsimp [s]; field_simp [ne_of_lt hbi]
      have hh := hNo G₀ hG₀ hStrict r hr
      rw [he,hmul] at hh
      linarith [le_abs_self (frobenius (uniformM A) G₀),abs_nonneg (frobenius (uniformM A) G₀)]
    refine ⟨hb,certificate_from_nonnegative_gram A ρ G₀ hG₀ hStrict ?_⟩
    intro G hG hq
    by_contra! hneg
    have hlin : Continuous (fun δ : ℝ => frobenius (uniformM A) G +
      δ*frobenius (uniformM A) G₀) := by fun_prop
    have h0 : frobenius (uniformM A) G + 0*frobenius (uniformM A) G₀ < 0 := by simpa
    have ht : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0),
      frobenius (uniformM A) G+δ*frobenius (uniformM A) G₀<0 :=
      mem_nhdsWithin_of_mem_nhds (hlin.continuousAt.eventually (Iio_mem_nhds h0))
    have hb' : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), 0<δ ∧
      frobenius (uniformM A) G+δ*frobenius (uniformM A) G₀<0 := by
      filter_upwards [self_mem_nhdsWithin,ht] with δ hd ht; exact ⟨hd,ht⟩
    obtain ⟨δ,hδ,hneg'⟩ := hb'.exists
    let G' := G + δ • G₀
    have hfrob (M : Matrix (Fin n) (Fin n) ℝ) :
        frobenius M G' = frobenius M G + δ*frobenius M G₀ := by
      unfold RKCertificateDual.frobenius G'
      simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib]
      congr 1
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      ring
    have hG' : G'.PosSemidef := hG.add (hG₀.smul hδ.le)
    have hStr (e) : 0 < frobenius (q A ρ e) G' := by
      rw [hfrob]
      exact add_pos_of_nonneg_of_pos (hq e) (mul_pos hδ (hStrict e))
    have hcontr := hNo G' hG' hStr (fun _ => 0) (fun _ => le_rfl)
    simp [hfrob] at hcontr
    linarith
  · rintro ⟨hb,γ,hγ,hS⟩ H _ _ _ t h L u f hh hL hcfl hSem hLip
    exact sufficient A ρ t h L u f hρ hh hL hcfl hb hSem hLip γ hγ hS
#print axioms exact_uniform_criterion_for_reduced
end
end RKUniform
#print axioms RKUniform.fixed_step_counterexample_of_strict_gram
