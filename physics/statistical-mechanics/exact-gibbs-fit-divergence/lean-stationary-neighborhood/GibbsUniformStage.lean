import GibbsStageFit
open scoped BigOperators
open Filter Set
namespace GibbsFit.Binary
variable {k : ℕ}
local notation "A" => Block k → ℝ
theorem exact_one_stage_uniform_pressure_margin_fixed_size (rflow : A)
    (hflow : Flow (@src k) (@dst k) rflow)
    (W Aminus : A) (r : Fin (k+1)) (θ a M C γ : ℝ)
    (hr : 2*(r.val:ℤ)+1 < ((k+1:ℕ):ℤ))
    (hW : ShortBlock r.val W) (hA : ShortBlock r.val Aminus)
    (ha : 0<a) (hM : 0<M)
    (hQ : quotientNorm (blockInteraction (stageResidual W Aminus r θ a M)) ≤ 2*M)
    (hbase : ∀ n (i : Fin (n+k+1)) (u : Fin (n+k+1)→Bool),
      cyclicEnergy (Aminus+a • bond r) (flip i u)-cyclicEnergy (Aminus+a • bond r) u ≤ C)
    (hRare : mean rflow wholeWordPenalty ≤
      (logistic (C+20*M))^(k+1)/((k+1:ℕ):ℝ))
    (hgap : |θ| ≤ a/2 → exactBinaryObjective rflow hflow (Aminus+a • bond r)+γ ≤
      exactBinaryObjective rflow hflow (W+θ • bond r))
    :
    exactBinaryObjective rflow hflow ((Aminus+a • bond r)+(16*M) • wholeWordPenalty) + (γ-24*M*((logistic (C+20*M))^(k+1)/((k+1:ℕ):ℝ))) ≤
      exactBinaryObjective rflow hflow (W+θ • (bond r+(16*M/a) • wholeWordPenalty)) := by
  let p := W+θ • bond r
  let base := Aminus+a • bond r
  let t := 16*M*θ/a
  let b := (logistic (C+20*M))^(k+1)/((k+1:ℕ):ℝ)
  obtain ⟨ht,hth⟩ := exact_stage_coeff_bound W Aminus r θ a M hr hW hA ha hM hQ
  have hp : W+θ • (bond r+(16*M/a) • wholeWordPenalty) = p+t • wholeWordPenalty := by
    funext e
    dsimp [p,t]; ring
  have hQr : quotientNorm (blockInteraction (p+t • wholeWordPenalty-base)) ≤ 2*M := by
    unfold stageResidual at hQ
    rw [hp] at hQ
    exact hQ
  have hb : 0≤b := by dsimp [b]; exact div_nonneg (pow_nonneg (logistic_pos _).le _) (by positivity)
  have hR₀ : 0 ≤ mean rflow wholeWordPenalty := by
    unfold mean
    apply Finset.sum_nonneg
    intro e _
    apply mul_nonneg (hflow.1 e)
    unfold wholeWordPenalty
    split <;> positivity
  have hJ := periodic_pressure_rareWord_lower rflow hflow p t (C+20*M)
    (fun n i u _ => local_strip_flip_from_stage_quotient base p t M C ht hQr hbase n i u)
  change exactBinaryObjective rflow hflow p + t*mean rflow wholeWordPenalty - max t 0*b ≤ _ at hJ
  have hupper := periodic_pressure_nonnegative_word_upper rflow hflow base (16*M)
    (by positivity)
  have hR : mean rflow wholeWordPenalty ≤ b := hRare
  have hlow : -(8*M)*b ≤ t*mean rflow wholeWordPenalty - max t 0*b := by
    by_cases hh : 0≤t
    · rw [max_eq_left hh]
      have he : t*mean rflow wholeWordPenalty-t*b = -(t*(b-mean rflow wholeWordPenalty)) := by ring
      rw [he,neg_mul,neg_le_neg_iff]
      have ht' : t ≤ 8*M := (le_abs_self t).trans ht
      have hb' : b-mean rflow wholeWordPenalty ≤ b := by linarith
      exact mul_le_mul ht' hb' (by linarith) (by positivity)
    · rw [max_eq_right (le_of_not_ge hh),zero_mul,sub_zero]
      have ht' : -(8*M)≤t := (abs_le.mp ht).1
      calc
        _ ≤ -(8*M)*mean rflow wholeWordPenalty := mul_le_mul_of_nonpos_left hR (by linarith)
        _ ≤ _ := mul_le_mul_of_nonneg_right ht' hR₀
  have hR' := mul_le_mul_of_nonneg_left hR (show 0 ≤ 16*M by positivity)
  rw [hp]
  have hh := hgap hth
  change _ ≤ exactBinaryObjective rflow hflow (p+t • wholeWordPenalty)
  nlinarith

theorem actual_finite_stage_exclusion_uniform_thermal_target
    (Aminus : A) (r : Fin (k+1)) (hr : 0<r.val) (R : ℕ) (hR : R<r.val)
    (W : Submodule ℝ A) (hAm : Aminus ∈ W) (hW : ∀ w : W, ShortBlock R w.val)
    (a M : ℝ) (ha : 0<a) (hM : 0<M) :
    ∃ (d : ℕ) (p : Block (k+d)→ℝ) (hp : Flow (@src (k+d)) (@dst (k+d)) p)
      (F : Ultrafilter ℕ) (δ : ℝ), 0<δ ∧ (F:Filter ℕ)≤atTop ∧ (∀ e,0<p e) ∧
      Tendsto (fun n => profileSeq (Aminus+a • bond r) n d) (F:Filter ℕ) (nhds p) ∧
      let L := liftBlock (show k≤k+d by omega)
      let b := Fin.castLE (Nat.succ_le_succ (show k≤k+d by omega)) r
      ∀ w : W, ∀ θ : ℝ,
        quotientNorm (blockInteraction (stageResidual (L w.val) (L Aminus) b θ a M)) ≤ 2*M →
        exactBinaryObjective p hp ((L Aminus+a • bond b)+(16*M) • wholeWordPenalty)+δ ≤
          exactBinaryObjective p hp (L w.val+θ • (bond b+(16*M/a) • wholeWordPenalty)) := by
  classical
  let A₀ := Aminus+a • bond r
  let C := 2*(blockInteraction A₀).normB
  obtain ⟨p,F,hF,hlim⟩ := exists_compact_thermal_profile A₀
  have hbase0 : Tendsto (fun n => periodicGibbsFlow A₀ n) (F:Filter ℕ) (nhds (p 0)) := by
    have hh := hlim 0
    unfold profileSeq at hh
    have he : liftBlock (show k≤k+0 by omega) A₀ = A₀ := by
      funext e
      unfold liftBlock
      congr 1
    simpa only [he,Nat.sub_zero] using hh
  have hp0 := flow_of_thermal_filter A₀ (p 0) (F:Filter ℕ) id hbase0
  have hp0pos : ∀ e,0<p 0 e := by
    apply thermal_target_full_support_eventual A₀ (p 0) (F:Filter ℕ) id hbase0 C
    exact Eventually.of_forall (fun n i u => by
      dsimp [C]
      rw [← blockInteraction_circle,← blockInteraction_circle]
      exact (le_abs_self _).trans ((blockInteraction A₀).circle_flip u i))
  have hmin0 := literal_thermal_target_minimizes_filter A₀ (p 0) hp0 (F:Filter ℕ) id hF hbase0
  let B : Submodule ℝ A := W ⊔ Submodule.span ℝ {bond r}
  have hB (w : W) (θ : ℝ) : w.val+θ • bond r ∈ B :=
    Submodule.add_mem_sup w.property (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  let baseB : B := ⟨A₀,hB ⟨Aminus,hAm⟩ a⟩
  have hc (w : W) (θ : ℝ) : coefficientLM r (w.val+θ • bond r) = θ := by
    rw [map_add,map_smul]
    change bondCoefficient r w.val + θ * bondCoefficient r (bond r) = θ
    rw [bondCoefficient_short _ R hR _ (hW w),bondCoefficient_bond _ hr,zero_add,mul_one]
  have hLc : a/2 < |coefficientLM r baseB.val| := by
    change a/2 < |coefficientLM r (Aminus+a • bond r)|
    rw [hc ⟨Aminus,hAm⟩ a,abs_of_pos ha]
    linarith
  obtain ⟨γ,hγ,hGap⟩ := stationary_minimizer_uniform_strip_gap (p 0) hp0 hp0pos B baseB
    (fun f => hmin0 f.val) (coefficientLM r)
    (fun f h => bondCoefficient_null r f (mean (p 0) f) h) (a/2) (by positivity) hLc
  obtain ⟨d,hd,hdsmall⟩ := rareWord_choose_size k r C M γ hM hγ
  let L := liftBlock (show k≤k+d by omega)
  let ls : ℕ→ℕ := fun n=>n-d
  let b := Fin.castLE (Nat.succ_le_succ (show k≤k+d by omega)) r
  let t := L A₀
  have hlt : Tendsto (fun n => periodicGibbsFlow t (ls n)) (F:Filter ℕ) (nhds (p d)) := hlim d
  have hpd := flow_of_thermal_filter t (p d) (F:Filter ℕ) ls hlt
  have hflip n i u : cyclicEnergy t (flip i u)-cyclicEnergy t u ≤ C :=
    lifted_periodic_flip_bound A₀ d n i u
  have hposd : ∀ e,0<p d e :=
    thermal_target_full_support_eventual t (p d) (F:Filter ℕ) ls hlt C
      (Eventually.of_forall (fun n i u => hflip (ls n) i u))
  have hRare := rareWord_mean_of_thermal_target_eventual t (p d) (F:Filter ℕ) ls hlt (C+20*M)
    (Eventually.of_forall (fun n i u _ => (hflip (ls n) i u).trans (by linarith)))
  let δ := γ - 24*M*((logistic (C+20*M))^(k+d+1)/((k+d+1:ℕ):ℝ))
  have hδ : 0<δ := sub_pos.mpr hdsmall
  refine ⟨d,p d,hpd,F,δ,hδ,hF,hposd,hlim d,?_⟩
  change ∀ w : W, ∀ θ : ℝ, _ → _
  intro w θ hQ
  have ht : t = L Aminus+a • bond b := by
    dsimp [t,L,A₀]
    rw [liftBlock_add,liftBlock_smul,liftBlock_bond]
  have hWF : ShortBlock b.val (L w.val) :=
    lift_shortBlock (show k≤k+d by omega) _ (shortBlock_mono hR.le (hW w))
  have hAF : ShortBlock b.val (L Aminus) :=
    lift_shortBlock (show k≤k+d by omega) _ (shortBlock_mono hR.le (hW ⟨Aminus,hAm⟩))
  have hgap (hθ : |θ|≤a/2) :
      exactBinaryObjective (p d) hpd (L Aminus+a • bond b)+γ ≤
        exactBinaryObjective (p d) hpd (L w.val+θ • bond b) := by
    have h0 := hGap ⟨w.val+θ • bond r,hB w θ⟩ (by simpa only [hc] using hθ)
    have h1 : exactBinaryObjective (p d) hpd (L A₀) = exactBinaryObjective (p 0) hp0 A₀ :=
      exact_objective_lift_flow d A₀ _ hp0 _ hpd (profiled_mean_limit_lift A₀ A₀ d p F hF hlim)
    have h2 : exactBinaryObjective (p d) hpd (L (w.val+θ • bond r)) =
        exactBinaryObjective (p 0) hp0 (w.val+θ • bond r) :=
      exact_objective_lift_flow d _ _ hp0 _ hpd (profiled_mean_limit_lift A₀ _ d p F hF hlim)
    rw [← h1,← h2] at h0
    change exactBinaryObjective (p d) hpd t+γ ≤ _ at h0
    rw [ht] at h0
    simpa only [L,liftBlock_add,liftBlock_smul,liftBlock_bond] using h0
  exact exact_one_stage_uniform_pressure_margin_fixed_size (p d) hpd
    (L w.val) (L Aminus) b θ a M C γ hd hWF hAF ha hM hQ
      (fun n i u => by simpa only [ht] using hflip n i u) hRare hgap

#print axioms actual_finite_stage_exclusion_uniform_thermal_target
end GibbsFit.Binary
