import GibbsOneStage
open scoped BigOperators
open Filter Set
namespace GibbsFit.Binary
variable {k : ℕ}
local notation "A" => Block k → ℝ

theorem exact_objective_lift_flow {k : ℕ} (d : ℕ) (f : Block k→ℝ)
    (r0 : Block k→ℝ) (hr0 : Flow (@src k) (@dst k) r0)
    (r1 : Block (k+d)→ℝ) (hr1 : Flow (@src (k+d)) (@dst (k+d)) r1)
    (h : mean r1 (liftBlock (show k≤k+d by omega) f) = mean r0 f) :
    exactBinaryObjective r1 hr1 (liftBlock (show k≤k+d by omega) f) =
      exactBinaryObjective r0 hr0 f := by
  let g := liftBlock (show k≤k+d by omega) f
  have Hbig := periodic_pressure_matches_actual_free r1 hr1 g
  have Hsmall := (periodic_pressure_matches_actual_free r0 hr0 f).comp (tendsto_add_atTop_nat d)
  apply tendsto_nhds_unique Hbig
  apply Tendsto.congr' _ Hsmall
  refine Eventually.of_forall (fun n => ?_)
  change periodicLogPartition f (n+d) / (((n+d)+k+1:ℕ):ℝ)-Real.log 2+mean r0 f =
    periodicLogPartition g n / ((n+(k+d)+1:ℕ):ℝ)-Real.log 2+mean r1 g
  rw [show g = liftBlock (show k≤k+d by omega) f by rfl, periodicLogPartition_liftBlock, h,circleLengthEq]

theorem profiled_mean_limit_lift {k : ℕ} (A₀ g : Block k→ℝ) (d : ℕ)
    (r : ∀ d, Block (k+d)→ℝ) (F : Ultrafilter ℕ) (hF : (F:Filter ℕ)≤atTop)
    (hlim : ∀ d, Tendsto (fun n => profileSeq A₀ n d) (F:Filter ℕ) (nhds (r d))) :
    mean (r d) (liftBlock (show k≤k+d by omega) g) = mean (r 0) g := by
  have hm {j : ℕ} (a : Block j→ℝ) :
      Continuous (fun p : Block j→ℝ => mean p a) := by
    unfold mean
    exact continuous_finset_sum _ (fun i _ => (continuous_apply i).mul continuous_const)
  have ht := (hm (liftBlock (show k≤k+d by omega) g)).continuousAt.tendsto.comp (hlim d)
  have h0 : Tendsto (fun n => periodicGibbsFlow A₀ n) (F:Filter ℕ) (nhds (r 0)) := by
    have hh := hlim 0
    unfold profileSeq at hh
    have he : liftBlock (show k≤k+0 by omega) A₀ = A₀ := by
      funext e
      unfold liftBlock
      congr 1
    simpa only [he,Nat.sub_zero] using hh
  have ht' := (hm g).continuousAt.tendsto.comp h0
  have hEq : (fun n => mean (profileSeq A₀ n d) (liftBlock (show k≤k+d by omega) g)) =ᶠ[(F : Filter ℕ)]
      (fun n => mean (periodicGibbsFlow A₀ n) g) := by
    filter_upwards [(eventually_ge_atTop d).filter_mono hF] with n hn
    exact profiled_mean_lift A₀ g d n hn
  exact tendsto_nhds_unique (ht.congr' hEq) ht'

theorem lift_shortBlock {k m R : ℕ} (h : k≤m) (f : Block k→ℝ)
    (hf : ShortBlock R f) : ShortBlock R (liftBlock h f) := by
  intro b c hc
  apply hf
  intro j hj
  exact hc _ hj
theorem liftBlock_add {k m : ℕ} (h : k≤m) (f g : Block k→ℝ) :
    liftBlock h (f+g) = liftBlock h f + liftBlock h g := rfl
theorem liftBlock_smul {k m : ℕ} (h : k≤m) (a : ℝ) (f : Block k→ℝ) :
    liftBlock h (a • f) = a • liftBlock h f := rfl
theorem liftBlock_bond {k m : ℕ} (h : k≤m) (r : Fin (k+1)) :
    liftBlock h (bond r) = bond (Fin.castLE (Nat.succ_le_succ h) r) := by
  funext b
  unfold liftBlock prefixBlock bond
  congr 3

theorem rareWord_choose_size (k : ℕ) (r : Fin (k+1)) (C M γ : ℝ)
    (hM : 0<M) (hγ : 0<γ) :
    ∃ d : ℕ, 2*(r.val:ℤ)+1 < ((k+d+1:ℕ):ℤ) ∧
      24*M*((logistic (C+20*M))^(k+d+1)/((k+d+1:ℕ):ℝ)) < γ := by
  let q := logistic (C+20*M)
  have hq₀ : 0<q := logistic_pos _
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hq₀.le (logistic_lt_one (C+20*M))
  have h₁ : 0 < γ/(24*M) := div_pos hγ (by positivity)
  obtain ⟨D,hD⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds h₁))
  let d := D+2*k+2
  have he : q^(k+d+1) < γ/(24*M) := hD _ (by dsimp [d]; omega)
  have hm : (1:ℝ)≤((k+d+1:ℕ):ℝ) := by exact_mod_cast (show 1≤k+d+1 by omega)
  have hpos : (0:ℝ)<((k+d+1:ℕ):ℝ) := by linarith
  have he' : q^(k+d+1)/((k+d+1:ℕ):ℝ) ≤ q^(k+d+1) :=
    (div_le_iff₀ hpos).2 (by simpa using mul_le_mul_of_nonneg_left hm (pow_nonneg hq₀.le _))
  refine ⟨d,by dsimp [d]; omega,?_⟩
  exact (mul_le_mul_of_nonneg_left he' (by positivity)).trans_lt
    (by have hh := (lt_div_iff₀ (show 0<24*M by positivity)).1 he; simpa [mul_comm] using hh)

theorem actual_finite_stage_exclusion_thermal_target
    (Aminus : A) (r : Fin (k+1)) (hr : 0<r.val) (R : ℕ) (hR : R<r.val)
    (W : Submodule ℝ A) (hAm : Aminus ∈ W) (hW : ∀ w : W, ShortBlock R w.val)
    (a M : ℝ) (ha : 0<a) (hM : 0<M) :
    ∃ (d : ℕ) (p : Block (k+d)→ℝ) (hp : Flow (@src (k+d)) (@dst (k+d)) p)
      (F : Ultrafilter ℕ), (F:Filter ℕ)≤atTop ∧ (∀ e,0<p e) ∧
      Tendsto (fun n => profileSeq (Aminus+a • bond r) n d) (F:Filter ℕ) (nhds p) ∧
      let L := liftBlock (show k≤k+d by omega)
      let b := Fin.castLE (Nat.succ_le_succ (show k≤k+d by omega)) r
      ∀ w : W, ∀ θ : ℝ,
        quotientNorm (blockInteraction (stageResidual (L w.val) (L Aminus) b θ a M)) ≤ 2*M →
        exactBinaryObjective p hp ((L Aminus+a • bond b)+(16*M) • wholeWordPenalty) <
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
  refine ⟨d,p d,hpd,F,hF,hposd,hlim d,?_⟩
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
  exact exact_one_stage_strict_pressure_exclusion_fixed_size (p d) hpd
    (L w.val) (L Aminus) b θ a M C γ hd hWF hAF ha hM hQ
      (fun n i u => by simpa only [ht] using hflip n i u) hRare hgap hdsmall
#print axioms actual_finite_stage_exclusion_thermal_target
end GibbsFit.Binary
