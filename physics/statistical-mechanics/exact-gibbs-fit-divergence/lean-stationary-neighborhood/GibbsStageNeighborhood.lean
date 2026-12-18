import GibbsNeighborhood
open scoped BigOperators
open Filter Set MeasureTheory
namespace GibbsFit.Binary
variable {k : ℕ}
local notation "A" => Block k → ℝ

theorem actual_one_stage_cylinder_neighborhood_escape
    (Aminus : A) (r : Fin (k+1)) (hr : 0<r.val) (R : ℕ) (hR : R<r.val)
    (W : Submodule ℝ A) (hAm : Aminus ∈ W) (hW : ∀ w : W, ShortBlock R w.val)
    (a M : ℝ) (ha : 0<a) (hM : 0<M) :
    ∃ (d : ℕ) (p : Block (k+d)→ℝ) (hp : Flow (@src (k+d)) (@dst (k+d)) p)
      (F : Ultrafilter ℕ) (ε : ℝ), (F:Filter ℕ)≤atTop ∧ 0<ε ∧ (∀ e,0<p e) ∧
      Tendsto (fun n => profileSeq (Aminus+a • bond r) n d) (F:Filter ℕ) (nhds p) ∧
      let L := liftBlockLM (show k≤k+d by omega)
      let b := Fin.castLE (Nat.succ_le_succ (show k≤k+d by omega)) r
      let V := W.map L ⊔ Submodule.span ℝ {bond b+(16*M/a) • wholeWordPenalty}
      let base := L Aminus+a • bond b
      ∀ (q : Block (k+d)→ℝ) (hq : Flow (@src (k+d)) (@dst (k+d)) q),
        ‖q-p‖<ε →
        (∃ x : V, ∀ y : V, exactBinaryObjective q hq x.val ≤ exactBinaryObjective q hq y.val) ∧
        ∀ x : V, (∀ y : V, exactBinaryObjective q hq x.val ≤ exactBinaryObjective q hq y.val) →
          2*M < quotientNorm (blockInteraction (x.val-base)) := by
  obtain ⟨d,p,hp,F,δ,hδ,hF,hpP,hlim,hex⟩ := actual_finite_stage_exclusion_uniform_thermal_target
    Aminus r hr R hR W hAm hW a M ha hM
  let L := liftBlockLM (show k≤k+d by omega)
  let b := Fin.castLE (Nat.succ_le_succ (show k≤k+d by omega)) r
  let X := bond b+(16*M/a) • wholeWordPenalty
  let V := W.map L ⊔ Submodule.span ℝ {X}
  let base := L Aminus+a • bond b
  have hcomp : base+(16*M) • wholeWordPenalty = L Aminus+a • X := by
    funext e
    dsimp [base,X]
    change L Aminus e+a*bond b e+(16*M)*wholeWordPenalty e =
      L Aminus e+a*(bond b e+(16*M/a)*wholeWordPenalty e)
    field_simp [ha.ne']
    <;> ring
  have hcompV : base+(16*M) • wholeWordPenalty ∈ V := by
    rw [hcomp]
    exact Submodule.add_mem_sup (Submodule.mem_map.mpr ⟨Aminus,hAm,rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  let test : V := ⟨base+(16*M) • wholeWordPenalty,hcompV⟩
  have hgap (x : V) (hQ : quotientNorm (blockInteraction (x.val-base))≤2*M) :
      exactBinaryObjective p hp test.val+δ ≤ exactBinaryObjective p hp x.val := by
    obtain ⟨w,hw,y,hy,hyx⟩ := Submodule.mem_sup.mp x.property
    obtain ⟨w₀,hw₀,hww₀⟩ := Submodule.mem_map.mp hw
    obtain ⟨θ,hθ⟩ := Submodule.mem_span_singleton.mp hy
    have hform : L w₀+θ • X=x.val := by rw [hθ,hww₀,hyx]
    have hClose :
        quotientNorm (blockInteraction (stageResidual (L w₀) (L Aminus) b θ a M)) ≤ 2*M := by
      unfold stageResidual
      change quotientNorm (blockInteraction (L w₀+θ • X-base)) ≤ _
      rwa [hform]
    have hlt := hex ⟨w₀,hw₀⟩ θ hClose
    change exactBinaryObjective p hp test.val+δ ≤ exactBinaryObjective p hp (L w₀+θ • X) at hlt
    rwa [hform] at hlt
  obtain ⟨ε,hε,hn⟩ := actual_cylinder_neighborhood_of_uniform_exclusion p hp hpP
    V base test M δ hM.le hδ hgap
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty p
  have hm : 0<m := (Finset.lt_inf'_iff _).mpr (fun e _ => hpP e)
  have hmp (e : Block (k+d)) : m≤p e := Finset.inf'_le _ (Finset.mem_univ e)
  let η := min ε (m/2)
  have hη : 0<η := lt_min hε (by positivity)
  refine ⟨d,p,hp,F,η,hF,hη,hpP,hlim,?_⟩
  change ∀ q hq, ‖q-p‖<η → _
  intro q hq hnear
  have hqp (e : Block (k+d)) : 0<q e := by
    have hnorm : ‖q-p‖ < m/2 := hnear.trans_le (min_le_right _ _)
    have hb : |q e-p e| ≤ ‖q-p‖ := by simpa using norm_le_pi_norm (q-p) e
    linarith [(abs_le.mp hb).1,hmp e]
  obtain ⟨x,hx,-⟩ := exact_binary_fit_of_actual_bernoulli_pressure q hq hqp V
  refine ⟨⟨x,hx⟩,?_⟩
  intro y hy
  by_contra! hclose
  have h := hn q hq (hnear.trans_le (min_le_left _ _)) y hclose
  linarith [hy test]
#print axioms actual_one_stage_cylinder_neighborhood_escape
end GibbsFit.Binary
