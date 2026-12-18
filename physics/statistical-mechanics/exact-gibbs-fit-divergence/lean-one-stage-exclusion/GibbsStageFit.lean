import GibbsStageAssembly
open scoped BigOperators
open Filter Set
namespace GibbsFit.Binary
variable {k : ℕ}
local notation "A" => Block k → ℝ

def liftBlockLM {k m : ℕ} (h : k≤m) : (Block k→ℝ) →ₗ[ℝ] (Block m→ℝ) where
  toFun := liftBlock h
  map_add' := liftBlock_add h
  map_smul' := liftBlock_smul h

theorem actual_one_stage_exact_fits_all_escape
    (Aminus : A) (r : Fin (k+1)) (hr : 0<r.val) (R : ℕ) (hR : R<r.val)
    (W : Submodule ℝ A) (hAm : Aminus ∈ W) (hW : ∀ w : W, ShortBlock R w.val)
    (a M : ℝ) (ha : 0<a) (hM : 0<M) :
    ∃ (d : ℕ) (p : Block (k+d)→ℝ) (hp : Flow (@src (k+d)) (@dst (k+d)) p)
      (F : Ultrafilter ℕ), (F:Filter ℕ)≤atTop ∧ (∀ e,0<p e) ∧
      Tendsto (fun n => profileSeq (Aminus+a • bond r) n d) (F:Filter ℕ) (nhds p) ∧
      let L := liftBlockLM (show k≤k+d by omega)
      let b := Fin.castLE (Nat.succ_le_succ (show k≤k+d by omega)) r
      let V := W.map L ⊔ Submodule.span ℝ {bond b+(16*M/a) • wholeWordPenalty}
      let base := L Aminus+a • bond b
      (∃ x : V, ∀ y : V, exactBinaryObjective p hp x.val ≤ exactBinaryObjective p hp y.val) ∧
      ∀ x : V, (∀ y : V, exactBinaryObjective p hp x.val ≤ exactBinaryObjective p hp y.val) →
        2*M < quotientNorm (blockInteraction (x.val-base)) := by
  obtain ⟨d,p,hp,F,hF,hpP,hlim,hex⟩ := actual_finite_stage_exclusion_thermal_target
    Aminus r hr R hR W hAm hW a M ha hM
  refine ⟨d,p,hp,F,hF,hpP,hlim,?_⟩
  let L := liftBlockLM (show k≤k+d by omega)
  let b := Fin.castLE (Nat.succ_le_succ (show k≤k+d by omega)) r
  let X := bond b+(16*M/a) • wholeWordPenalty
  let V := W.map L ⊔ Submodule.span ℝ {X}
  let base := L Aminus+a • bond b
  change (∃ x : V, ∀ y : V, exactBinaryObjective p hp x.val ≤ exactBinaryObjective p hp y.val) ∧
    ∀ x : V, (∀ y : V, exactBinaryObjective p hp x.val ≤ exactBinaryObjective p hp y.val) →
      2*M < quotientNorm (blockInteraction (x.val-base))
  obtain ⟨x,hx,-⟩ := exact_binary_fit_of_actual_bernoulli_pressure p hp hpP V
  refine ⟨⟨x,hx⟩,?_⟩
  intro x hx
  by_contra! hQ
  obtain ⟨w,hw,y,hy,hyx⟩ := Submodule.mem_sup.mp x.property
  obtain ⟨w₀,hw₀,hww₀⟩ := Submodule.mem_map.mp hw
  obtain ⟨θ,hθ⟩ := Submodule.mem_span_singleton.mp hy
  have hform : L w₀+θ • X=x.val := by rw [hθ,hww₀,hyx]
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
  have hClose :
      quotientNorm (blockInteraction (stageResidual (L w₀) (L Aminus) b θ a M)) ≤ 2*M := by
    unfold stageResidual
    change quotientNorm (blockInteraction (L w₀+θ • X-base)) ≤ _
    rwa [hform]
  have hlt := hex ⟨w₀,hw₀⟩ θ hClose
  change exactBinaryObjective p hp (base+(16*M) • wholeWordPenalty) <
    exactBinaryObjective p hp (L w₀+θ • X) at hlt
  rw [hform] at hlt
  exact (not_lt_of_ge (hx ⟨_,hcompV⟩)) hlt
#print axioms actual_one_stage_exact_fits_all_escape
end GibbsFit.Binary
