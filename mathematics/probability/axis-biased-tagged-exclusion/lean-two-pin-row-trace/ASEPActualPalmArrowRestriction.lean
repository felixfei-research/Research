import ASEPActualPalmBulkArrowEnergyBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualLpInjectionRestrict {α β:Type*} (f:α→β) (hf:Function.Injective f) (u:lp (fun _:β=>ℂ) 2):lp (fun _:α=>ℂ) 2:=
  ⟨fun a=>u (f a),memℓp_gen (by
    have hu:Summable fun b:β=>‖u b‖^2:=by simpa using (lp.memℓp u).summable (by norm_num:0<(2:ℝ≥0∞).toReal)
    simpa [Function.comp_def] using hu.comp_injective hf)⟩

theorem actualLpInjectionRestrictNorm {α β:Type*} (f:α→β) (hf:Function.Injective f) (u:lp (fun _:β=>ℂ) 2):
    ‖actualLpInjectionRestrict f hf u‖≤‖u‖:=by
  let v:=actualLpInjectionRestrict f hf u
  have hu:Summable fun b:β=>‖u b‖^2:=by simpa using (lp.memℓp u).summable (by norm_num:0<(2:ℝ≥0∞).toReal)
  have hv:Summable fun b:α=>‖v b‖^2:=by simpa using (lp.memℓp v).summable (by norm_num:0<(2:ℝ≥0∞).toReal)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [show ‖v‖^2=∑'a:α,‖v a‖^2 by simpa using lp.norm_rpow_eq_tsum (by norm_num:0<(2:ℝ≥0∞).toReal) v,
      show ‖u‖^2=∑'b:β,‖u b‖^2 by simpa using lp.norm_rpow_eq_tsum (by norm_num:0<(2:ℝ≥0∞).toReal) u]
  apply (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg (fun _=>sq_nonneg _))).mp
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hv,ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hu]
  exact ENNReal.tsum_comp_le_tsum_of_injective hf (fun b=>ENNReal.ofReal (‖u b‖^2))

def actualLpInjectionRestrictLinear {α β:Type*} (f:α→β) (hf:Function.Injective f):
    lp (fun _:β=>ℂ) 2→ₗ[ℂ] lp (fun _:α=>ℂ) 2 where
  toFun:=actualLpInjectionRestrict f hf
  map_add' u v:=by apply lp.ext;funext a;rfl
  map_smul' c u:=by apply lp.ext;funext a;rfl

def actualLpInjectionRestrictCLM {α β:Type*} (f:α→β) (hf:Function.Injective f):
    lp (fun _:β=>ℂ) 2→L[ℂ] lp (fun _:α=>ℂ) 2:=
  (actualLpInjectionRestrictLinear f hf).mkContinuous 1 (fun u=>by simpa using actualLpInjectionRestrictNorm f hf u)

def actualPalmBulkArrowRestriction:ActualPalmArrowL2→L[ℂ] lp (fun _:Fin 4×Site×Finset Site=>ℂ) 2:=
  actualLpInjectionRestrictCLM (fun e:Fin 4×Site×Finset Site=>(e.1,Sum.inl e.2.1,e.2.2)) (by
    intro a b h
    rcases a with ⟨i,x,B⟩;rcases b with ⟨j,y,C⟩
    simpa using h)

def actualPalmTagArrowRestriction (i:Fin 4):ActualPalmArrowL2→L[ℂ] GlobalCloudL2:=
  actualLpInjectionRestrictCLM (fun B:Finset Site=>(i,Sum.inr (),B)) (by intro a b h;simpa using h)

#print axioms actualLpInjectionRestrictNorm
#print axioms actualLpInjectionRestrictCLM
#print axioms actualPalmBulkArrowRestriction
#print axioms actualPalmTagArrowRestriction
end
end ASEPTwoPin
