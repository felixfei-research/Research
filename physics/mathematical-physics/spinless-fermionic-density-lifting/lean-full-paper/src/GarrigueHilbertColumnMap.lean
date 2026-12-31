import GarrigueEnsembleLiftedCovariance

noncomputable section
open scoped ENNReal InnerProductSpace
namespace GarrigueFull
variable {H V:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable {ι:Type*}

def hilbertColumns (a:ι→V) (h:Summable (fun i=>‖a i‖^2)) : lp (fun _:ι=>V) 2 :=
  ⟨a,memℓp_gen (by simpa only [ENNReal.toReal_ofNat,Real.rpow_ofNat] using h)⟩

theorem hilbertColumn_norm_sq (a:lp (fun _:ι=>V) 2) : ‖a‖^2=∑' i,‖a i‖^2 := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_ofNat] using lp.norm_rpow_eq_tsum (by norm_num : 0<(2:ℝ≥0∞).toReal) a

theorem hilbertColumn_summable (a:lp (fun _:ι=>V) 2) : Summable (fun i=>‖a i‖^2) := by
  have h:=a.property
  have h2 := (memℓp_gen_iff (by norm_num : 0<(2:ℝ≥0∞).toReal)).mp h
  simpa only [ENNReal.toReal_ofNat,Real.rpow_ofNat] using h2

def hilbertColumnMapLinear (J:V→L[ℂ] H) : lp (fun _:ι=>V) 2→ₗ[ℂ] lp (fun _:ι=>H) 2 where
  toFun:=fun a=>hilbertColumns (fun i=>J (a i)) (ensembleMap_summable J _ (hilbertColumn_summable a))
  map_add':=by
    intro a b
    apply lp.ext
    funext i
    change J ((a+b) i)=J (a i)+J (b i)
    simp [lp.coeFn_add,Pi.add_apply]
  map_smul':=by
    intro c a
    apply lp.ext
    funext i
    change J ((c•a) i)=c•J (a i)
    simp [lp.coeFn_smul,Pi.smul_apply]

theorem hilbertColumnMap_bound (J:V→L[ℂ] H) (a:lp (fun _:ι=>V) 2) :
    ‖hilbertColumnMapLinear J a‖≤‖J‖*‖a‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [hilbertColumn_norm_sq,mul_pow,hilbertColumn_norm_sq,←(hilbertColumn_summable a).tsum_mul_left]
  exact (ensembleMap_summable J _ (hilbertColumn_summable a)).tsum_le_tsum (fun i=>by
    change ‖J (a i)‖^2≤_
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (J.le_opNorm (a i)) 2)
    ((hilbertColumn_summable a).mul_left _)

def hilbertColumnMap (J:V→L[ℂ] H) : lp (fun _:ι=>V) 2→L[ℂ] lp (fun _:ι=>H) 2 :=
  (hilbertColumnMapLinear J).mkContinuous ‖J‖ (hilbertColumnMap_bound J)

theorem hilbertColumnMap_injective (J:V→L[ℂ] H) (hJ:Function.Injective J) :
    Function.Injective (hilbertColumnMap (ι:=ι) J) := by
  intro a b h
  apply lp.ext
  funext i
  exact hJ (congrArg (fun z:lp (fun _:ι=>H) 2=>z i) h)

#print axioms hilbertColumn_norm_sq
#print axioms hilbertColumn_summable
#print axioms hilbertColumnMap_bound
#print axioms hilbertColumnMap_injective
end GarrigueFull
