import ChasmanActualPhysicalFormBounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.FDeriv.Const

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
set_option maxHeartbeats 2000000

def platePartial {d:ℕ} (φ:(Fin d→ℝ)→ℝ) (j:Fin d) (x:Fin d→ℝ):ℝ :=
  fderiv ℝ φ x (fun i=>actualDelta i j)

/-- Distributional derivative on ordinary Euclidean Lebesgue space,
not a test restricted to particular radial functions. -/
def PlateWeakPartial {d:ℕ} (j:Fin d) (F D:(Fin d→ℝ)→ℝ) : Prop :=
  ∀ φ:(Fin d→ℝ)→ℝ,ContDiff ℝ 1 φ→HasCompactSupport φ→
    (∫ x,F x*platePartial φ j x) = -(∫ x,D x*φ x)

private lemma insertNth_translate {n:ℕ} (j:Fin (n+1)) (t a:ℝ) (v:Fin n→ℝ):
    actualRadialCoordinate (j.insertNth t v) j a=j.insertNth (t+a) v := by
  funext i
  apply (j.forall_iff_succAbove).2 ?_ i
  refine ⟨?_,?_⟩
  · simp [actualRadialCoordinate,actualDelta]
  · intro k
    simp [actualRadialCoordinate, actualDelta, Fin.succAbove_ne]

private lemma insertNth_derivative {n:ℕ} (j:Fin (n+1)) (v:Fin n→ℝ) (t:ℝ):
    HasDerivAt (fun u:ℝ=>j.insertNth u v) (fun i=>actualDelta i j) t := by
  rw [hasDerivAt_pi]
  let P : Fin (n+1)→Prop := fun i => HasDerivAt (fun x:ℝ=>(j.insertNth x v : Fin (n+1)→ℝ) i) (actualDelta i j) t
  change ∀ i, P i
  rw [j.forall_iff_succAbove]
  refine ⟨?_,?_⟩
  · dsimp [P]; simpa [actualDelta] using hasDerivAt_id t
  · intro k
    dsimp [P]; simpa [actualDelta,Fin.succAbove_ne] using (hasDerivAt_const t (v k))

theorem actual_coordinate_derivative_on_lines {n:ℕ} (j:Fin (n+1))
    (F D:(Fin (n+1)→ℝ)→ℝ)
    (y:Fin (n+1)→ℝ)
    (hD:∀ x:Fin (n+1)→ℝ,x≠y→HasDerivAt (fun t=>F (actualRadialCoordinate x j t)) (D x) 0)
    (hn:0<n):
    ∀ᵐ v:(Fin n→ℝ) ∂volume,∀ t:ℝ,HasDerivAt (fun u=>F (j.insertNth u v)) (D (j.insertNth t v)) t := by
  let k:Fin n:=⟨0,hn⟩
  have hne : ∀ᵐ v:(Fin n→ℝ) ∂volume,v k≠y (j.succAbove k) :=
    Measure.ae_eval_ne (fun _ : Fin n => (volume : Measure ℝ)) k _
  filter_upwards [hne] with v hv
  intro t
  have hn':j.insertNth t v≠y:=by
    intro he
    exact hv (by simpa using congrFun he (j.succAbove k))
  have H:=hD _ hn'
  have HH:=H.comp_of_eq t ((hasDerivAt_id t).sub_const t) (by simp)
  have E:(fun u:ℝ=>F (actualRadialCoordinate (j.insertNth t v) j (u-t)))=
      (fun u:ℝ=>F (j.insertNth u v)):=by
    funext u
    rw [insertNth_translate,show t+(u-t)=u by ring]
  change HasDerivAt (fun u:ℝ=>F (actualRadialCoordinate (j.insertNth t v) j (u-t))) (D (j.insertNth t v)*1) t at HH
  rw [E,mul_one] at HH
  exact HH

theorem actual_weak_integral_from_lines {n:ℕ} (j:Fin (n+1))
    (F D φ ψ:(Fin (n+1)→ℝ)→ℝ)
    (hF:∀ᵐ v:(Fin n→ℝ) ∂volume,∀ t:ℝ,HasDerivAt (fun u=>F (j.insertNth u v)) (D (j.insertNth t v)) t)
    (hφ:∀ (v:Fin n→ℝ) (t:ℝ),HasDerivAt (fun u=>φ (j.insertNth u v)) (ψ (j.insertNth t v)) t)
    (h1:Integrable (fun x=>F x*ψ x) volume)
    (h2:Integrable (fun x=>D x*φ x) volume)
    (h3:Integrable (fun x=>F x*φ x) volume):
    (∫ x,F x*ψ x)= -(∫ x,D x*φ x) := by
  let e:=MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>ℝ) j
  have hp:=MeasurePreserving.symm e (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1)=>ℝ) j)
  let a:ℝ×(Fin n→ℝ)→ℝ:=fun z=>F (e.symm z)*ψ (e.symm z)
  let b:ℝ×(Fin n→ℝ)→ℝ:=fun z=>D (e.symm z)*φ (e.symm z)
  let c:ℝ×(Fin n→ℝ)→ℝ:=fun z=>F (e.symm z)*φ (e.symm z)
  have ha:Integrable a ((volume:Measure ℝ).prod (volume:Measure (Fin n→ℝ))) :=
    (hp.integrable_comp_emb e.symm.measurableEmbedding).2 h1
  have hb:Integrable b ((volume:Measure ℝ).prod (volume:Measure (Fin n→ℝ))) :=
    (hp.integrable_comp_emb e.symm.measurableEmbedding).2 h2
  have hc:Integrable c ((volume:Measure ℝ).prod (volume:Measure (Fin n→ℝ))) :=
    (hp.integrable_comp_emb e.symm.measurableEmbedding).2 h3
  have hLine:∀ᵐ v:(Fin n→ℝ) ∂volume,(∫ t,a (t,v))= -(∫ t,b (t,v)):=by
    filter_upwards [hF,ha.prod_left_ae,hb.prod_left_ae,hc.prod_left_ae] with v hfv hav hbv hcv
    change (∫ t,F (j.insertNth t v)*ψ (j.insertNth t v)) =
      -(∫ t,D (j.insertNth t v)*φ (j.insertNth t v))
    exact integral_mul_deriv_eq_deriv_mul_of_integrable hfv (hφ v) hav hbv hcv
  calc
    (∫ x,F x*ψ x) = ∫ z,a z ∂((volume:Measure ℝ).prod (volume:Measure (Fin n→ℝ))) :=
      (hp.integral_comp' (fun x=>F x*ψ x)).symm
    _ = ∫ v,∫ t,a (t,v) := integral_prod_symm a ha
    _ = ∫ v,-(∫ t,b (t,v)) := integral_congr_ae hLine
    _ = -(∫ v,∫ t,b (t,v)) := integral_neg _
    _ = -(∫ z,b z ∂((volume:Measure ℝ).prod (volume:Measure (Fin n→ℝ)))) := by rw [integral_prod_symm b hb]
    _ = -(∫ x,D x*φ x) := congrArg Neg.neg (hp.integral_comp' (fun x=>D x*φ x))

/-- A continuous compactly supported test times a genuine locally bounded
coordinate field is globally integrable. -/
theorem actual_integrable_product_compact {d:ℕ} (F G:(Fin d→ℝ)→ℝ)
    (hG:Continuous G) (hGc:HasCompactSupport G)
    (hF:∀ K:Set (Fin d→ℝ),IsCompact K→PlateBounded (volume.restrict K) F):
    Integrable (fun x=>F x*G x) volume := by
  let K:=tsupport G
  have hK:IsCompact K:=hGc
  letI : IsFiniteMeasure (volume.restrict K):=⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  obtain ⟨C,hC⟩:=hK.exists_bound_of_continuousOn hG.continuousOn
  have hGB:PlateBounded (volume.restrict K) G:=by
    refine ⟨hG.measurable.aestronglyMeasurable,max 0 C,le_max_left _ _,?_⟩
    filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with x hx
    exact (hC x hx).trans (le_max_right _ _)
  have hI:IntegrableOn (fun x=>F x*G x) K volume := ((hF K hK).mul hGB).integrable
  have hEq:K.indicator (fun x=>F x*G x)=(fun x=>F x*G x):=by
    funext x
    by_cases hx:x∈K
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      have hg:G x=0:=by by_contra hn;exact hx (subset_tsupport G hn)
      simp [hg]
  rw [←hEq,integrable_indicator_iff hK.isClosed.measurableSet]
  exact hI

/-- Distributional identification from all nonsingular lines and
local boundedness of both fields. -/
theorem actual_weak_of_coordinate_fields {d:ℕ} (hd:2≤d) (j:Fin d)
    (F D:(Fin d→ℝ)→ℝ) (y:Fin d→ℝ)
    (hF:∀ K:Set (Fin d→ℝ),IsCompact K→PlateBounded (volume.restrict K) F)
    (hD:∀ K:Set (Fin d→ℝ),IsCompact K→PlateBounded (volume.restrict K) D)
    (h:∀ x:Fin d→ℝ,x≠y→HasDerivAt (fun t=>F (actualRadialCoordinate x j t)) (D x) 0):
    PlateWeakPartial j F D := by
  cases d with
  | zero => omega
  | succ n =>
    have hn:0<n:=by omega
    intro φ hφ hφc
    let ψ:=platePartial φ j
    have hψ:Continuous ψ:=(hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hψc:HasCompactSupport ψ:=hφc.fderiv_apply ℝ _
    have hφline(v:Fin n→ℝ)(t:ℝ):
        HasDerivAt (fun u=>φ (j.insertNth u v)) (ψ (j.insertNth t v)) t :=
      ((hφ.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt t (insertNth_derivative j v t)
    exact actual_weak_integral_from_lines j F D φ ψ
      (actual_coordinate_derivative_on_lines j F D y h hn) hφline
      (actual_integrable_product_compact F ψ hψ hψc hF)
      (actual_integrable_product_compact D φ hφ.continuous hφc hD)
      (actual_integrable_product_compact F φ hφ.continuous hφc hF)

#print axioms actual_weak_of_coordinate_fields
end
end ChasmanFreePlate
