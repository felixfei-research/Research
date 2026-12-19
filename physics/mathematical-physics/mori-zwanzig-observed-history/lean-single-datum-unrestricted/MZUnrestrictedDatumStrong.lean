import MZUnrestrictedDatumResolvent
import Mathlib.MeasureTheory.Function.L2Space

open Set Filter MeasureTheory MZResidue
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace MZFeedbackUnrestricted
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "F2" => HorizonL2 E
section PosGenerator
variable (U : ℝ → H →L[ℂ] H)
variable (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
variable (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
variable (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
variable (h0 : ∀ v,U 0 v=v)

include hU hc hu h0

def generatorLaplaceOne : H →L[ℂ] H := by
  let F := fun v : H => semigroupLaplace U 1 v
  have hI := laplace_integrable U hU hc (1:ℂ) (by norm_num)
  let L : H →ₗ[ℂ] H :=
    { toFun := F
      map_add' := fun x y => by
        dsimp [F,semigroupLaplace]
        simp only [map_add,smul_add]
        exact integral_add (hI x) (hI y)
      map_smul' := fun c v => by
        dsimp [F,semigroupLaplace]
        simp only [map_smul]
        simp_rw [smul_comm (Complex.exp _) c]
        exact integral_smul c _ }
  apply L.mkContinuous 1
  intro v
  change ‖F v‖ ≤ _
  have hh := semigroupLaplace_positive_energy U hU hc hu h0 (1:ℂ) (by norm_num) v
  have hN := (Complex.re_le_norm (inner ℂ (F v) v)).trans (norm_inner_le_norm (F v) v)
  simp only [Complex.one_re, one_mul] at hh ⊢
  change ‖F v‖ ^ 2 ≤ (inner ℂ (F v) v).re at hh
  by_contra! hr
  exact (not_lt_of_ge (hh.trans hN)) (by
    rw [pow_two]
    exact mul_lt_mul_of_pos_left hr ((norm_nonneg v).trans_lt hr))

theorem generatorLaplaceOne_apply (v : H) :
    generatorLaplaceOne U hU hc hu h0 v = semigroupLaplace U 1 v := rfl

theorem generatorLaplaceOne_injective :
    Function.Injective (generatorLaplaceOne U hU hc hu h0) := by
  intro x y hxy
  let v := x-y
  suffices v=0 by exact sub_eq_zero.mp this
  have hm : generatorLaplaceOne U hU hc hu h0 v = 0 := by
    dsimp only [v]
    rw [map_sub,hxy,sub_self]
  have hz : semigroupLaplace U 1 v=0 := hm
  have hd := actual_laplace_generator_pair U hU hc hu h0 (1:ℂ) (by norm_num) v
  rw [hz] at hd
  have hD : HasDerivWithinAt (fun _ : ℝ => (0:H)) (-v) (Ici 0) 0 := by
    simpa [InGeneratorGraph] using hd
  have hdif := uniqueDiffOn_Ici (0:ℝ) 0 (mem_Ici.mpr le_rfl)
  have he := hD.derivWithin hdif
  have hcst := (hasDerivWithinAt_const (0:ℝ) (Ici (0:ℝ)) (0:H)).derivWithin hdif
  exact neg_eq_zero.mp (he.symm.trans hcst)

end PosGenerator

theorem closedFeedbackFamily.tested_primitive_tendsto
    {U : ℝ → H →L[ℂ] H} {J : E →ₗᵢ[ℂ] H} {T : ℝ}
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) {g : H}
    (A : ClosedFeedbackFamily U J T g) (f : F2 T) {t : ℝ} (ht : t∈Icc 0 T)
    {α : Type*} {l : Filter α} {a : α → Friction}
    (ha : Tendsto (fun n => (a n).1) l atTop) :
    let B := generatorLaplaceOne U hU hc hu h0
    let P := fun (v : F2 T) => MZRaw.prim (extendHorizon T v) t
    Tendsto (fun n => B (J (((a n).1:ℂ) • P (A.R (a n) f)))) l (𝓝 (B (J (P f)))) := by
  let q := fun n => A.C (a n) f
  let r := fun n => A.R (a n) f
  let j := J.toContinuousLinearMap
  let B := generatorLaplaceOne U hU hc hu h0
  let BJ := B.comp j
  let P := fun (v : F2 T) => MZRaw.prim (extendHorizon T v) t
  have hq : Tendsto q l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hh : Tendsto (fun n => Real.sqrt (2*(a n).1)) l atTop := by
      apply tendsto_atTop.mpr
      intro b
      filter_upwards [tendsto_atTop.mp ha (b^2)] with n hn
      by_contra! hh
      have hp := Real.sqrt_nonneg (2*(a n).1)
      have hpos : 0 < (a n).1 := (a n).2
      have hsq := Real.sq_sqrt (show 0≤2*(a n).1 by linarith)
      have hsqb : (Real.sqrt (2*(a n).1))^2 < b^2 := (sq_lt_sq₀ hp (hp.trans hh.le)).mpr hh
      nlinarith
    exact squeeze_zero (fun _ => norm_nonneg _) (fun _ => A.boundC _ _)
      (by simpa using (tendsto_inv_atTop_zero.comp hh).mul_const ‖f‖)
  have hr : Tendsto (fun n => P (r n)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hv := (tendsto_inv_atTop_zero.comp ha).const_mul (‖l2Primitive (E:=E) t‖ * ‖f‖)
    have hB : ∀ n, ‖P (r n)‖≤(‖l2Primitive (E:=E) t‖*‖f‖)*(a n).1⁻¹ := by
      intro n
      calc
        _ ≤ ‖l2Primitive (E:=E) t‖*‖r n‖ := by
          dsimp [P]; rw [←l2Primitive_apply t ht.1,←norm_extendHorizon T (r n)]
          exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖l2Primitive (E:=E) t‖*((a n).1⁻¹*‖f‖) :=
          mul_le_mul_of_nonneg_left (A.boundR _ _) (ContinuousLinearMap.opNorm_nonneg _)
        _ = _ := by ring
    exact squeeze_zero (fun _ => norm_nonneg _) hB (by simpa using hv)
  have hqp : Tendsto (fun n => MZRaw.prim (q n) t) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero] at hq ⊢
    apply squeeze_zero (fun _ => norm_nonneg _) _ (by simpa using hq.mul_const t)
    intro n
    unfold MZRaw.prim
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=‖q n‖)
      (fun s _ => (q n).norm_coe_le_norm s)).trans_eq
    simp [abs_of_nonneg ht.1]
  let X := fun n => MZRaw.prim (q n) t+j (P (r n))
  have hX : Tendsto X l (𝓝 0) := by
    simpa [X,Function.comp_def] using hqp.add (j.continuous.tendsto (0:E) |>.comp hr)
  have hqt : Tendsto (fun n => q n t) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero] at *
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (q n).norm_coe_le_norm t) hq
  let y := fun n => ((a n).1:ℂ) • P (r n)-P f
  have he : ∀ n, BJ (y n)=B (X n)-X n-B (q n t) := by
    intro n
    have h := A.zero_init (a n) f
    have hG := h.2.2.2.2.2 t ht
    rw [primitive_add_observed J t ht.1 _ _ h.1
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp
        (locInt_interval _ h.2.2.1 0 t))] at hG
    have hG' : InGeneratorGraph U (X n) (q n t+j (y n)) := by
      simpa only [X,y,q,r,P,j,sub_zero] using hG
    have hv : B (X n-(q n t+j (y n)))=X n := by
      simpa only [B,generatorLaplaceOne_apply,one_smul] using
        actual_laplace_recovers_generator_pair U hU hc hu h0 (1:ℂ) (by norm_num) hG'
    change B (j (y n))=_
    rw [map_sub B (X n),map_add B (q n t)] at hv
    calc
      _ = B (X n)-B (q n t)- (B (X n)-(B (q n t)+B (j (y n)))) := by abel
      _ = _ := by rw [hv]; abel
  have hBX : Tendsto (fun n => B (X n)) l (𝓝 0) := by
    simpa [Function.comp_def] using (B.continuous.tendsto (0:H)).comp hX
  have hBq : Tendsto (fun n => B (q n t)) l (𝓝 0) := by
    simpa [Function.comp_def] using (B.continuous.tendsto (0:H)).comp hqt
  have hZ : Tendsto (fun n => BJ (y n)) l (𝓝 (BJ 0)) := by
    simp only [map_zero]
    simpa only [he,sub_zero] using (hBX.sub hX).sub hBq
  have hzz := hZ.add (tendsto_const_nhds (x:=BJ (P f)))
  dsimp only
  simp only [LinearIsometry.map_smul, map_smul]
  simpa [BJ,y,map_sub,sub_add_cancel,j,B,P,r] using hzz

def primitiveEvaluation (T t : ℝ) : F2 T →L[ℂ] E :=
  (l2Primitive t).comp (extendHorizonCLM T)

theorem primitiveEvaluation_apply (T t : ℝ) (ht : 0≤t) (v : F2 T) :
    primitiveEvaluation T t v = MZRaw.prim (extendHorizon T v) t :=
  l2Primitive_apply t ht (extendHorizon T v)

theorem dense_primitive_tests (L : H →ₗ.[ℂ] H) (hL : MZYosida.Dissipative L)
    (J : E →ₗᵢ[ℂ] H) (B : H →L[ℂ] H) (hB : Function.Injective B)
    (T : ℝ) (hT : 0<T) :
    Dense ((Submodule.span ℂ (Set.range
      (fun x : (Icc (0:ℝ) T) × H =>
        ((B.comp J.toContinuousLinearMap).comp (primitiveEvaluation T x.1.val)).adjoint x.2)))
      : Set (F2 T)) := by
  let P := fun t => (B.comp J.toContinuousLinearMap).comp (primitiveEvaluation T t)
  let W : Submodule ℂ (F2 T) := Submodule.span ℂ (Set.range
    (fun x : (Icc (0:ℝ) T) × H => (P x.1.val).adjoint x.2))
  have hbot : W.topologicalClosureᗮ = ⊥ := by
    refine le_antisymm ?_ bot_le
    intro v hv
    have hV (t : ℝ) (ht : t∈Icc 0 T) : MZRaw.prim (extendHorizon T v) t=0 := by
      have hmem : (P t).adjoint (P t v)∈W := Submodule.subset_span ⟨(⟨t,ht⟩,P t v),rfl⟩
      have hz := Submodule.inner_right_of_mem_orthogonal (𝕜:=ℂ)
        (W.le_topologicalClosure hmem) hv
      rw [ContinuousLinearMap.adjoint_inner_left, inner_self_eq_zero] at hz
      have hh : B (J (MZRaw.prim (extendHorizon T v) t))=0 := by
        simpa [P,primitiveEvaluation_apply T t ht.1] using hz
      exact J.injective (hB (by simpa using hh))
    have hzero := (zero_history_on_finite_window L hL J 1 (by norm_num) 0
        (extendHorizon T v) continuous_const (lp_locally_integrable _) (by simp) T hT
          (fun t ht => by
            have hprim := primitive_add_observed J t ht.1 (0:ℝ→H) (extendHorizon T v : ℝ→E)
              continuous_const (lp_integrable_Ioc _ t)
            rw [hprim, hV t ht]
            simpa [MZRaw.prim] using L.graph.zero_mem)).2
    rw [restrict_Ioo_eq_restrict_Ioc] at hzero
    change v = 0
    exact Lp.ext (((extendHorizon_ae_local T v).symm.trans hzero).trans
      (Lp.coeFn_zero E 2 (HorizonMeasure T)).symm)
  have htop := Submodule.orthogonal_eq_bot_iff.mp hbot
  intro v
  have hv : v∈W.topologicalClosure := by rw [htop]; trivial
  exact hv

theorem closedFeedbackFamily.tendsto_scaled_resolvent
    {U : ℝ → H →L[ℂ] H} {J : E →ₗᵢ[ℂ] H} {T : ℝ} (hT : 0<T)
    (L : H →ₗ.[ℂ] H) (hL : MZYosida.Dissipative L)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) {g : H}
    (A : ClosedFeedbackFamily U J T g) (f : F2 T)
    {α : Type*} {l : Filter α} {a : α → Friction}
    (ha : Tendsto (fun n => (a n).1) l atTop) :
    Tendsto (fun n => ((a n).1:ℂ) • A.R (a n) f) l (𝓝 f) := by
  let u := fun n => ((a n).1:ℂ) • A.R (a n) f
  have hub : ∀ n, ‖u n‖≤‖f‖ := by
    intro n
    have hρ : 0 < (a n).1 := (a n).2
    change ‖((a n).1:ℂ) • A.R (a n) f‖≤_
    rw [norm_smul, Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ]
    exact (mul_le_mul_of_nonneg_left (A.boundR _ _) hρ.le).trans_eq (by field_simp)
  let B := generatorLaplaceOne U hU hc hu h0
  let P := fun t => (B.comp J.toContinuousLinearMap).comp (primitiveEvaluation T t)
  let W : Submodule ℂ (F2 T) := Submodule.span ℂ (Set.range
    (fun x : (Icc (0:ℝ) T) × H => (P x.1.val).adjoint x.2))
  have hweak (w : F2 T) (hw : w∈W) : Tendsto (fun n => inner ℂ (u n-f) w) l (𝓝 0) := by
    induction hw using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨⟨t,e⟩,rfl⟩ := hm
      have hpp : Tendsto (fun n => P t.val (u n)) l (𝓝 (P t.val f)) := by
        have ht := closedFeedbackFamily.tested_primitive_tendsto hU hc hu h0 A f t.property ha
        have he : ∀ n, primitiveEvaluation T t.val (u n)=
            ((a n).1:ℂ) • MZRaw.prim (extendHorizon T (A.R (a n) f)) t.val := by
          intro n
          rw [show u n = ((a n).1:ℂ) • A.R (a n) f from rfl,map_smul]
          congr 1
          exact primitiveEvaluation_apply T t t.property.1 _
        simpa only [P,ContinuousLinearMap.comp_apply,LinearIsometry.coe_toContinuousLinearMap,
          he,primitiveEvaluation_apply T _ t.property.1] using ht
      have hpp' : Tendsto (fun n => P t.val (u n-f)) l (𝓝 0) := by
        simpa only [map_sub,sub_self] using hpp.sub (tendsto_const_nhds (x:=P t.val f))
      have hi : Continuous (fun z : H => inner ℂ z e) :=
        continuous_id.inner continuous_const
      simpa only [Function.comp_def,inner_zero_left,ContinuousLinearMap.adjoint_inner_right] using
        (hi.tendsto (0:H)).comp hpp'
    | zero => simpa only [inner_zero_right] using (tendsto_const_nhds (x:=(0:ℂ)))
    | add _ _ _ _ hp hq => simpa only [inner_add_right,zero_add] using hp.add hq
    | smul c _ _ h => simpa only [inner_smul_right,mul_zero] using h.const_mul c
  have hwf : Tendsto (fun n => inner ℂ (u n-f) f) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let C : ℝ := 2*‖f‖+1
    have hC : 0<C := by dsimp [C]; positivity
    obtain ⟨w,hw,hd⟩ := Metric.mem_closure_iff.mp (dense_primitive_tests L hL J B (generatorLaplaceOne_injective U hU hc hu h0) T hT f)
      (ε/(2*C)) (div_pos hε (by positivity))
    rw [dist_eq_norm] at hd
    filter_upwards [Metric.tendsto_nhds.mp (hweak w hw) (ε/2) (by positivity)] with n hn
    rw [dist_zero_right] at hn ⊢
    have hb : ‖u n-f‖ ≤ C := by
      have hb₁ := (norm_sub_le (u n) f).trans (add_le_add_right (hub n) ‖f‖)
      dsimp [C]; linarith
    have hdiff : ‖inner ℂ (u n-f) (f-w)‖ < ε/2 :=
      calc
        _ ≤ C*‖f-w‖ := (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
        _ < C*(ε/(2*C)) := mul_lt_mul_of_pos_left hd hC
        _ = _ := by field_simp
    have hadd : inner ℂ (u n-f) f =
        inner ℂ (u n-f) (f-w)+inner ℂ (u n-f) w := by rw [← inner_add_right, sub_add_cancel]
    rw [hadd]
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hre : Tendsto (fun n => (inner ℂ (u n-f) f).re) l (𝓝 0) := by
    simpa using (Complex.continuous_re.tendsto (0:ℂ)).comp hwf
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hm : -(ε^2)/2 < 0 := by nlinarith
  filter_upwards [hre.eventually (lt_mem_nhds hm)] with n hn
  rw [dist_eq_norm]
  have eq := @norm_sub_sq ℂ _ _ _ _ (u n) f
  rw [inner_sub_left,inner_self_eq_norm_sq_to_K] at hn
  change ‖u n-f‖ < ε
  have hb := pow_le_pow_left₀ (norm_nonneg _) (hub n) 2
  by_contra! hh
  have hsq := pow_le_pow_left₀ hε.le hh 2
  have hRealPow : ((‖f‖:ℂ)^2).re=‖f‖^2 := by
    simp [pow_two,Complex.mul_re]
  change -(ε^2)/2 < ((inner ℂ (u n) f)-((‖f‖:ℂ)^2)).re at hn
  rw [Complex.sub_re,hRealPow] at hn
  change ‖u n-f‖^2 = ‖u n‖^2-2*(inner ℂ (u n) f).re+‖f‖^2 at eq
  nlinarith

#print axioms closedFeedbackFamily.tendsto_scaled_resolvent
end MZFeedbackUnrestricted
