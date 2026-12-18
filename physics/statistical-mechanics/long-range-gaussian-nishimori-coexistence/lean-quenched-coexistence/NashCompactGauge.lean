import NashLimitPair
import NashBoundedErgodic
import Mathlib.Topology.Clopen
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal Topology BigOperators
noncomputable section
namespace NishimoriCoexistence
open NishimoriOrder

def realGauge (p : Joint) (e : LineEdge) : ℝ :=
  pair p.2 e.val.1 e.val.2 * p.1 e

def compactGauge (p : CompactJoint) (e : LineEdge) : EReal :=
  if p.2 e.val.1 = p.2 e.val.2 then p.1 e else -p.1 e

lemma compactGauge_continuous : Continuous compactGauge := by
  apply continuous_pi; intro e
  let h (p : CompactJoint) := (p.2 e.val.1,p.2 e.val.2)
  have hp : Continuous h := ((continuous_apply _).comp continuous_snd).prodMk
    ((continuous_apply _).comp continuous_snd)
  have hs : IsClopen {p : CompactJoint | p.2 e.val.1=p.2 e.val.2} :=
    (isClopen_discrete {q : Bool×Bool | q.1=q.2}).preimage hp
  apply Continuous.if _ ((continuous_apply _).comp continuous_fst)
    ((continuous_apply _).comp continuous_fst).neg
  simp [hs.frontier_eq]

@[simp] lemma compactGauge_embedding (p : Joint) : compactGauge (compactJoint p)=compactDisorder (realGauge p) := by
  funext e
  change (if p.2 e.val.1=p.2 e.val.2 then (↑(p.1 e):EReal) else -(↑(p.1 e):EReal)) =
    (↑(pair p.2 e.val.1 e.val.2*p.1 e):EReal)
  cases h₁ : p.2 e.val.1 <;> cases h₂ : p.2 e.val.2 <;> simp [h₁,h₂,pair,sign,EReal.coe_neg]

lemma compactJoint_move (t : ℤ) (p : Joint) :
    compactMove t (compactJoint p)=compactJoint (jointMove t p) := rfl

lemma finiteJoint_gauge_bounded (n : ℕ) (α β : ℝ) {g : (LocalEdge n→ℝ)→ℝ}
    (hm : Measurable g) {C : ℝ} (hC : 0<C) (hB : ∀ y,|g y| ≤ C) :
    (∫ p,g (observationsGauge edgeLeft edgeRight (boxSpinProjection n p.2)
       (internalDisorder n p.1)) ∂finiteJoint n α β) = ∫ J,g J ∂physicalLaw n α β := by
  let F := fun y=>g y/C
  have hF : Measurable F := hm.div_const C
  have hb y : |F y| ≤ 1 := by
    rw [show F y = g y/C by rfl,abs_div,abs_of_pos hC, div_le_iff₀ hC,one_mul]
    exact hB y
  have E := finiteJoint_actual_gauge n α β hF hb
  simp only [F,integral_div] at E
  exact (div_left_inj' hC.ne').mp E

def internalSite {n : ℕ} (i : ℤ) (hi : 0 ≤ i ∧ i<n) : Fin n := ⟨i.toNat,by omega⟩

@[simp] lemma insideSite_internal {n : ℕ} (i : ℤ) (hi : 0 ≤ i ∧ i<n) :
    insideSite (internalSite i hi)=i := Int.toNat_of_nonneg hi.1

def internalizedEdge {n : ℕ} (e : LineEdge) (t : ℤ)
    (h₁ : 0 ≤ e.val.1+t ∧ e.val.1+t<n) (h₂ : 0 ≤ e.val.2+t ∧ e.val.2+t<n) :
    LocalEdge n :=
  ⟨(internalSite _ h₁,internalSite _ h₂),by
    change (e.val.1+t).toNat<(e.val.2+t).toNat
    have H := e.property
    omega⟩

lemma embedded_internalized_edge {n : ℕ} (e : LineEdge) (t : ℤ)
    (h₁ : 0 ≤ e.val.1+t ∧ e.val.1+t<n) (h₂ : 0 ≤ e.val.2+t ∧ e.val.2+t<n) :
    internalEdge (internalizedEdge e t h₁ h₂)=edgeMove t e := by
  apply Subtype.ext
  change (insideSite (internalSite _ h₁),insideSite (internalSite _ h₂))=_
  simp [edgeMove]

def gaugeCylinderCC (S : Finset LineEdge) (f : BoundedContinuousFunction (S→EReal) ℝ) : CTest :=
  ⟨⟨fun p=>f (S.restrict (compactGauge p)),f.continuous.comp
      (continuous_pi (fun a : S=>(continuous_apply a.val).comp compactGauge_continuous))⟩,
    HasCompactSupport.of_compactSpace _⟩

lemma finite_shift_gauge_cylinder (n : ℕ) (α β : ℝ) (S : Finset LineEdge)
    (f : BoundedContinuousFunction (S→EReal) ℝ) (t : ℕ)
    (h : ∀ e : S, (0 ≤ e.val.val.1+t ∧ e.val.val.1+t<n) ∧
        (0 ≤ e.val.val.2+t ∧ e.val.val.2+t<n)) :
    (∫ p,gaugeCylinderCC S f (compactMove t p) ∂compactNishimoriJoint n α β) =
      ∫ J,f (S.restrict (compactDisorder J)) ∂disorderLaw α β := by
  let a (e : S) := internalizedEdge e.val (t:ℤ) (h e).1 (h e).2
  let g (y : LocalEdge n→ℝ) := f (fun e : S => (↑(y (a e)):EReal))
  have hg : Measurable g :=
    f.continuous.measurable.comp (measurable_pi_lambda _
      fun e=>continuous_coe_real_ereal.measurable.comp (measurable_pi_apply _))
  have hgb y : |g y| ≤ max 1 ‖f‖ := by
    have E := BoundedContinuousFunction.norm_coe_le_norm f (fun e : S => (↑(y (a e)):EReal))
    exact (by simpa [g,Real.norm_eq_abs] using E : |g y| ≤ ‖f‖).trans (le_max_right ..)
  have hC : 0<max (1:ℝ) ‖f‖ := zero_lt_one.trans_le (le_max_left ..)
  have hgauge := finiteJoint_gauge_bounded n α β hg hC hgb
  have hm : Measurable (fun p : CompactJoint=>gaugeCylinderCC S f (compactMove t p)) :=
    (gaugeCylinderCC S f).continuous.measurable.comp (compactMove_cont t).measurable
  rw [compactNishimoriJoint,integral_map compactJoint_continuous.measurable.aemeasurable hm.aestronglyMeasurable]
  have HL (p : Joint) : gaugeCylinderCC S f (compactMove t (compactJoint p)) =
      g (observationsGauge edgeLeft edgeRight (boxSpinProjection n p.2) (internalDisorder n p.1)) := by
    rw [compactJoint_move]
    change f (S.restrict (compactGauge (compactJoint (jointMove t p))))=_
    rw [compactGauge_embedding]
    apply congrArg f
    funext e
    change (↑(realGauge (jointMove (t:ℤ) p) e.val):EReal) = ↑(observationsGauge edgeLeft edgeRight
      (boxSpinProjection n p.2) (internalDisorder n p.1) (a e))
    apply congrArg ((↑) : ℝ → EReal)
    change pair (fun i=>p.2 (i+t)) e.val.val.1 e.val.val.2 * p.1 (edgeMove t e.val) =
      pair (boxSpinProjection n p.2) (a e).val.1 (a e).val.2*p.1 (internalEdge (a e))
    have E := embedded_internalized_edge e.val (t:ℤ) (h e).1 (h e).2
    change internalEdge (a e) = _ at E
    rw [E]
    have ff : insideSite (a e).val.1=e.val.val.1+t := insideSite_internal _ (h e).1
    have gg : insideSite (a e).val.2=e.val.val.2+t := insideSite_internal _ (h e).2
    simp only [pair,boxSpinProjection,ff,gg]
  simp_rw [HL]
  rw [hgauge]
  have hD := internalDisorder_actual n α β
  rw [← hD.map_eq,integral_map hD.measurable.aemeasurable hg.aestronglyMeasurable]
  have E (J : Disorder) : g (internalDisorder n J) =
      f (S.restrict (compactDisorder (disorderMove t J))) := by
    apply congrArg f
    funext e
    change (↑(J (internalEdge (a e))):EReal) = ↑(J (edgeMove (t:ℤ) e.val))
    rw [embedded_internalized_edge e.val (t:ℤ) (h e).1 (h e).2]
  simp_rw [E]
  have H := disorderMove_preserving α β t
  exact integral_preserved H
    (f.continuous.measurable.comp
      ((measurable_pi_lambda _ fun e=>measurable_pi_apply e.val).comp compactDisorder_continuous.measurable))

#print axioms finite_shift_gauge_cylinder

private lemma centered_average_abs {u : ℕ→ℝ} {c C : ℝ} {n d : ℕ} (hn : 0<n)
    (hd : 2*d ≤ n) (hu : ∀ t, |u t| ≤ C) (hc : |c| ≤ C)
    (hg : ∀ t, d ≤ t → t<n-d → u t=c) :
    |(n:ℝ)⁻¹*(∑ t ∈ Finset.range n,u t)-c| ≤ (4*(d:ℝ)*C)*(n:ℝ)⁻¹ := by
  let G := Finset.Ico d (n-d)
  let R := Finset.range n
  let B := R \ G
  have hG : G⊆R := fun t ht=>Finset.mem_range.mpr ((Finset.mem_Ico.mp ht).2.trans_le (Nat.sub_le ..))
  have Ec : B.card=2*d := by
    rw [Finset.card_sdiff_of_subset hG,Finset.card_range]
    simp [G,Nat.card_Ico]
    omega
  have hg0 : ∑ t ∈ G,(u t-c)=0 := Finset.sum_eq_zero fun t ht=>
    sub_eq_zero.mpr (hg _ (Finset.mem_Ico.mp ht).1 (Finset.mem_Ico.mp ht).2)
  have E : ∑ t ∈ R,(u t-c) = ∑ t ∈ B,(u t-c) := by
    have J := Finset.sum_union (f:=fun t=>u t-c) (Finset.disjoint_sdiff : Disjoint G B)
    rw [show G∪B=R from Finset.union_sdiff_of_subset hG,hg0,zero_add] at J
    exact J
  have D : |∑ t ∈ R,(u t-c)| ≤ 4*(d:ℝ)*C := by
    rw [E]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    have hh (t : ℕ) : |u t-c| ≤ 2*C := by linarith [(abs_sub (u t) c).trans (add_le_add (hu t) hc)]
    have H := Finset.sum_le_sum (s:=B) (fun t _=>hh t)
    rw [Finset.sum_const, nsmul_eq_mul, Ec] at H
    push_cast at H
    exact H.trans_eq (by ring)
  have En : (n:ℝ)⁻¹*(∑ t ∈ R,u t)-c = (n:ℝ)⁻¹*(∑ t ∈ R,(u t-c)) := by
    have hN : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    field_simp
  change |(n:ℝ)⁻¹*(∑ t ∈ R,u t)-c| ≤ _
  rw [En,abs_mul,abs_of_nonneg (by positivity : 0≤(n:ℝ)⁻¹),mul_comm (4*(d:ℝ)*C)]
  exact mul_le_mul_of_nonneg_left D (by positivity)

lemma actual_gauge_cylinder_limit (α β : ℝ)
    {P : Measure CompactJoint} {F : Ultrafilter ℕ} (hF : (F:Filter ℕ)≤atTop)
    (h : ∀ f : CTest, Tendsto (fun k=>∫ p,f p
        ∂shiftedAverage (compactNishimoriJoint (length k) α β) (length k))
          (F:Filter ℕ) (𝓝 (∫ p,f p ∂P)))
    (S : Finset LineEdge) (f : BoundedContinuousFunction (S→EReal) ℝ) :
    (∫ p,gaugeCylinderCC S f p ∂P)=∫ J,f (S.restrict (compactDisorder J)) ∂disorderLaw α β := by
  let c := ∫ J,f (S.restrict (compactDisorder J)) ∂disorderLaw α β
  let d := S.sup (fun e=>e.val.1.natAbs+e.val.2.natAbs)
  let b := BoundedContinuousFunction.mkOfCompact (gaugeCylinderCC S f).toContinuousMap
  let μ k := shiftedAverage (compactNishimoriJoint (length k) α β) (length k)
  have hc : |c| ≤ ‖f‖ := by
    have B := norm_integral_le_of_norm_le_const (μ:=disorderLaw α β)
      (f:=fun J=>f (S.restrict (compactDisorder J))) (C:=‖f‖)
      (Eventually.of_forall fun J=>BoundedContinuousFunction.norm_coe_le_norm f _)
    simpa [c,Real.norm_eq_abs] using B
  have H k (hh : 2*d ≤ length k) : |(∫ p,b p ∂μ k)-c| ≤ (4*(d:ℝ)*‖f‖)*(length k:ℝ)⁻¹ := by
    let n := length k
    let u (t : ℕ) := ∫ p,gaugeCylinderCC S f (compactMove t p) ∂compactNishimoriJoint n α β
    have hU (t : ℕ) : |u t| ≤ ‖f‖ := by
      have B := norm_integral_le_of_norm_le_const (μ:=compactNishimoriJoint n α β)
        (f:=fun p=>gaugeCylinderCC S f (compactMove t p)) (C:=‖f‖)
        (Eventually.of_forall fun p=>BoundedContinuousFunction.norm_coe_le_norm f _)
      simpa [u,Real.norm_eq_abs] using B
    have hg t (ht : d≤t) (ht' : t<n-d) : u t=c := by
      apply finite_shift_gauge_cylinder
      intro e
      have hd : e.val.val.1.natAbs+e.val.val.2.natAbs ≤ d :=
        Finset.le_sup (f:=fun e : LineEdge=>e.val.1.natAbs+e.val.2.natAbs) e.property
      omega
    change |(∫ p,b p ∂shiftedAverage (compactNishimoriJoint n α β) n)-c| ≤ _
    rw [shiftedAverage_integral _ (length_pos k).ne' b]
    exact centered_average_abs (length_pos k) hh hU hc hg
  have tInv : Tendsto (fun k => ((length k:ℕ):ℝ)⁻¹) (F:Filter ℕ) (𝓝 0) :=
    (tendsto_inverse_atTop_nhds_zero_nat.comp full_length_atTop).mono_left hF
  have E : Tendsto (fun k=>(∫ p,b p ∂μ k)-c) (F:Filter ℕ) (𝓝 0) := by
    apply squeeze_zero_norm' (f:=fun k=>(∫ p,b p ∂μ k)-c) _ (by simpa using tInv.const_mul (4*(d:ℝ)*‖f‖))
    filter_upwards [hF ((tendsto_atTop.mp full_length_atTop) (2*d))] with k hk
    rw [Real.norm_eq_abs]
    exact H k hk
  have T := (h (gaugeCylinderCC S f)).sub tendsto_const_nhds (b:=c)
  exact sub_eq_zero.mp (tendsto_nhds_unique T E)

theorem actual_compact_limit_gauge_law (α β : ℝ)
    {P : Measure CompactJoint} [IsProbabilityMeasure P] {F : Ultrafilter ℕ} (hF : (F:Filter ℕ) ≤ atTop)
    (h : ∀ f : CTest, Tendsto (fun k=>∫ p,f p
        ∂shiftedAverage (compactNishimoriJoint (length k) α β) (length k))
          (F:Filter ℕ) (𝓝 (∫ p,f p ∂P))) :
    P.map compactGauge=(disorderLaw α β).map compactDisorder := by
  let q (e : LineEdge) := (edgeGaussian α β e).map ((↑) : ℝ→EReal)
  letI (e : LineEdge) : IsProbabilityMeasure (q e) :=
    Measure.isProbabilityMeasure_map continuous_coe_real_ereal.measurable.aemeasurable
  have Q : (disorderLaw α β).map compactDisorder = Measure.infinitePi q :=
    Measure.infinitePi_map_pi (edgeGaussian α β) (fun _=>continuous_coe_real_ereal.measurable)
  rw [Q]
  symm
  apply (Measure.isProjectiveLimit_infinitePi q).unique
  intro S
  change (P.map compactGauge).map S.restrict = Measure.pi (fun i : S => q i.val)
  rw [← Measure.infinitePi_map_restrict (I:=S) q,← Q]
  have hh : Measurable (S.restrict : (LineEdge→EReal)→(S→EReal)) :=
    measurable_pi_lambda _ (fun _=>measurable_pi_apply _)
  rw [Measure.map_map hh compactGauge_continuous.measurable,
      Measure.map_map hh compactDisorder_continuous.measurable]
  letI := Measure.isProbabilityMeasure_map (μ:=P) (hh.comp compactGauge_continuous.measurable).aemeasurable
  letI := Measure.isProbabilityMeasure_map (μ:=disorderLaw α β) (hh.comp compactDisorder_continuous.measurable).aemeasurable
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map (hh.comp compactGauge_continuous.measurable).aemeasurable f.continuous.measurable.aestronglyMeasurable,
    integral_map (hh.comp compactDisorder_continuous.measurable).aemeasurable f.continuous.measurable.aestronglyMeasurable]
  exact actual_gauge_cylinder_limit α β hF h S f

#print axioms actual_compact_limit_gauge_law
end NishimoriCoexistence
