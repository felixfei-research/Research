import FrohlichActualShiftedGraphContinuity
noncomputable section
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι][Nonempty ι]

theorem actual_free_fock_read_injective {q:ℕ}:
    Function.Injective (actualFreeFockRead (ι:=ι) (q:=q)):=by
  intro x y h
  apply Subtype.ext
  funext n
  apply Subtype.ext
  exact (actual_sector_graph_encode_read (x n).val).symm.trans ((congrArg (fun g:PhysicalSectorGraph ι q n=>actualSectorGraphEncode g) (congrFun h n)).trans
    (actual_sector_graph_encode_read (y n).val))

def actualCommonTestCombine {q:ℕ}(K L:ℕ)(F G:∀n,PhysicalSectorTest ι q n)(t:ℝ):
    ∀n,PhysicalSectorTest ι q n:=
  testCombine (truncatePhysicalSectorTest K F) (truncatePhysicalSectorTest L G) t

theorem actual_trunc_combine {q:ℕ}(K L:ℕ)(F G:∀n,PhysicalSectorTest ι q n)(t:ℝ):
    actualFreeFockTrunc (max K L) (actualCommonTestCombine K L F G t)=
      actualFreeFockTrunc K F+(t:ℂ)•actualFreeFockTrunc L G:=by
  apply actual_free_fock_read_injective
  rw [actual_free_fock_read_add,actual_free_fock_read_smul,actual_free_fock_trunc_read,actual_free_fock_trunc_read,actual_free_fock_trunc_read]
  funext n
  by_cases hn:n<max K L
  · unfold physicalFockTruncatedGraph actualCommonTestCombine testCombine
    rw [if_pos hn,combine_physical_sector_graph,truncate_physical_sector_graph,truncate_physical_sector_graph]
    rfl
  · have hK:¬n<K:=by omega
    have hL:¬n<L:=by omega
    unfold physicalFockTruncatedGraph
    rw [if_neg hn]
    change 0=(if n<K then (F n).graph else 0)+(t:ℂ)•(if n<L then (G n).graph else 0)
    simp [hK,hL]

theorem actual_combined_truncated_shifted_form {q:ℕ}(K L:ℕ)(F G:∀n,PhysicalSectorTest ι q n)(α t:ℝ):
    truncatedShiftedForm (max K L) (actualCommonTestCombine K L F G t) α=
      shiftedTestForm (max K L) (actualCommonTestCombine K L F G t) α:=by
  unfold truncatedShiftedForm
  apply shifted_test_form_eq_of_values
  intro n p
  unfold truncatePhysicalSectorTest
  split_ifs with hn
  · rfl
  · unfold actualCommonTestCombine testCombine
    simp [combinePhysicalSectorTest,truncatePhysicalSectorTest,zeroPhysicalSectorTest,
      if_neg (by omega:¬n<K),if_neg (by omega:¬n<L)]

lemma actual_quad_interpolate_congr {a a' b b' c c' d d':ℝ}(t:ℝ)
    (ha:a=a')(hb:b=b')(hc:c=c')(hd:d=d'):
    quadInterpolate a b c d t=quadInterpolate a' b' c' d' t:=by rw [ha,hb,hc,hd]

theorem actual_shifted_Q_core_interpolate {q:ℕ}(α:ℝ)(hα:0≤α)(K L:ℕ)(F G:∀n,PhysicalSectorTest ι q n)(t:ℝ):
    actualShiftedFockQ α hα (actualFreeFockTrunc K F+(t:ℂ)•actualFreeFockTrunc L G)=
      quadInterpolate (actualShiftedFockQ α hα (actualFreeFockTrunc K F))
        (actualShiftedFockQ α hα (actualFreeFockTrunc L G))
        (actualShiftedFockQ α hα (actualFreeFockTrunc K F+(1:ℂ)•actualFreeFockTrunc L G))
        (actualShiftedFockQ α hα (actualFreeFockTrunc K F+(-1:ℂ)•actualFreeFockTrunc L G)) t:=by
  have h0: ∀r:ℝ,actualShiftedFockQ α hα (actualFreeFockTrunc K F+(r:ℂ)•actualFreeFockTrunc L G)=
    shiftedTestForm (max K L) (actualCommonTestCombine K L F G r) α:=by
      intro r
      rw [←actual_trunc_combine,actual_shifted_fock_Q_core,actual_combined_truncated_shifted_form]
  have hplus:actualShiftedFockQ α hα (actualFreeFockTrunc K F+(1:ℂ)•actualFreeFockTrunc L G)=
      shiftedTestForm (max K L) (actualCommonTestCombine K L F G 1) α:=by
    simpa only [Complex.ofReal_one] using h0 1
  have hminus:actualShiftedFockQ α hα (actualFreeFockTrunc K F+(-1:ℂ)•actualFreeFockTrunc L G)=
      shiftedTestForm (max K L) (actualCommonTestCombine K L F G (-1)) α:=by
    simpa only [Complex.ofReal_neg,Complex.ofReal_one] using h0 (-1)
  have hA:actualShiftedFockQ α hα (actualFreeFockTrunc K F)=shiftedTestForm (max K L) (truncatePhysicalSectorTest K F) α:=
    (actual_shifted_fock_Q_core α hα K F).trans (truncated_shifted_form_cutoff (le_max_left K L) F α).symm
  have hB:actualShiftedFockQ α hα (actualFreeFockTrunc L G)=shiftedTestForm (max K L) (truncatePhysicalSectorTest L G) α:=
    (actual_shifted_fock_Q_core α hα L G).trans (truncated_shifted_form_cutoff (le_max_right K L) G α).symm
  calc
    _=_:=h0 t
    _=_:=shifted_test_form_interpolate (max K L) (truncatePhysicalSectorTest K F) (truncatePhysicalSectorTest L G) α t
    _=_:=actual_quad_interpolate_congr t hA.symm hB.symm hplus.symm hminus.symm

theorem actual_shifted_Q_interpolate {q:ℕ}(α:ℝ)(hα:0≤α)(x y:ActualFreeFockGraph ι q)(t:ℝ):
    actualShiftedFockQ α hα (x+(t:ℂ)•y)=quadInterpolate
      (actualShiftedFockQ α hα x) (actualShiftedFockQ α hα y)
      (actualShiftedFockQ α hα (x+(1:ℂ)•y)) (actualShiftedFockQ α hα (x+(-1:ℂ)•y)) t:=by
  let A:=canonicalPhysicalGraphApproximation (actualFreeFockRead x) (actual_free_fock_read_domain x)
  let B:=canonicalPhysicalGraphApproximation (actualFreeFockRead y) (actual_free_fock_read_domain y)
  let X:=fun m=>actualFreeFockTrunc (A.cutoff m) (A.tests m)
  let Y:=fun m=>actualFreeFockTrunc (B.cutoff m) (B.tests m)
  have hX:Tendsto X atTop (𝓝 x):=actual_free_fock_trunc_approx_tendsto x A
  have hY:Tendsto Y atTop (𝓝 y):=actual_free_fock_trunc_approx_tendsto y B
  let Q:=fun z:ActualFreeFockGraph ι q=>actualShiftedFockQ α hα z
  have hC:Continuous Q:=actual_shifted_fock_Q_continuous α hα
  have hqX: Tendsto (fun m=>Q (X m)) atTop (𝓝 (Q x)):=(hC.tendsto _).comp hX
  have hqY: Tendsto (fun m=>Q (Y m)) atTop (𝓝 (Q y)):=(hC.tendsto _).comp hY
  have h(r:ℂ):Tendsto (fun m=>Q (X m+r•Y m)) atTop (𝓝 (Q (x+r•y))):=
    (hC.tendsto _).comp (hX.add (hY.const_smul r))
  have H:= hqX.add (((tendsto_const_nhds (x:=t/2)).mul ((h 1).sub (h (-1)))).add ((tendsto_const_nhds (x:=t^2)).mul hqY))
  have H0: Tendsto (fun m=>quadInterpolate (Q (X m)) (Q (Y m)) (Q (X m+(1:ℂ)•Y m)) (Q (X m+(-1:ℂ)•Y m)) t)
      atTop (𝓝 (quadInterpolate (Q x) (Q y) (Q (x+(1:ℂ)•y)) (Q (x+(-1:ℂ)•y)) t)):=by
    unfold quadInterpolate
    simpa only [add_assoc] using H
  apply tendsto_nhds_unique (h (t:ℂ))
  apply H0.congr
  intro m
  exact (actual_shifted_Q_core_interpolate α hα (A.cutoff m) (B.cutoff m) (A.tests m) (B.tests m) t).symm

theorem actual_shifted_Q_parallelogram {q:ℕ}(α:ℝ)(hα:0≤α)(x y:ActualFreeFockGraph ι q):
    actualShiftedFockQ α hα (x+y)+actualShiftedFockQ α hα (x-y)=
      2*(actualShiftedFockQ α hα x+actualShiftedFockQ α hα y):=by
  let Q:=fun z:ActualFreeFockGraph ι q=>actualShiftedFockQ α hα z
  have H:Q (x+y)=quadInterpolate (Q x) (Q y) (Q (x+y)) (Q (x-y)) 1:=by
    simpa only [Complex.ofReal_one,one_smul,neg_one_smul,←sub_eq_add_neg] using actual_shifted_Q_interpolate α hα x y 1
  unfold quadInterpolate at H
  change Q (x+y)+Q (x-y)=2*(Q x+Q y)
  linarith only [H]

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_shifted_Q_interpolate
#print axioms NeutralFrohlichFock.actual_shifted_Q_parallelogram
