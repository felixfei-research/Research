import ScottCutoffStrongL2

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology BigOperators
variable {d:ℕ} {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "L" => Lp H 2 (volume:Measure (Space d))
set_option maxHeartbeats 1500000

theorem realDir_add_general (F G:Space d→H)(hF:ContDiff ℝ 1 F)(hG:ContDiff ℝ 1 G)(e x:Space d):
    realDir (fun y=>F y+G y) e x=realDir F e x+realDir G e x:=by
  have hA:=((hF.differentiable (by norm_num)) x).hasFDerivAt
  have hB:=((hG.differentiable (by norm_num)) x).hasFDerivAt
  change (fderiv ℝ (F+G) x) e=_
  rw [(hA.add hB).fderiv]
  rfl

theorem realDir_smul_general (b:Space d→ℝ)(G:Space d→H)(hb:ContDiff ℝ 1 b)(hG:ContDiff ℝ 1 G)(e x:Space d):
    realDir (fun y=>b y • G y) e x=realDir b e x • G x+b x • realDir G e x:=by
  have hA:=((hb.differentiable (by norm_num)) x).hasFDerivAt
  have hB:=((hG.differentiable (by norm_num)) x).hasFDerivAt
  change (fderiv ℝ (b • G) x) e=_
  rw [(hA.smul hB).fderiv]
  simp [realDir,add_comm]

theorem realDir_smul_second_general (G:Space d→H)(b:Space d→ℝ)
    (hG:ContDiff ℝ 2 G)(hb:ContDiff ℝ 2 b)(e x:Space d):
    realDir (realDir (fun y=>b y • G y) e) e x =
      realDir (realDir b e) e x • G x+
      (2:ℝ) • (realDir b e x • realDir G e x)+
      b x • realDir (realDir G e) e x:=by
  have hG1:ContDiff ℝ 1 G:=hG.of_le (by norm_num)
  have hb1:ContDiff ℝ 1 b:=hb.of_le (by norm_num)
  have hDb:=realDir_contDiff b hb e
  have hDG:=realDir_contDiff G hG e
  have he:realDir (fun y=>b y • G y) e=(fun y=>realDir b e y • G y+b y • realDir G e y):=
    funext (realDir_smul_general b G hb1 hG1 e)
  rw [he,realDir_add_general _ _ (hDb.smul hG1) (hb1.smul hDG) e x,
    realDir_smul_general _ G hDb hG1 e x,realDir_smul_general b _ hb1 hDG e x]
  module

theorem cutoff_second_derivative_memLp (G:Space d→H)(hC:ContDiff ℝ 2 G)(e:Space d)(n:ℕ):
    MemLp (realDir (realDir (cutoffField G n) e) e) 2 volume:=by
  have h1:ContDiff ℝ 1 (realDir (cutoffField G n) e):=realDir_contDiff _ (cutoff_field_smooth G hC n) e
  have hc:Continuous (realDir (realDir (cutoffField G n) e) e):=(h1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  exact hc.memLp_of_hasCompactSupport (realDir_support _ (realDir_support _ (cutoff_field_support G n) _) _)

/-- For a twice smooth L² field with genuine L² first and diagonal second
 derivatives, dilated compact cutoffs converge in the second graph. -/
theorem cutoff_second_derivative_l2 (G:Space d→H)(hC:ContDiff ℝ 2 G)(e:Space d)
    (hG:MemLp G 2 volume)(h1:MemLp (realDir G e) 2 volume)
    (h2:MemLp (realDir (realDir G e) e) 2 volume):
    Tendsto (fun n=>(cutoff_second_derivative_memLp G hC e n).toLp _)
      atTop (𝓝 (h2.toLp _)):=by
  obtain ⟨hA,hAt⟩:=cutoff_second_weight_l2 G hG e e
  obtain ⟨hB,hBt⟩:=cutoff_first_weight_l2 (realDir G e) h1 e
  let hD(n:ℕ):MemLp (cutoffField (realDir (realDir G e) e) n) 2 volume:=cutoff_field_memLp _ h2 n
  have hDt:=cutoff_field_l2 _ h2
  have ht0: Tendsto (fun n=>(hA n).toLp _+(2:ℝ) • (hB n).toLp _+(hD n).toLp _)
      atTop (𝓝 (h2.toLp _)):=by
    simpa only [smul_zero,add_zero,zero_add] using (hAt.add (hBt.const_smul (2:ℝ))).add hDt
  apply ht0.congr
  intro n
  rw [←MemLp.toLp_const_smul,←MemLp.toLp_add,←MemLp.toLp_add]
  apply MemLp.toLp_congr
  exact ae_of_all _ (fun x=>(realDir_smul_second_general G _ hC (cutoff_smooth n) e x).symm)

/-- Finite-sum L² identity, with all terms individually in L². -/
theorem toLp_finset_sum {ι:Type*}(I:Finset ι)(F:ι→Space d→H)
    (h:∀ i,MemLp (F i) 2 volume):
    (memLp_finset_sum' I (fun i _=>h i)).toLp (∑ i∈I,F i)=∑ i∈I,(h i).toLp (F i):=by
  classical
  induction I using Finset.induction_on with
  | empty => simp [MemLp.toLp_zero]
  | @insert i I hi IH =>
    conv_rhs => rw [Finset.sum_insert hi,←IH,←MemLp.toLp_add]
    apply MemLp.toLp_congr
    exact ae_of_all _ (fun x=>by simp [Finset.sum_insert hi,Finset.sum_apply])

theorem component_lap_memLp (I:Finset (Fin d))(G:Space d→H)
    (h:∀ i:Fin d,MemLp (realDir (realDir G (kineticBasis i)) (kineticBasis i)) 2 volume):
    MemLp (componentNegLap I G) 2 volume:=by
  exact (memLp_finset_sum I (fun i _=>h i)).neg

theorem component_lap_toLp (I:Finset (Fin d))(G:Space d→H)
    (h:∀ i:Fin d,MemLp (realDir (realDir G (kineticBasis i)) (kineticBasis i)) 2 volume):
    (component_lap_memLp I G h).toLp (componentNegLap I G)=
      -∑ i∈I,(h i).toLp (realDir (realDir G (kineticBasis i)) (kineticBasis i)):=by
  rw [←toLp_finset_sum I _ h,←MemLp.toLp_neg]
  apply MemLp.toLp_congr
  apply ae_of_all
  intro x
  simp [componentNegLap,Finset.sum_apply,realDir,dirDeriv]
  rfl

theorem cutoff_component_memLp (I:Finset (Fin d))(G:Space d→H)(hC:ContDiff ℝ 2 G)(n:ℕ):
    MemLp (componentNegLap I (cutoffField G n)) 2 volume:=
  component_lap_memLp _ _ (fun i=>cutoff_second_derivative_memLp G hC _ n)

theorem cutoff_component_l2 (I:Finset (Fin d))(G:Space d→H)(hC:ContDiff ℝ 2 G)
    (hG:MemLp G 2 volume)(h1:∀ i:Fin d,MemLp (realDir G (kineticBasis i)) 2 volume)
    (h2:∀ i:Fin d,MemLp (realDir (realDir G (kineticBasis i)) (kineticBasis i)) 2 volume):
    Tendsto (fun n=>(cutoff_component_memLp I G hC n).toLp _) atTop
      (𝓝 ((component_lap_memLp I G h2).toLp _)):=by
  rw [component_lap_toLp I G h2]
  have hT: Tendsto (fun n=>∑ i∈I,(cutoff_second_derivative_memLp G hC (kineticBasis i) n).toLp _)
    atTop (𝓝 (∑ i∈I,(h2 i).toLp _)):=
      tendsto_finset_sum _ (fun i _=>cutoff_second_derivative_l2 G hC _ hG (h1 i) (h2 i))
  apply hT.neg.congr
  intro n
  exact (component_lap_toLp I _ (fun i=>cutoff_second_derivative_memLp G hC (kineticBasis i) n)).symm

end
end ScottKinetic
#print axioms ScottKinetic.realDir_smul_second_general
#print axioms ScottKinetic.cutoff_second_derivative_l2
#print axioms ScottKinetic.cutoff_component_l2
