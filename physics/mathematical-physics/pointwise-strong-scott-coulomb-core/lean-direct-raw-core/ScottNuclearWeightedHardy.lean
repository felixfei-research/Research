import ScottActualTagHardy

namespace ScottFourier
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology BigOperators NNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem real_l2_sum_toLp {ι:Type*} (s:Finset ι) (F:ι→Space→V)
    (hF:∀ i,MemLp (F i) 2 volume)
    (hS:MemLp (∑ i ∈ s,F i) 2 volume):
    hS.toLp (∑ i ∈ s,F i) = ∑ i ∈ s,(hF i).toLp (F i) :=by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum:MemLp (∑ i ∈ s,F i) 2 volume :=memLp_finset_sum' _ (fun i _=>hF i)
    simp only [Finset.sum_insert ha] at hS ⊢
    rw [show hS.toLp (F a + ∑ i ∈ s,F i) =
        (hF a).toLp (F a) + hsum.toLp (∑ i ∈ s,F i) from MemLp.toLp_add (hF a) hsum,ih hsum]

/-- Absolute nuclear potential, a finite nonnegative sum of translated
singular Coulomb multipliers. -/
def tagNuclearPotential {ι:Type*}[Fintype ι](z:ι→ℝ)(c:ι→Space)(x:Space):ℝ:=
  ∑ j, z j * tagHardyWeight 0 (c j) x

theorem actual_tag_nuclear_memLp_bound {ι:Type*} [Fintype ι]
    (G T:Space→V)(seq:ℕ→Space→V)
    (hG:MemLp G 2 volume)(hT:MemLp T 2 volume)
    (hC:∀ n,ContDiff ℝ 2 (seq n) ∧ HasCompactSupport (seq n))
    (hSeq:∀ n,MemLp (seq n) 2 volume)(hSeqT:∀ n,MemLp (realNegLap (seq n)) 2 volume)
    (hErr:Tendsto (fun n=>∫ x:Space,‖seq n x-G x‖^2) atTop (𝓝 0))
    (hTErr:Tendsto (fun n=>∫ x:Space,‖realNegLap (seq n) x-T x‖^2) atTop (𝓝 0))
    (z:ι→ℝ)(c:ι→Space)(hz:∀ j,0≤z j) :
    MemLp (fun x=>tagNuclearPotential z c x • G x) 2 volume ∧
    (∫ x:Space,‖tagNuclearPotential z c x • G x‖^2)≤
      4*(∑ j,z j)^2*(∫ x:Space,⟪G x,T x⟫_ℝ) :=by
  classical
  let E:=∫ x:Space,⟪G x,T x⟫_ℝ
  have hE:0≤E:=by
    have h:=real_l2_pair_nonneg_of_graph_limit G T seq (fun n=>realNegLap (seq n)) hG hT hSeq hSeqT hErr hTErr
    apply h
    intro n
    have h1:=smooth_pairing_three_directions (seq n) (fun _=>(1:ℝ)) (hC n).1 (hC n).2 contDiff_const
    have hd:∀ i:Fin 3, realDirDeriv (fun _:Space=>(1:ℝ)) (tagBasis i) = (fun _=>0):=by
      intro i;funext x;simp [realDirDeriv]
    simp [tagLaplacian,hd,realDirDeriv] at h1
    rw [h1]
    exact integral_nonneg fun x=>Finset.sum_nonneg (fun i _=>sq_nonneg _)
  let F:=fun j x=>tagHardyWeight 0 (c j) x • G x
  have hj (j:ι):MemLp (F j) 2 volume ∧ (∫ x:Space,‖F j x‖^2)≤4*E:=
    actual_tag_singular_hardy G T seq hG hT hC hSeq hSeqT hErr hTErr (c j)
  have hf (j:ι):MemLp (F j) 2 volume:=(hj j).1
  have hb (j:ι):‖(hf j).toLp (F j)‖≤2*Real.sqrt E :=by
    have h1:= (hj j).2
    rw [←real_l2_norm_sq_physical _ (hf j)] at h1
    nlinarith [Real.sq_sqrt hE,Real.sqrt_nonneg E,norm_nonneg ((hf j).toLp (F j))]
  have hF (j:ι):MemLp (z j • F j) 2 volume:=(hf j).const_smul (z j)
  have hsum:MemLp (∑ j,z j • F j) 2 volume :=memLp_finset_sum' _ (fun j _=>hF j)
  have hEq:(fun x=>tagNuclearPotential z c x • G x)=(∑ j,z j • F j):=by
    funext x
    simp [tagNuclearPotential,F,Finset.sum_smul,smul_smul]
  refine ⟨hEq.symm ▸ hsum,?_⟩
  have hI:(∫ x:Space,‖tagNuclearPotential z c x • G x‖^2)=∫ x:Space,‖(∑ j,z j • F j) x‖^2:=by
    apply integral_congr_ae
    exact ae_of_all _ (fun x=>congrArg (fun y:V=>‖y‖^2) (congrFun hEq x))
  rw [hI,←real_l2_norm_sq_physical _ hsum]
  have hh:=real_l2_sum_toLp Finset.univ (fun j=>z j • F j) hF hsum
  rw [hh]
  have hn:‖∑ i,(hF i).toLp (z i • F i)‖≤(2*Real.sqrt E)*(∑ j,z j) :=by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [MemLp.toLp_const_smul (z j) (hf j),norm_smul,Real.norm_eq_abs,abs_of_nonneg (hz j),mul_comm (2*Real.sqrt E)]
    exact mul_le_mul_of_nonneg_left (hb j) (hz j)
  have hsq:=pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [mul_pow,mul_pow,Real.sq_sqrt hE] at hsq
  change _ ≤ 4*(∑ j,z j)^2*E
  nlinarith only [hsq]

end
end ScottFourier
#print axioms ScottFourier.actual_tag_nuclear_memLp_bound
