import ASEP1DLineJumpGraphCompletion
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1200000
theorem lp_inner_single_left_real {ι:Type*} [DecidableEq ι] {G:ι→Type*} [∀i,NormedAddCommGroup (G i)] [∀i,InnerProductSpace ℝ (G i)]
    (x:lp G 2) (i:ι) (v:G i):inner ℝ (lp.single 2 i v) x=inner ℝ v (x i):=by
  rw [lp.inner_eq_tsum,tsum_eq_single i]
  · rw [lp.single_apply,Pi.single_eq_same]
  · intro j hj
    rw [lp.single_apply,Pi.single_eq_of_ne hj];simp
theorem realHilbert_countableWeakSubsequence {G:ℕ→Type*} [∀i,NormedAddCommGroup (G i)] [∀i,InnerProductSpace ℝ (G i)] [∀i,CompleteSpace (G i)]
    (F:ℕ→∀i,G i) (B:ℕ→ℝ) (hB:∀i,0≤B i) (hF:∀n i,‖F n i‖≤B i):
    ∃u:(∀i,G i),∃φ:ℕ→ℕ,StrictMono φ∧∀i v,Tendsto (fun n=>inner ℝ v (F (φ n) i)) atTop (𝓝 (inner ℝ v (u i))):=by
  let c:=fun i:ℕ=>(1/2:ℝ)^i/(B i+1)
  have hc:∀i,0<c i:=fun i=>div_pos (by positivity) (by linarith [hB i])
  let X:=fun n i=>c i•F n i
  have hX:∀n i,‖X n i‖≤(1/2:ℝ)^i:=by
    intro n i
    unfold X
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hc i)]
    apply (mul_le_mul_of_nonneg_left (hF n i) (hc i).le).trans
    unfold c
    rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith [hB i])]
    nlinarith only [show 0≤(1/2:ℝ)^i by positivity]
  have hs:Summable (fun i:ℕ=>((1/2:ℝ)^i)^2):=by
    simp_rw [←pow_mul,mul_comm _ 2,pow_mul]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hSum(n:ℕ):Summable (fun i=>‖X n i‖^2):=hs.of_nonneg_of_le (fun _=>sq_nonneg _) (fun i=>pow_le_pow_left₀ (norm_nonneg _) (hX n i) 2)
  let Y:=fun n:ℕ=>(⟨X n,memℓp_gen (by simpa using hSum n)⟩:lp G 2)
  let K:=Real.sqrt (∑'i:ℕ,((1/2:ℝ)^i)^2)
  have hK0:0≤K:=Real.sqrt_nonneg _
  have hK:∀n,‖Y n‖≤K:=by
    intro n
    apply (sq_le_sq₀ (norm_nonneg _) hK0).mp
    rw [show ‖Y n‖^2=∑'i,‖X n i‖^2 by simpa using lp.norm_rpow_eq_tsum (by norm_num:0<(2:ENNReal).toReal) (Y n)]
    unfold K
    rw [Real.sq_sqrt (tsum_nonneg fun _=>sq_nonneg _)]
    exact tsum_le_tsum (fun i=>pow_le_pow_left₀ (norm_nonneg _) (hX n i) 2) (hSum n) hs
  obtain ⟨y,φ,hφ,hy,hW⟩:=realHilbert_boundedWeakSubsequence Y K hK0 hK
  let u:=fun i=>(c i)⁻¹•y i
  refine ⟨u,φ,hφ,fun i v=>?_⟩
  have H:=hW (lp.single 2 i v)
  have e0(n:ℕ):inner ℝ (lp.single 2 i v) (Y (φ n))=inner ℝ v (Y (φ n) i):=lp_inner_single_left_real (Y (φ n)) i v
  have e1:inner ℝ (lp.single 2 i v) y=inner ℝ v (y i):=lp_inner_single_left_real y i v
  simp_rw [e0,e1] at H
  have HW:=H
  have E:=HW.const_mul (c i)⁻¹
  have e:∀n,(c i)⁻¹*inner ℝ v (Y (φ n) i)=inner ℝ v (F (φ n) i):=by
    intro n
    change _*inner ℝ v (c i•F (φ n) i)=_
    rw [real_inner_smul_right,←mul_assoc,inv_mul_cancel₀ (hc i).ne',one_mul]
  simp_rw [e] at E
  simpa only [u,real_inner_smul_right] using E
#print axioms lp_inner_single_left_real
#print axioms realHilbert_countableWeakSubsequence
end
end ASEP1D
