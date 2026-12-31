import OseenActualMollifierCore
open MeasureTheory Filter Set ContinuousLinearMap
open scoped Convolution
noncomputable section
namespace OseenStability
theorem l2_loc (f:V→ℝ) (hf:L2mem f):LocallyIntegrable f volume :=
  hf.locallyIntegrable (by norm_num)
theorem mollify_sq_bound (δ:ℝ) (hδ:0<δ) (n:ℕ) (f:V→ℝ) (hf:L2mem f) (x:V):
    (mollify δ hδ n f x)^2≤mollify δ hδ n (fun x=>(f x)^2) x := by
  let K:=mollKernel δ hδ n
  let c:=mollify δ hδ n f x
  have hK:Integrable K:=(mollBump δ hδ n).integrable_normed
  have hKf:=mollify_integrand δ hδ n f (l2_loc f hf) x
  have hKf2:=mollify_integrand δ hδ n (fun x=>(f x)^2) hf.integrable_sq.locallyIntegrable x
  have ha:Integrable (fun t=>K t*(f (x-t))^2):=hKf2
  have hb:Integrable (fun t=>2*c*(K t*f (x-t))):=hKf.const_mul _
  have hc:Integrable (fun t=>c^2*K t):=hK.const_mul _
  have hn:0≤∫ t,K t*(f (x-t)-c)^2 := integral_nonneg (fun t=>mul_nonneg (mollKernel_nonneg δ hδ n t) (sq_nonneg _))
  have he:(fun t=>K t*(f (x-t)-c)^2)=fun t=>K t*(f (x-t))^2-2*c*(K t*f (x-t))+c^2*K t := by
    funext t;ring
  rw [he] at hn
  have hA:Integrable (fun t=>K t*(f (x-t))^2-2*c*(K t*f (x-t))):=ha.sub hb
  rw [integral_add hA hc,integral_sub ha hb,integral_const_mul,integral_const_mul] at hn
  have h1:(∫ t,K t*f (x-t))=c := rfl
  have h2:(∫ t,K t)=1:=mollKernel_integral δ hδ n
  rw [h1,h2,mul_one] at hn
  change c^2≤∫ t,K t*(f (x-t))^2
  nlinarith only [hn]

theorem mollify_L2mem (δ:ℝ) (hδ:0<δ) (n:ℕ) (f:V→ℝ) (hf:L2mem f):
    L2mem (mollify δ hδ n f) := by
  have hK:Integrable (mollKernel δ hδ n):=(mollBump δ hδ n).integrable_normed
  have hg:Integrable (mollify δ hδ n (fun x=>(f x)^2)):=
    hK.integrable_convolution (lsmul ℝ ℝ) hf.integrable_sq
  have hc:Continuous (mollify δ hδ n f):=(mollify_smooth δ hδ n f (l2_loc f hf)).continuous
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2
  apply hg.mono (hc.pow 2).aestronglyMeasurable
  apply Eventually.of_forall;intro x
  have h:=mollify_sq_bound δ hδ n f hf x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact h.trans (le_abs_self _)

theorem mollify_L2_contract (δ:ℝ) (hδ:0<δ) (n:ℕ) (f:V→ℝ) (hf:L2mem f):
    ‖asL2 (mollify δ hδ n f) (mollify_L2mem δ hδ n f hf)‖≤‖asL2 f hf‖ := by
  have hK:Integrable (mollKernel δ hδ n):=(mollBump δ hδ n).integrable_normed
  have hg:Integrable (mollify δ hδ n (fun x=>(f x)^2)):=
    hK.integrable_convolution (lsmul ℝ ℝ) hf.integrable_sq
  have hh:=integral_mono (mollify_L2mem δ hδ n f hf).integrable_sq hg (mollify_sq_bound δ hδ n f hf)
  have he:(∫ x,mollify δ hδ n (fun x=>(f x)^2) x)=∫ x,(f x)^2 := by
    unfold mollify
    rw [integral_convolution _ hK hf.integrable_sq,mollKernel_integral]
    simp
  rw [he,←l2_sq_integral _ (mollify_L2mem δ hδ n f hf),←l2_sq_integral _ hf] at hh
  exact le_of_sq_le_sq hh (norm_nonneg _)

#print axioms mollify_L2_contract
end OseenStability
