import GarrigueCanonicalColumnsCompactness

noncomputable section
open scoped InnerProductSpace ENNReal Topology
open Set Filter
namespace GarrigueFull
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι:Type*} [DecidableEq ι]
local notation "L" => lp (fun _:ι=>ℂ) 2

def basisTail (b:HilbertBasis ι ℂ H) (s:Finset ι) (x:H) : L :=
  b.repr x-matrixFiniteTruncation s (b.repr x)

theorem basisTail_apply (b:HilbertBasis ι ℂ H) (s:Finset ι) (x:H) (i:ι) :
    basisTail b s x i=if i∈s then 0 else b.repr x i := by
  unfold basisTail
  rw [lp.coeFn_sub,Pi.sub_apply,matrixFiniteTruncation_apply]
  split <;> simp_all

theorem basisTail_norm_square (b:HilbertBasis ι ℂ H) (s:Finset ι) (x:H) :
    ‖basisTail b s x‖^2=∑' i,if i∈s then 0 else ‖⟪x,b i⟫_ℂ‖^2 := by
  unfold basisTail
  rw [matrixFiniteTruncation_tail]
  congr 1;funext i
  rw [b.repr_apply_apply,←inner_conj_symm (b i) x,Complex.norm_conj]

theorem basisTail_norm_le (b:HilbertBasis ι ℂ H) (s:Finset ι) (x:H) :
    ‖basisTail b s x‖≤‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [basisTail_norm_square]
  let f i:=‖⟪x,b i⟫_ℂ‖^2
  have hf := (basis_squared_coeff_sum b x).summable
  have hS:Summable (fun i=>if i∈s then 0 else f i) :=
    Summable.of_nonneg_of_le (fun i=>by split <;> positivity) (fun i=>by split <;> first | exact le_rfl | positivity) hf
  exact (hS.tsum_le_tsum (fun i=>by split <;> first | exact le_rfl | positivity) hf).trans_eq
    (basis_squared_coeff_sum b x).tsum_eq

theorem basisTail_mono (b:HilbertBasis ι ℂ H) {s t:Finset ι} (h:s⊆t) (x:H) :
    ‖basisTail b t x‖≤‖basisTail b s x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [basisTail_norm_square,basisTail_norm_square]
  let f i:=‖⟪x,b i⟫_ℂ‖^2
  have hf := (basis_squared_coeff_sum b x).summable
  have hS (r:Finset ι):Summable (fun i=>if i∈r then 0 else f i) :=
    Summable.of_nonneg_of_le (fun i=>by split <;> positivity) (fun i=>by split <;> first | exact le_rfl | positivity) hf
  exact (hS t).tsum_le_tsum (fun i=>by
    by_cases hi:i∈s
    · simp [hi,h hi]
    · by_cases ht:i∈t <;> simp [hi,ht]) (hS s)

theorem basisTail_sub (b:HilbertBasis ι ℂ H) (s:Finset ι) (x y:H) :
    basisTail b s (x-y)=basisTail b s x-basisTail b s y := by
  apply lp.ext;funext i
  rw [lp.coeFn_sub,Pi.sub_apply,basisTail_apply,basisTail_apply,basisTail_apply,map_sub,lp.coeFn_sub,Pi.sub_apply]
  split <;> simp_all

theorem basisTail_smul (b:HilbertBasis ι ℂ H) (s:Finset ι) (a:ℂ) (x:H) :
    basisTail b s (a•x)=a•basisTail b s x := by
  apply lp.ext;funext i
  rw [lp.coeFn_smul,Pi.smul_apply,basisTail_apply,basisTail_apply,map_smul,lp.coeFn_smul,Pi.smul_apply]
  split <;> simp_all

theorem basisTail_small (b:HilbertBasis ι ℂ H) (x:H) {ε:ℝ} (hε:0<ε) :
    ∃ s:Finset ι,‖basisTail b s x‖<ε := by
  have h := b.hasSum_repr x
  have hT : Tendsto (fun s:Finset ι=>‖b.repr x-b.repr (∑ i∈s,b.repr x i • b i)‖) atTop (𝓝 0) := by
    have h' := b.repr.continuous.continuousAt.tendsto.comp h
    simpa using ((tendsto_const_nhds (x:=b.repr x)).sub h').norm
  have he : ∀ᶠ s:Finset ι in atTop,‖b.repr x-b.repr (∑ i∈s,b.repr x i • b i)‖<ε :=
    hT.eventually_lt_const hε
  obtain ⟨s,hs⟩:=eventually_atTop.mp he
  refine ⟨s,?_⟩
  have hEq : matrixFiniteTruncation s (b.repr x)=b.repr (∑ i∈s,b.repr x i • b i) := by
    unfold matrixFiniteTruncation
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_smul,←b.repr_symm_single i,LinearIsometryEquiv.apply_symm_apply]
    apply lp.ext;funext j
    by_cases h:j=i
    · subst j;simp [lp.single_apply]
    · simp [lp.single_apply,Pi.single_eq_of_ne h]
  simpa only [basisTail,hEq] using hs s le_rfl

#print axioms basisTail_norm_square
#print axioms basisTail_norm_le
#print axioms basisTail_mono
#print axioms basisTail_sub
#print axioms basisTail_smul
#print axioms basisTail_small
end GarrigueFull
