import FA1FProposalFlow
import FA1FGrossDifferential
import FA1FRingMixingAnalytic
noncomputable section
open scoped BigOperators
namespace FA1FLine

theorem gated_bilinear_diag {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℝ) (S : (V→Bool)→Prop) (G : V→(V→Bool)→Prop) (f : (V→Bool)→ℝ) :
    reversibleBilinear (fun i x=>conditionedBernWeight q S x*allowedFlipRate q S G i x) toggle f f =
      gatedDirichlet q S G f := by
  simp only [reversibleBilinear,gatedDirichlet,pow_two]
  congr 1
  apply Finset.sum_congr rfl;intro x _
  apply Finset.sum_congr rfl;intro i _
  ring

theorem finAbsMoment_two_eq {X : Type*} [Fintype X] (π f : X→ℝ) :
    finAbsMoment π 2 f=weightedMean π (fun x=>f x^2) := by
  simp [finAbsMoment,finMean,weightedMean,Real.rpow_two,sq_abs]

theorem actual_finite_spectral_decay {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {q γ : ℝ} (hq : 0<q) (hQ : q<1) (hγ : 0<γ)
    (S : (V→Bool)→Prop) (G : V→(V→Bool)→Prop) (U : ProposalRule V (V→Bool))
    (hS : ∃ x,S x)
    (hb : ∀ i x,conditionedBernWeight q S x*allowedFlipRate q S G i x =
      conditionedBernWeight q S (toggle i x)*allowedFlipRate q S G i (toggle i x))
    (HG : ∀ g x,proposalGeneratorMap q U g x=
      ∑ i,allowedFlipRate q S G i x*(g (toggle i x)-g x))
    (hP : ∀ f,γ*finVar (conditionedBernWeight q S) f≤gatedDirichlet q S G f)
    (t : ℝ) (ht : 0≤t) (f : (V→Bool)→ℝ) :
    finAbsMoment (conditionedBernWeight q S) 2
      (proposalP q t U (fun y=>f y-finMean (conditionedBernWeight q S) f)) ≤
      (Real.exp (-γ*t))^2*finVar (conditionedBernWeight q S) f := by
  let π := conditionedBernWeight q S
  let r := allowedFlipRate q S G
  let f0 (x : V→Bool) := f x-finMean π f
  let h (t : ℝ) := proposalP q t U f0
  let A (t : ℝ) := weightedMean π (fun x=>h t x^2)
  have Hπ := conditionedBernWeight_normalized hq hQ S hS
  have H0 : weightedMean π f0=0 := by
    unfold weightedMean f0 finMean
    rw [show (∑ x,π x*(f x-∑ y,π y*f y)) =
        ∑ x,(π x*f x-π x*(∑ y,π y*f y)) by apply Finset.sum_congr rfl;intro x _;ring]
    rw [Finset.sum_sub_distrib,←Finset.sum_mul,Hπ,one_mul,sub_self]
  have Hmean (s : ℝ) : weightedMean π (h s)=0 := by
    change weightedMean π (proposalP q s U f0)=0
    rw [proposal_weighted_mean_invariant q U π r (fun i x=>(hb i x).symm) HG,H0]
  have E (s : ℝ) : finVar π (h s)=A s := by
    change weightedMean π (fun x=>(h s x-weightedMean π (h s))^2)=_
    simp [Hmean,A]
  have D (s : ℝ) : HasDerivAt A (-2*gatedDirichlet q S G (h s)) s := by
    have H := HasDerivAt.fun_sum (u:=Finset.univ) (fun x _=>
      ((proposalP_state_hasDerivAt q U f0 x s).pow 2).const_mul (π x))
    have K : (∑ x,π x*(2*h s x^(2-1)*proposalGeneratorMap q U (h s) x)) =
      -2*gatedDirichlet q S G (h s) := by
      have P := proposal_weighted_ibp q U π r (fun i x=>(hb i x).symm) HG (h s) (h s)
      rw [gated_bilinear_diag] at P
      calc
        _ = 2*weightedMean π (fun x=>h s x*proposalGeneratorMap q U (h s) x) := by
          unfold weightedMean;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro x _;norm_num;ring
        _ = _ := by rw [P];ring
    convert H using 1
    symm
    simpa [h] using K
  have K := finite_scalar_exponential_decay A (fun s=> -2*gatedDirichlet q S G (h s))
    (γ:=γ) (fun s _=>D s) (fun s _=>by have P := hP (h s);rw [←show π=conditionedBernWeight q S from rfl,E] at P;linarith) t ht
  have A0 : A 0=finVar π f := by
    simp [A,h,f0,weightedMean,finVar,finMean,proposalP_zero_apply]
  simpa [finAbsMoment_two_eq,A,h,A0] using K

#print axioms gated_bilinear_diag
#print axioms actual_finite_spectral_decay
end FA1FLine
