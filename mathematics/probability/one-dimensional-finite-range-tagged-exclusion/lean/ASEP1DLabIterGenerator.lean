import ASEP1DLabGeneratorAdjoint
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000
def labIterGenerator (S:Finset ℤ) (p:ℤ→ℝ) (L:ℤ) (m:ℕ):ℕ→((ℤ→Bool)→ℝ)→((ℤ→Bool)→ℝ)
  | 0,F=>F
  | n+1,F=>labEnvGenerator S p (ambientRadius L (m+n)) L (labIterGenerator S p L m n F)
theorem labIterGenerator_succ_first (S:Finset ℤ) (p:ℤ→ℝ) (L:ℤ) (m n:ℕ) (F:(ℤ→Bool)→ℝ):
    labIterGenerator S p L m (n+1) F=labIterGenerator S p L (m+1) n (labEnvGenerator S p (ambientRadius L m) L F):=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change labEnvGenerator S p (ambientRadius L (m+(n+1))) L (labIterGenerator S p L m (n+1) F)=labEnvGenerator S p (ambientRadius L (m+1+n)) L (labIterGenerator S p L (m+1) n (labEnvGenerator S p (ambientRadius L m) L F))
    rw [ih,show m+(n+1)=m+1+n by omega]
theorem labIterGenerator_support (S:Finset ℤ) (p:ℤ→ℝ) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (m n:ℕ) (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport (ambientRadius L m) F):
    labPhysicalSupport (ambientRadius L (m+n)) (labIterGenerator S p L m n F):=by
  induction n with
  | zero=>exact hF
  | succ n ih=>
    simp only [labIterGenerator]
    rw [show m+(n+1)=m+n+1 by omega,←ambientRadius_succ]
    exact labEnvGenerator_support S p _ L hL hZ _ ih
theorem labIterGenerator_measurable (S:Finset ℤ) (p:ℤ→ℝ) (L:ℤ) (m n:ℕ) (F:(ℤ→Bool)→ℝ) (hF:Measurable F):
    Measurable (labIterGenerator S p L m n F):=by
  induction n with
  | zero=>exact hF
  | succ n ih=>exact labEnvGenerator_measurable S p _ L _ ih
theorem labIterGenerator_bound (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (L:ℤ) (hL:1≤L) (m n:ℕ)
    (F:(ℤ→Bool)→ℝ) (C:ℝ) (hC:∀η,|F η|≤C):
    ∀η,|labIterGenerator S p L m n F η|≤C*(ambientTaylorRate S p L)^n*((m+n).factorial:ℝ)/(m.factorial:ℝ):=by
  induction n with
  | zero=>
    intro η
    have hf:(m.factorial:ℝ)≠0:=by positivity
    simpa [labIterGenerator,hf] using hC η
  | succ n ih=>
    intro η
    apply (labTaylorGenerator_bound S p hp L hL (m+n) _ _ ih η).trans_eq
    rw [show m+(n+1)=m+n+1 by omega,Nat.factorial_succ,Nat.cast_mul,pow_succ]
    push_cast
    ring
#print axioms labIterGenerator_succ_first
#print axioms labIterGenerator_support
#print axioms labIterGenerator_measurable
#print axioms labIterGenerator_bound
end
end ASEP1D
