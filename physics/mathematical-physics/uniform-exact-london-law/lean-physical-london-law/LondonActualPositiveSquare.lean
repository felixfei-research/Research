import LondonActualSylvesterForm

namespace LondonLower
noncomputable section
open scoped BigOperators
set_option maxHeartbeats 2000000
variable {ι η:Type*} [Fintype ι] [Fintype η] [DecidableEq ι]

def rowDot (p q:η→ℝ):ℝ:=∑ k,p k*q k

def modeCross (a:ι→ℝ) (b c:ι→η→ℝ):ℝ:=∑ i,a i*rowDot (b i) (c i)

def pairCreationForm (K:ι→ι→ℝ) (b c:ι→η→ℝ):ℝ:=
  ∑ i,∑ j,K i j*rowDot (b i) (c j)

lemma actual_row_dot_symm (p q:η→ℝ):rowDot p q=rowDot q p:=by
  unfold rowDot;simp only [mul_comm]

lemma actual_mode_square_expand (a:ι→ℝ) (b c:ι→η→ℝ):
    modeEnergy a (fun i k=>b i k+c i k)=modeEnergy a b+modeEnergy a c+2*modeCross a b c:=by
  have H(i:ι):euclidSq (fun k=>b i k+c i k)=euclidSq (b i)+euclidSq (c i)+2*rowDot (b i) (c i):=by
    unfold euclidSq rowDot
    rw [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  unfold modeEnergy modeCross
  simp only [H,mul_add,Finset.sum_add_distrib]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma actual_row_dot_mode_act (X:ι→ι→ℝ) (b c:ι→η→ℝ) (i:ι):
    rowDot (b i) (modeAct X c i)=∑ j,X i j*rowDot (b i) (c j):=by
  unfold rowDot modeAct
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma actual_sylvester_symmetric (a:ι→ℝ) (K:ι→ι→ℝ) (hSym:∀i j,K i j=K j i):
    ∀i j,sylvesterCoeff a K i j=sylvesterCoeff a K j i:=by
  intro i j
  unfold sylvesterCoeff
  rw [hSym i j,add_comm]

/-- Exact creation and annihilation cross term. Commutation of distinct
creation modes provides the real symmetric pair inner product. -/
theorem actual_sylvester_creation_cross (a:ι→ℝ) (K:ι→ι→ℝ) (b c:ι→η→ℝ)
    (ha:∀i,0<a i) (hSym:∀i j,K i j=K j i)
    (hPair:∀i j,rowDot (b i) (c j)=rowDot (b j) (c i)):
    2*modeCross a b (modeAct (sylvesterCoeff a K) c)=pairCreationForm K b c:=by
  let X:=sylvesterCoeff a K
  have hX:∀ i j,X i j=X j i:=actual_sylvester_symmetric a K hSym
  have E:modeCross a b (modeAct X c)=∑ i,∑ j,a i*X i j*rowDot (b i) (c j):=by
    unfold modeCross
    simp only [actual_row_dot_mode_act,Finset.mul_sum,mul_assoc]
  have H:(∑ i,∑ j,a i*X i j*rowDot (b i) (c j))=
      ∑ i,∑ j,a j*X i j*rowDot (b i) (c j):=by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hX j i,hPair j i]
  rw [show (2:ℝ)*modeCross a b (modeAct X c)=modeCross a b (modeAct X c)+modeCross a b (modeAct X c) by ring,
    E]
  conv_lhs => arg 2; rw [H]
  rw [←Finset.sum_add_distrib]
  unfold pairCreationForm
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [show a i*X i j*rowDot (b i) (c j)+a j*X i j*rowDot (b i) (c j)=
      (a i*X i j+X i j*a j)*rowDot (b i) (c j) by ring]
  exact congrArg (fun z=>z*rowDot (b i) (c j)) (actual_sylvester_identity a K ha i j)

lemma actual_mode_act_sq_expand (X:ι→ι→ℝ) (c:ι→η→ℝ) (i:ι):
    euclidSq (modeAct X c i)=∑ j,∑ l,X i j*X i l*rowDot (c j) (c l):=by
  unfold euclidSq modeAct rowDot
  simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Exact finite normal-order identity using the ordinary CCR on the
actual state: in finite coordinates, c_i=b_i†ψ, b_i=b_i ψ.
No bosonic matrix norm, trace estimate or energy inequality assumed. -/
theorem actual_mode_normal_order (a:ι→ℝ) (X:ι→ι→ℝ) (b c:ι→η→ℝ) (mass:ℝ)
    (hCCR:∀ j l,rowDot (c j) (c l)=rowDot (b l) (b j)+(if j=l then mass else 0)):
    modeEnergy a (modeAct X c)=modeEnergy a (modeAct X b)+
      mass*(∑ i,∑ j,a i*(X i j)^2):=by
  have H(i:ι):euclidSq (modeAct X c i)=euclidSq (modeAct X b i)+mass*(∑ j,(X i j)^2):=by
    rw [actual_mode_act_sq_expand,actual_mode_act_sq_expand]
    have hSum(j:ι):(∑ l,X i j*X i l*(if j=l then mass else 0))=mass*(X i j)^2:=by
      rw [Finset.sum_eq_single j]
      · simp;ring
      · intro l _ hl
        simp [Ne.symm hl]
      · simp
    have E(j l:ι):X i j*X i l*rowDot (c j) (c l)=
        X i j*X i l*rowDot (b j) (b l)+X i j*X i l*(if j=l then mass else 0):=by
      rw [hCCR,actual_row_dot_symm (b l) (b j)]
      ring
    simp only [E,Finset.sum_add_distrib,hSum,←Finset.mul_sum]
  unfold modeEnergy
  simp only [H,mul_add,Finset.sum_add_distrib]
  congr 1
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Actual positive square expansion: all constants and ordered-index
factor are now derived from the Sylvester kernel and ordinary CCR.
The remaining finite-coordinate vectors realize the boson state. -/
theorem actual_finite_boson_positive_square (a:ι→ℝ) (K:ι→ι→ℝ)
    {g κ mass:ℝ} (hg:0<g) (hκ:0≤κ) (hm:0≤mass) (ha:∀i,g≤a i)
    (hSym:∀i j,K i j=K j i)
    (hK:∀p q,|tensorPair K p q|≤κ*Real.sqrt (euclidSq p)*Real.sqrt (euclidSq q))
    (b c:ι→η→ℝ)
    (hPair:∀i j,rowDot (b i) (c j)=rowDot (b j) (c i))
    (hCCR:∀j l,rowDot (c j) (c l)=rowDot (b l) (b j)+(if j=l then mass else 0)):
    -mass*(1/2:ℝ)*(∑ i,∑ j,(K i j)^2/(a i+a j)) ≤
      (1+(κ/(2*g))^2)*modeEnergy a b+pairCreationForm K b c := by
  let X:=sylvesterCoeff a K
  have hap:∀i,0<a i:=fun i=>hg.trans_le (ha i)
  have hPos:=actual_mode_energy_nonneg a (fun i k=>b i k+modeAct X c i k) (fun i=>(hap i).le)
  rw [actual_mode_square_expand,actual_sylvester_creation_cross a K b c hap hSym hPair,
    actual_mode_normal_order a X b c mass hCCR] at hPos
  have hX:∀ i j,X i j=X j i:=actual_sylvester_symmetric a K hSym
  have hTrace:(∑ i,∑ j,a i*(X i j)^2)=(1/2:ℝ)*(∑ i,∑ j,(K i j)^2/(a i+a j)):=by
    rw [Finset.sum_comm]
    have E:(∑ i,∑ j,a j*(X j i)^2)=(∑ i,∑ j,a j*(X i j)^2):=by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [hX j i]
    rw [E]
    exact actual_sylvester_trace a K hap hSym
  rw [hTrace] at hPos
  have hNormal:=actual_sylvester_vector_form a K hg hκ ha hK b
  linarith only [hPos,hNormal]

#print axioms actual_mode_square_expand
#print axioms actual_sylvester_creation_cross
#print axioms actual_mode_act_sq_expand
#print axioms actual_mode_normal_order
#print axioms actual_finite_boson_positive_square
end
end LondonLower
