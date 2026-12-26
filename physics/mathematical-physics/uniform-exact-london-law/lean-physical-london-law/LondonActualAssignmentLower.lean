import LondonActualRelativeLower

namespace LondonLower
noncomputable section
open scoped BigOperators
set_option maxHeartbeats 1500000

variable {S:Type*} [Fintype S] [DecidableEq S]

lemma actual_ionic_count_bound (n:ℕ) (hn:n≠1):
    1≤|(n:ℝ)-1| ∧ (n:ℝ)≤2*|(n:ℝ)-1| := by
  rcases n with _|n
  · norm_num
  · have h:1≤n:=by omega
    have h':(1:ℝ)≤(n:ℝ):=by exact_mod_cast h
    rw [Nat.cast_succ,add_sub_cancel_right,abs_of_nonneg (by positivity:(0:ℝ)≤(n:ℝ))]
    constructor <;> linarith

/-- Small IMS shell cost and exponentially small neutral energy shift
are absorbed only at ionic occupancies, using the actual defect count. -/
theorem actual_ionic_local_cost {n:ℕ} (hn:n≠1) {F e μ c w ε shell:ℝ}
    (hw:0≤w) (hε:0≤ε)
    (hAt:-1/2-μ+c*|(n:ℝ)-1|≤F-μ*(n:ℝ))
    (hShell:shell≤w*(n:ℝ)) (hBaseline:|e+1/2|≤ε):
    e+μ*((n:ℝ)-1)+(c-2*w-ε)*|(n:ℝ)-1|≤F-shell := by
  obtain ⟨h1,h2⟩:=actual_ionic_count_bound n hn
  have hsh:=mul_le_mul_of_nonneg_left h2 hw
  have he:=mul_le_mul_of_nonneg_left h1 hε
  have hB: e+1/2≤ε:=(le_abs_self _).trans hBaseline
  nlinarith only [hAt,hShell,hsh,he,hB]

/-- Charge conservation of a genuine assignment, including all
exterior electrons. No assumption that ionic defects vanish. -/
theorem actual_assignment_chemical_sum (n:S→ℕ) (nF:ℕ) (μ:ℝ)
    (hcount:(∑ i,n i)+nF=Fintype.card S):
    (∑ i,μ*((n i:ℝ)-1)) = -μ*(nF:ℝ) := by
  have hcount' :(∑ i,(n i:ℝ))+(nF:ℝ)=(Fintype.card S:ℝ):=by exact_mod_cast hcount
  rw [←Finset.mul_sum,Finset.sum_sub_distrib]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  have hD:(∑ i,(n i:ℝ))-(Fintype.card S:ℝ)=-(nF:ℝ):=by linarith only [hcount']
  rw [hD]
  ring

/-- Genuine artificial ionic self-cost, paid by the reserved half
for n≥2 and one empty-site defect for n=0; n=1 is not smeared here. -/
def ionicArtificialSelf (n:ℕ) (C M ℓ:ℝ):ℝ:=
  if n=1 then 0 else C*((n:ℝ)+1)^2/(M*ℓ)

theorem actual_all_ionic_self_paid (n:S→ℕ) (ell reserve:S→ℝ) {C M L:ℝ}
    (hC:0≤C) (hM:0<M) (hMbig:36*C≤M) (hL:0<L)
    (hEll:∀i,L≤ell i) (hR0:∀i,0≤reserve i)
    (hR:∀i,2≤n i→(n i:ℝ)*((n i:ℝ)-1)/(8*ell i)≤reserve i):
    (∑ i,ionicArtificialSelf (n i) C M (ell i))≤
      (∑ i,reserve i)+C/(M*L)*(∑ i,|(n i:ℝ)-1|) := by
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have he:0<ell i:=hL.trans_le (hEll i)
  by_cases h1:n i=1
  · simp [ionicArtificialSelf,h1,hR0 i]
  by_cases h0:n i=0
  · simp [ionicArtificialSelf,h0]
    have H:C/(M*ell i)≤C/(M*L):=div_le_div_of_nonneg_left hC (by positivity)
      (mul_le_mul_of_nonneg_left (hEll i) hM.le)
    linarith only [H,hR0 i]
  · have h2:2≤n i:=by omega
    rw [ionicArtificialSelf,if_neg h1]
    have H: C*((n i:ℝ)+1)^2/(M*ell i)≤reserve i:=
      (actual_ionic_smear_cost_paid h2 hC hM hMbig he).trans (hR i h2)
    have H':0≤C/(M*L)*|(n i:ℝ)-1|:=by positivity
    linarith

/-- Use separate positive defect, reserved repulsion and common
retained Coulomb budgets only once. Exterior terms are absorbed by
the exact chemical sum, no uniform site density needed. -/
theorem actual_defect_ledger_nonnegative (n:S→ℕ) (nF:ℕ) (μ c:ℝ)
    (hcount:(∑ i,n i)+nF=Fintype.card S)
    {reserve self D field exterior:ℝ}
    (hSelf:self≤reserve+c*(∑ i,|(n i:ℝ)-1|))
    (hField:field≤D) (hExterior:exterior≤-μ*(nF:ℝ)):
    (∑ i,μ*((n i:ℝ)-1))+c*(∑ i,|(n i:ℝ)-1|)+reserve-self+D-field-exterior≥0:=by
  rw [actual_assignment_chemical_sum n nF μ hcount]
  linarith only [hSelf,hField,hExterior]

/-- The actual nearest-neighbor sixth-power weights bound the atomic
cutoff aggregate relative to the genuine all-pair weight. -/
theorem actual_nearest_sixth_weight_le (r:S→S→ℝ) (s:S→ℝ) (nearest:S→S)
    (hne:∀i,nearest i≠i) (hs:∀i,s i=r i (nearest i)):
    (∑ i,((s i)^6)⁻¹)≤2*londonWeight r:=by
  unfold londonWeight orderedPairWeight
  have H:(∑ i,((s i)^6)⁻¹)≤∑ i,∑ j∈Finset.univ.erase i,((r i j)^6)⁻¹:=by
    apply Finset.sum_le_sum
    intro i _
    rw [hs i]
    exact Finset.single_le_sum (f:=fun j=>((r i j)^6)⁻¹) (fun j _=>by positivity) (Finset.mem_erase.mpr ⟨hne i,Finset.mem_univ _⟩)
  linarith only [H]

theorem actual_atomic_baseline_relative (r:S→S→ℝ) (s e:S→ℝ) (nearest:S→S)
    {ε:ℝ} (hε:0≤ε)
    (hne:∀i,nearest i≠i) (hs:∀i,s i=r i (nearest i))
    (hE:∀i,|e i+1/2|≤ε*((s i)^6)⁻¹):
    |(∑ i,e i)+(Fintype.card S:ℝ)/2|≤2*ε*londonWeight r:=by
  have H:=actual_nearest_sixth_weight_le r s nearest hne hs
  have hSum:(∑ i,e i)+(Fintype.card S:ℝ)/2=∑ i,(e i+1/2):=by
    rw [Finset.sum_add_distrib]
    simp
    ring
  rw [hSum]
  calc
    _≤∑ i,|e i+1/2|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑ i,ε*((s i)^6)⁻¹:=Finset.sum_le_sum (fun i _=>hE i)
    _=ε*(∑ i,((s i)^6)⁻¹):=by rw [Finset.mul_sum]
    _≤_:=by nlinarith only [mul_le_mul_of_nonneg_left H hε]

variable {I:Type*} [Fintype I] [DecidableEq I]
variable {η:Type*} [Fintype η]

/-- Actual neutral finite-mode lower bound joined to ionic count and
electrostatic ledger at one localized assignment. All form readouts
are per physical component: CCR and local pair calibration, local
ionic/exterior/self potentials and actual energy decomposition.
No full sector lower bound or global pair error is supplied. -/
theorem actual_assignment_relative_lower
    (r:S→S→ℝ) (neutral:Finset S) (site:I→S) (a:I→ℝ) (K:I→I→ℝ)
    (n:S→ℕ) (nF:ℕ) (μ c:ℝ) (hcount:(∑ i,n i)+nF=Fintype.card S)
    {g κ mass α δ C base E reserve self D field exterior loss:ℝ}
    (hg:0<g) (hκ:0≤κ) (hm:0≤mass) (ha0:∀i,0≤a i)
    (ha:∀ i,g≤α*a i) (hBudget:(1+(κ/(2*g))^2)*α≤1-δ) (hC:0≤C)
    (hSym:∀i j,K i j=K j i)
    (hK:∀p q,|tensorPair K p q|≤κ*Real.sqrt (euclidSq p)*Real.sqrt (euclidSq q))
    (b cr:I→η→ℝ)
    (hPairSym:∀i j,rowDot (b i) (cr j)=rowDot (b j) (cr i))
    (hCCR:∀j l,rowDot (cr j) (cr l)=rowDot (b l) (b j)+(if j=l then mass else 0))
    (hSite:∀i,site i∈neutral)
    (hZero:∀ i j,site i=site j→K i j=0)
    (hPair:∀i∈neutral,∀j∈neutral.erase i,
      (∑ u∈Finset.univ.filter (fun u=>site u=i),∑ v∈Finset.univ.filter (fun v=>site v=j),
          (K u v)^2/(α*a u+α*a v))≤C*((r i j)^6)⁻¹)
    (hSelf:self≤reserve+c*(∑ i,|(n i:ℝ)-1|))
    (hField:field≤D) (hExterior:exterior≤-μ*(nF:ℝ))
    (hLoss:loss≤δ*modeEnergy a b)
    (hEnergy:base*mass+modeEnergy a b+pairCreationForm K b cr-loss+
      mass*((∑ i,μ*((n i:ℝ)-1))+c*(∑ i,|(n i:ℝ)-1|)+reserve-self+D-field-exterior)≤E):
    mass*(base-C*londonWeight r)≤E := by
  have hD:=actual_defect_ledger_nonnegative n nF μ c hcount hSelf hField hExterior
  have hD':0≤mass*((∑ i,μ*((n i:ℝ)-1))+c*(∑ i,|(n i:ℝ)-1|)+reserve-self+D-field-exterior):=
    mul_nonneg hm hD
  have hN:=actual_finite_neutral_lower a K hg hκ hm ha0 ha hBudget hSym hK b cr hPairSym hCCR
  have hT:=actual_pair_trace_relative r neutral site (fun i=>α*a i) K hC hSite hZero hPair
  have H:=mul_le_mul_of_nonneg_left hT hm
  nlinarith only [hD',hN,H,hEnergy,hLoss]

/-- Actual product IMS partition weights sum to one. Summing lower
bounds with count-independent relative error preserves the same
relative W6, not an absolute O(N) remainder. -/
theorem actual_assignment_ims_sum {A:Type*} [Fintype A]
    (r:S→S→ℝ) (s e:S→ℝ) (nearest:S→S) (weight energy:A→ℝ)
    {ε C E:ℝ} (hε:0≤ε) (hne:∀i,nearest i≠i) (hs:∀i,s i=r i (nearest i))
    (hBase:∀i,|e i+1/2|≤ε*((s i)^6)⁻¹)
    (hWeight:∑ a,weight a=1) (hEnergy:∑ a,energy a=E)
    (hEach:∀a,weight a*((∑ i,e i)-C*londonWeight r)≤energy a):
    -((Fintype.card S:ℝ)/2)-(C+2*ε)*londonWeight r≤E:=by
  have H:=Finset.sum_le_sum (s:=Finset.univ) (fun a _=>hEach a)
  rw [←Finset.sum_mul,hWeight,one_mul,hEnergy] at H
  have h:=actual_atomic_baseline_relative r s e nearest hε hne hs hBase
  have h' := (abs_le.mp h).1
  linarith only [H,h']

#print axioms actual_ionic_local_cost
#print axioms actual_assignment_chemical_sum
#print axioms actual_all_ionic_self_paid
#print axioms actual_defect_ledger_nonnegative
#print axioms actual_atomic_baseline_relative
#print axioms actual_assignment_relative_lower
#print axioms actual_assignment_ims_sum
end
end LondonLower
