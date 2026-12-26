import LondonActualPairCalibration

namespace LondonLower
noncomputable section
open scoped BigOperators
set_option maxHeartbeats 2000000

variable {S I H:Type*} [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I] [Fintype H]

/-- Actual finite assignment form readout. Each physical input is
separated: occupation counts, elementary Coulomb smearing/near
defect scalar budgets, Hilbert modes/CCR, actual per-pair calibration
from the standard hydrogen form lower-gap and resolvent convergence,
and the literal local form decomposition. No desired lower bound
for the physical assignment or all-N energy is a supplied field. -/
structure AssignmentReadout (r:S→S→ℝ) (C base mass E:ℝ) where
  neutral : Finset S
  site : I→S
  a : I→ℝ
  K : I→I→ℝ
  n : S→ℕ
  nF : ℕ
  μ : ℝ
  c : ℝ
  g : ℝ
  κ : ℝ
  α : ℝ
  δ : ℝ
  reserve : ℝ
  self : ℝ
  D : ℝ
  field : ℝ
  exterior : ℝ
  loss : ℝ
  b : I→H→ℝ
  cr : I→H→ℝ
  count : (∑ i,n i)+nF=Fintype.card S
  gap : 0<g
  norm_nonneg : 0≤κ
  mass_nonneg : 0≤mass
  energy_nonneg : ∀i,0≤a i
  scaled_gap : ∀i,g≤α*a i
  reserve_budget : (1+(κ/(2*g))^2)*α≤1-δ
  pair_sym : ∀i j,K i j=K j i
  tensor_norm : ∀p q,|tensorPair K p q|≤κ*Real.sqrt (euclidSq p)*Real.sqrt (euclidSq q)
  creation_sym : ∀i j,rowDot (b i) (cr j)=rowDot (b j) (cr i)
  ccr : ∀j l,rowDot (cr j) (cr l)=rowDot (b l) (b j)+(if j=l then mass else 0)
  actual_site : ∀u,site u∈neutral
  same_site_zero : ∀u v,site u=site v→K u v=0
  pair_calibration : ∀i∈neutral,∀j∈neutral.erase i,
      (∑ u∈Finset.univ.filter (fun u=>site u=i),∑ v∈Finset.univ.filter (fun v=>site v=j),
          (K u v)^2/(α*a u+α*a v))≤C*((r i j)^6)⁻¹
  ionic_self_budget : self≤reserve+c*(∑ i,|(n i:ℝ)-1|)
  field_budget : field≤D
  exterior_budget : exterior≤-μ*(nF:ℝ)
  neutral_error : loss≤δ*modeEnergy a b
  physical_form :
      base*mass+modeEnergy a b+pairCreationForm K b cr-loss+
        mass*((∑ i,μ*((n i:ℝ)-1))+c*(∑ i,|(n i:ℝ)-1|)+reserve-self+D-field-exterior)≤E

theorem actual_assignment_readout_lower (r:S→S→ℝ) {C base mass E:ℝ}
    (hC:0≤C) (M:AssignmentReadout (I:=I) (H:=H) r C base mass E):
    mass*(base-C*londonWeight r)≤E:=
  actual_assignment_relative_lower r M.neutral M.site M.a M.K M.n M.nF M.μ M.c M.count
    M.gap M.norm_nonneg M.mass_nonneg M.energy_nonneg M.scaled_gap M.reserve_budget hC
    M.pair_sym M.tensor_norm M.b M.cr M.creation_sym M.ccr M.actual_site M.same_site_zero
    M.pair_calibration M.ionic_self_budget M.field_budget M.exterior_budget M.neutral_error M.physical_form

/-- Actual assembled matching London lower bound in any finite mode/
assignment realization, relative to the named physical Coulomb
and spectral input. The common coefficient C=C6+error and atomic
relative error ε are independent of atom count; no N-dependent factor
loses the sixth-power pair weight. -/
theorem actual_london_lower_relative_main {A:Type*} [Fintype A]
    (r:S→S→ℝ) (s e:S→ℝ) (nearest:S→S) (weight energy:A→ℝ)
    {C6 ε η E:ℝ} (hC6:0≤C6) (hε:0≤ε) (hη:0≤η)
    (hne:∀i,nearest i≠i) (hs:∀i,s i=r i (nearest i))
    (hBase:∀i,|e i+1/2|≤ε*((s i)^6)⁻¹)
    (hMass:∑ a,weight a=1) (hIMS:∑ a,energy a=E)
    (provide:∀ a:A, AssignmentReadout (I:=I) (H:=H) r (C6+η) (∑ i,e i) (weight a) (energy a)):
    E+(Fintype.card S:ℝ)/2+C6*londonWeight r ≥ -(η+2*ε)*londonWeight r := by
  have H:=actual_assignment_ims_sum r s e nearest weight energy hε hne hs hBase hMass hIMS
    (fun a=>actual_assignment_readout_lower r (I:=I) (H:=H) (add_nonneg hC6 hη) (provide a))
  linarith only [H]

/-- Uniform tolerance quantifiers: if the two actual local error
budgets go to zero uniformly and the preceding physical data can be
realized for every separated finite configuration, the matching
relative lower follows independently of N and geometry. -/
theorem actual_uniform_london_lower_from_readouts
    {Config:Type*} (R E W N:Config→ℝ) (C6:ℝ)
    (hW:∀c,0≤W c) (ε η:ℝ→ℝ)
    (hSmall:∀ t>0,∃R₀:ℝ,∀r≥R₀,η r+2*ε r≤t)
    (hActual:∀c,E c+N c/2+C6*W c≥-(η (R c)+2*ε (R c))*W c):
    ∀ t>0,∃R₀:ℝ,∀c,R₀≤R c→E c+N c/2+C6*W c≥-t*W c:=by
  intro t ht
  obtain ⟨R₀,hR₀⟩:=hSmall t ht
  refine ⟨R₀,?_⟩
  intro c hc
  have H:=mul_le_mul_of_nonneg_right (hR₀ (R c) hc) (hW c)
  linarith only [H,hActual c]

#print axioms actual_assignment_readout_lower
#print axioms actual_london_lower_relative_main
#print axioms actual_uniform_london_lower_from_readouts
end
end LondonLower
