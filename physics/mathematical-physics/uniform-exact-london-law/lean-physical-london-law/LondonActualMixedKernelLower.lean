import LondonActualAdaptiveTaylorCompression
namespace LondonLower
noncomputable section
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 24000000
set_option linter.unusedSectionVars false
variable {S:Type*} [Fintype S] [DecidableEq S]
variable (I:S→Type*) [∀s,Fintype (I s)] [∀s,DecidableEq (I s)]

lemma london_tensor_pair_add {J:Type*}[Fintype J](K L:J→J→ℝ)(p q:J→ℝ):
    tensorPair (fun i j=>K i j+L i j) p q=tensorPair K p q+tensorPair L p q:=by
  unfold tensorPair
  simp_rw [mul_add,add_mul,Finset.sum_add_distrib]

lemma london_site_pair_energy_add {J:Type*}[Fintype J][DecidableEq J](home:J→S)(F:LondonSiteOccupation home→ℝ)(K L:J→J→ℝ):
    londonSitePairEnergy home F (fun i j=>K i j+L i j)=londonSitePairEnergy home F K+londonSitePairEnergy home F L:=by
  unfold londonSitePairEnergy
  simp_rw [add_mul,Finset.sum_add_distrib]

/-- Joint creation kernel from actual dipole and actual Coulomb
Taylor residual; the latter must be included in the square
completion, not bounded by a raw extensive norm. Retains an explicit
positive free-energy reserve. -/
theorem actual_london_mixed_kernel_lower
    (a:(s:S)→I s→ℝ)(v:LondonTensorH I)
    (K L:(Σ s:S,I s)→(Σ s:S,I s)→ℝ)
    (ED ER:ℝ){g κ r α η θ:ℝ}(hg:0<g)(hκ:0≤κ)(hr:0≤r)
    (ha0:∀s i,0≤a s i)(ha:∀s i,g≤α*a s i)
    (hBudget:(1+((κ+r)/(2*g))^2)*α≤1-η-7*r/g-θ)
    (hKS:∀i j,K i j=K j i)(hK0:∀i j,i.1=j.1→K i j=0)
    (hLS:∀i j,L i j=L j i)(hL0:∀i j,i.1=j.1→L i j=0)
    (hKN:∀p q,|tensorPair K p q|≤κ*Real.sqrt (euclidSq p)*Real.sqrt (euclidSq q))
    (hLN:∀p q,|tensorPair L p q|≤r*Real.sqrt (euclidSq p)*Real.sqrt (euclidSq q))
    (hD:let F:=fun c:LondonSiteOccupation (fun i:Σs:S,I s=>i.1)=>v ((londonTensorOccupationEquiv I).symm c)
        |ED-londonSitePairEnergy (fun i:Σs:S,I s=>i.1) F K|≤η*londonTensorFreeEnergy I a v)
    (hR:let F:=fun c:LondonSiteOccupation (fun i:Σs:S,I s=>i.1)=>v ((londonTensorOccupationEquiv I).symm c)
        |ER-londonSitePairEnergy (fun i:Σs:S,I s=>i.1) F L|≤(7*r/g)*londonTensorFreeEnergy I a v):
    -‖v‖^2*(1/2:ℝ)*(∑i:Σs:S,I s,∑j:Σs:S,I s,(K i j+L i j)^2/(α*a i.1 i.2+α*a j.1 j.2))≤
      (1-θ)*londonTensorFreeEnergy I a v+ED+ER:=by
  let home:=fun i:Σs:S,I s=>i.1
  let F:=fun c:LondonSiteOccupation home=>v ((londonTensorOccupationEquiv I).symm c)
  let M:=fun i j=>K i j+L i j
  have hM:∀i j,M i j=M j i:=fun i j=>by simp [M,hKS i j,hLS i j]
  have hM0:∀i j,home i=home j→M i j=0:=fun i j h=>by simp [M,hK0 i j h,hL0 i j h]
  have hNorm(p q:(Σs:S,I s)→ℝ):|tensorPair M p q|≤(κ+r)*Real.sqrt (euclidSq p)*Real.sqrt (euclidSq q):=by
    rw [show M=(fun i j=>K i j+L i j) by rfl,london_tensor_pair_add]
    exact (abs_add_le _ _).trans ((add_le_add (hKN p q) (hLN p q)).trans_eq (by ring))
  have hB:(1+((κ+r)/(2*g))^2)*α≤1-(η+7*r/g+θ):=by linarith only [hBudget]
  have H:=actual_london_finite_site_neutral_lower home F (fun i=>a i.1 i.2) M hg (add_nonneg hκ hr)
    (fun i=>ha0 _ _) (fun i=>ha _ _) hB hM hM0 hNorm
  have hF:=actual_london_tensor_fock_energy I a v
  change euclidSq F=‖v‖^2 ∧ londonSiteFreeEnergy home F (fun i=>a i.1 i.2)=londonTensorFreeEnergy I a v at hF
  rw [hF.1,hF.2] at H
  unfold M at H
  rw [london_site_pair_energy_add] at H
  change |ED-londonSitePairEnergy home F K|≤η*londonTensorFreeEnergy I a v at hD
  change |ER-londonSitePairEnergy home F L|≤(7*r/g)*londonTensorFreeEnergy I a v at hR
  have HD:-(η*londonTensorFreeEnergy I a v)≤ED-londonSitePairEnergy home F K:=(abs_le.mp hD).1
  have HR:-(7*r/g*londonTensorFreeEnergy I a v)≤ER-londonSitePairEnergy home F L:=(abs_le.mp hR).1
  linarith only [H,HD,HR]

/-- Young splitting of the combined response trace controls the true
Taylor contribution by its unweighted square trace and the local gap,
with no Galerkin dimension dependence. -/
theorem actual_london_mixed_kernel_trace
    (a:(s:S)→I s→ℝ)(K L:(Σs:S,I s)→(Σs:S,I s)→ℝ)
    {g α ε B D:ℝ}(hg:0<g)(hα:0<α)(hε:0<ε)(ha:∀s i,g≤a s i)
    (hK:(∑i:Σs:S,I s,∑j:Σs:S,I s,(K i j)^2/(a i.1 i.2+a j.1 j.2))≤B)
    (hL:(∑i:Σs:S,I s,∑j:Σs:S,I s,(L i j)^2)≤D):
    (1/2:ℝ)*(∑i:Σs:S,I s,∑j:Σs:S,I s,(K i j+L i j)^2/(α*a i.1 i.2+α*a j.1 j.2))≤
      ((1+ε)*B+(1+ε⁻¹)*D/(2*g))/(2*α):=by
  have hYoung(x y:ℝ):(x+y)^2≤(1+ε)*x^2+(1+ε⁻¹)*y^2:=by
    have H:0≤(ε*x-y)^2:=sq_nonneg _
    have E:ε*((1+ε)*x^2+(1+ε⁻¹)*y^2-(x+y)^2)=(ε*x-y)^2:=by field_simp;ring
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (E.symm ▸ H) hε)
  let J:=Σs:S,I s
  let d:=fun i j:J=>a i.1 i.2+a j.1 j.2
  have hd(i j:J):0<d i j:=by unfold d;linarith only [ha i.1 i.2,ha j.1 j.2,hg]
  have hS(i j:J):2*g≤d i j:=by unfold d;linarith only [ha i.1 i.2,ha j.1 j.2]
  have hP(i j:J):(K i j+L i j)^2/(α*a i.1 i.2+α*a j.1 j.2)≤
      (1/α)*((1+ε)*(K i j)^2/(d i j)+(1+ε⁻¹)*(L i j)^2/(2*g)):=by
    have hD:α*a i.1 i.2+α*a j.1 j.2=α*d i j:=by unfold d;ring
    rw [hD,div_mul_eq_div_div_swap]
    -- factor 1/alpha and compare the actual denominator to the gap.
    have H:(K i j+L i j)^2/(d i j)≤
      (1+ε)*(K i j)^2/(d i j)+(1+ε⁻¹)*(L i j)^2/(2*g):=by
      calc
        _≤((1+ε)*(K i j)^2+(1+ε⁻¹)*(L i j)^2)/(d i j):=
          div_le_div_of_nonneg_right (hYoung _ _) (hd i j).le
        _=(1+ε)*(K i j)^2/(d i j)+(1+ε⁻¹)*(L i j)^2/(d i j):=by ring
        _≤_:=by gcongr; exact hS i j
    exact (div_le_div_of_nonneg_right H hα.le).trans_eq (by ring)
  have H:(∑i:J,∑j:J,(K i j+L i j)^2/(α*a i.1 i.2+α*a j.1 j.2))≤
      ∑i:J,∑j:J,(1/α)*((1+ε)*(K i j)^2/(d i j)+(1+ε⁻¹)*(L i j)^2/(2*g)):=
    Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>hP i j))
  have he:(∑i:J,∑j:J,(1/α)*((1+ε)*(K i j)^2/(d i j)+(1+ε⁻¹)*(L i j)^2/(2*g)))=
    (1/α)*((1+ε)*(∑i:J,∑j:J,(K i j)^2/(d i j))+
      (1+ε⁻¹)*(∑i:J,∑j:J,(L i j)^2)/(2*g)):=by
    simp_rw [show ∀(i j:J),(1+ε)*(K i j)^2/d i j=(1+ε)*((K i j)^2/d i j) by intro i j;ring,
      show ∀(i j:J),(1+ε⁻¹)*(L i j)^2/(2*g)=((1+ε⁻¹)/(2*g))*(L i j)^2 by intro i j;ring,
      ←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum]
    ring
  rw [he] at H
  calc
    _≤(1/2:ℝ)*((1/α)*((1+ε)*(∑i:J,∑j:J,(K i j)^2/(d i j))+
      (1+ε⁻¹)*(∑i:J,∑j:J,(L i j)^2)/(2*g))):=mul_le_mul_of_nonneg_left H (by norm_num)
    _≤(1/2:ℝ)*((1/α)*((1+ε)*B+(1+ε⁻¹)*D/(2*g))):=by gcongr
    _=_:=by ring

#print axioms actual_london_mixed_kernel_lower
#print axioms actual_london_mixed_kernel_trace
end
end LondonLower
