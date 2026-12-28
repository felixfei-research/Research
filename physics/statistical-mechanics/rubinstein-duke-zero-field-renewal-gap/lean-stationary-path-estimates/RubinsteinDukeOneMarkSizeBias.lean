import RubinsteinDukeConditionalCubicLimit

open Finset
open scoped BigOperators
namespace RubinsteinDuke

abbrev RDOccMarkPair (n:ℕ):=Σ S:Finset (Fin (n+1)),{i:Fin (n+1)//i∈S}

noncomputable def rdOccMarkToOne (n:ℕ)(p:RDOccMarkPair n):RDOneMark n:=
  ⟨(p.1,{p.2.val}),by exact ⟨Finset.singleton_subset_iff.mpr p.2.property,by simp⟩⟩

/-- A native one-mark state is exactly an occupation configuration and
one of its occupied sites, with no multiplicity from rank labels. -/
noncomputable def rdOccMarkEquiv (n:ℕ):RDOccMarkPair n≃RDOneMark n:=
  Equiv.ofBijective (rdOccMarkToOne n) (by
    constructor
    · intro p q h
      obtain ⟨S,i⟩:=p
      obtain ⟨T,j⟩:=q
      have hS:S=T:=congrArg (fun r:RDOneMark n=>r.val.1) h
      subst T
      have hJ:({i.val}:Finset (Fin (n+1)))={j.val}:=congrArg (fun r:RDOneMark n=>r.val.2) h
      have hi:i.val=j.val:=Finset.singleton_inj.mp hJ
      have he:i=j:=Subtype.ext hi
      subst j
      rfl
    · intro p
      obtain ⟨i,hi⟩:=Finset.card_eq_one.mp p.property.2
      have hmem:i∈p.val.1:=p.property.1 (by rw [hi];simp)
      refine ⟨⟨p.val.1,⟨i,hmem⟩⟩,?_⟩
      apply Subtype.ext
      exact Prod.ext rfl hi.symm)

theorem rd_one_mark_weighted_sum (n:ℕ)(d:ℝ)(hd:0≤d)(F:Finset (Fin (n+1))→ℝ):
    (∑ p:RDOneMark n,markWeight d p*F p.val.1)=
      (2*d+1)^(n+1)*rdExpectation (occDensity d) (fun S=>rdParticleNumber S*F S):=by
  classical
  have H:= (rdOccMarkEquiv n).sum_comp (fun p:RDOneMark n=>markWeight d p*F p.val.1)
  rw [Fintype.sum_sigma] at H
  rw [←H]
  change _=(2*d+1)^(n+1)*(∑ S:Finset (Fin (n+1)),rdProductWeight (occDensity d) S*(rdParticleNumber S*F S))
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  have HE:∀ i:{i:Fin (n+1)//i∈S},markWeight d (rdOccMarkEquiv n ⟨S,i⟩)*F (rdOccMarkEquiv n ⟨S,i⟩).val.1=
    markWeight d (unmarkedState S)*F S:=by intro i;rfl
  simp_rw [HE]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
  rw [rd_product_weight_normalized_actual n d hd S]
  have hκ:2*d+1≠0:=by positivity
  unfold rdParticleNumber
  field_simp [hκ]
  <;> ring

noncomputable def rdOneMarkOccupationExpectation (n:ℕ)(d:ℝ)(F:Finset (Fin (n+1))→ℝ):ℝ:=
  (∑ p:RDOneMark n,markWeight d p*F p.val.1)/(∑ p:RDOneMark n,markWeight d p)

/-- Exact initial occupancy distribution induced by normalized reversible
one-mark weights, with size bias K/(rho L). -/
theorem rd_one_mark_occupation_size_bias (n:ℕ)(d:ℝ)(hd:0<d)(F:Finset (Fin (n+1))→ℝ):
    rdOneMarkOccupationExpectation n d F=
      rdExpectation (occDensity d) (fun S=>rdParticleNumber S*F S)/(occDensity d*rdLength n):=by
  unfold rdOneMarkOccupationExpectation
  rw [rd_one_mark_weighted_sum n d hd.le F]
  have hNorm:(∑ p:RDOneMark n,markWeight d p)=(2*d+1)^(n+1)*occDensity d*rdLength n:=by
    have H:=rd_one_mark_weighted_sum n d hd.le (fun _=>1)
    simp only [mul_one] at H
    rw [rdParticleNumber_mean] at H
    unfold rdLength
    linarith only [H]
  rw [hNorm]
  have hκ:0<2*d+1:=by positivity
  have hp:(2*d+1)^(n+1)≠0:=pow_ne_zero _ hκ.ne'
  have hρ:0<occDensity d:=by unfold occDensity;positivity
  have hL:=rd_length_pos n
  field_simp [hp,hρ.ne',hL.ne']
  <;> ring

theorem rd_particle_number_second_moment (n:ℕ)(ρ:ℝ):
    rdExpectation ρ (fun S:Finset (Fin (n+1))=> (rdParticleNumber S)^2)=
      ((rdLength n)^2-(rdLength n))*ρ^2+rdLength n*ρ:=by
  classical
  let I:=Fin (n+1)
  have hS:∀ S:Finset I,rdParticleNumber S=∑ i:I,indicatorAt S i:=by intro S;simp [rdParticleNumber,indicatorAt]
  have E:(fun S:Finset I=>(rdParticleNumber S)^2)=
      ∑ i:I,∑ j:I,(fun S:Finset I=>indicatorAt S i*indicatorAt S j):=by
    funext S
    simp only [Finset.sum_apply,hS,pow_two,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_comm
  rw [E,map_sum]
  simp_rw [map_sum]
  have H:∀ i j:I,rdExpectation ρ (fun S:Finset I=>indicatorAt S i*indicatorAt S j)=
      ρ^2+(if i=j then ρ-ρ^2 else 0):=by
    intro i j
    by_cases hij:i=j
    · subst j
      have E1:(fun S:Finset I=>indicatorAt S i*indicatorAt S i)=fun S=>indicatorAt S i:=by
        funext S;by_cases hi:i∈S <;> simp [indicatorAt,hi]
      rw [E1,rdExpectation_indicator]
      simp
    · rw [rdExpectation_indicator_pair ρ i j hij]
      simp [hij]
  calc
    _=∑ i:I,∑ j:I,(ρ^2+(if i=j then ρ-ρ^2 else 0)):=by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact H i j
    _=_:=by
      simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Fintype.sum_ite_eq]
      unfold I rdLength
      simp
      ring

theorem rd_particle_number_exact_variance (n:ℕ)(ρ:ℝ):
    rdExpectation ρ (fun S:Finset (Fin (n+1))=>(rdParticleNumber S-ρ*rdLength n)^2)=
      rdLength n*ρ*(1-ρ):=by
  let m:=ρ*rdLength n
  have E:(fun S:Finset (Fin (n+1))=>(rdParticleNumber S-m)^2)=
      (fun S=>rdParticleNumber S^2) + (-2*m) • (rdParticleNumber (n:=n))+(fun _=>m^2):=by
    funext S;change (rdParticleNumber S-m)^2=rdParticleNumber S^2+(-2*m)*rdParticleNumber S+m^2;ring
  change rdExpectation ρ (fun S:Finset (Fin (n+1))=>(rdParticleNumber S-m)^2)=_
  rw [E,map_add,map_add,map_smul,rd_particle_number_second_moment,rdParticleNumber_mean]
  have HH:rdExpectation (ι:=Fin (n+1)) ρ (fun _:Finset (Fin (n+1))=>m^2)=m^2:=by
    have h:(fun _:Finset (Fin (n+1))=>m^2) = m^2 • (fun _:Finset (Fin (n+1))=>(1:ℝ)):=by funext S;simp
    rw [h,map_smul,rdExpectation_one];simp
  rw [HH,smul_eq_mul]
  dsimp [m,rdLength]
  ring

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_one_mark_weighted_sum
#print axioms RubinsteinDuke.rd_one_mark_occupation_size_bias
#print axioms RubinsteinDuke.rd_particle_number_second_moment
#print axioms RubinsteinDuke.rd_particle_number_exact_variance
