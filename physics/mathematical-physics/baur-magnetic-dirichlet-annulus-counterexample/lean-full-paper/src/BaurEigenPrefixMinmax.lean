import BaurOrderedEigenPrefix
noncomputable section
open Real Set Filter
open scoped Topology InnerProductSpace ComplexConjugate BigOperators
namespace BaurAnnulus
set_option maxHeartbeats 1800000
variable {E F:Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] [CompleteSpace E] [CompleteSpace F]

theorem baur_prefix_sum_norm {J:E→L[ℂ] F} {n:ℕ} (P:BaurEigenPrefix J n) (c:Fin n→ℂ):
    ‖∑ i,c i•P.v i‖^2=∑ i,‖c i‖^2 := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ),P.orthonormal.inner_sum]
  simp only [Complex.conj_mul',←Complex.ofReal_pow,RCLike.re_to_complex,Complex.re_sum,Complex.ofReal_re]

theorem baur_prefix_sum_mass {J:E→L[ℂ] F} {n:ℕ} (P:BaurEigenPrefix J n) (c:Fin n→ℂ):
    ‖J (∑ i,c i•P.v i)‖^2=∑ i,P.μ i*‖c i‖^2 := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ),←baur_gram_inner]
  have H:baurGram J (∑ i,c i•P.v i)=∑ i,(c i*(P.μ i:ℂ))•P.v i:=by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_smul,P.eigen,smul_smul]
  rw [H,P.orthonormal.inner_sum]
  simp only [←mul_assoc,Complex.conj_mul',←Complex.ofReal_pow,RCLike.re_to_complex,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Complex.mul_re,mul_comm]
  left
  rw [←Complex.ofReal_pow,Complex.ofReal_re]

theorem baur_linear_map_codim_kernel (k:ℕ) (A:(Fin (k+1)→ℂ)→ₗ[ℂ](Fin k→ℂ)):
    ∃ c,c≠0∧A c=0 := by
  by_contra h
  have hi:Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    intro c hc
    by_contra hn
    exact h ⟨c,hn,hc⟩
  have hr:=LinearMap.finrank_range_of_inj hi
  have hh:=Submodule.finrank_le (LinearMap.range A)
  have h1:Module.finrank ℂ (Fin (k+1)→ℂ)=k+1:=by simp
  have h2:Module.finrank ℂ (Fin k→ℂ)=k:=by simp
  rw [hr,h1,h2] at hh
  omega

def baurPrefixOrthMap {J:E→L[ℂ] F} {k:ℕ} (P:BaurEigenPrefix J (k+1)) (Z:Fin (k+1)→E):
    (Fin (k+1)→ℂ)→ₗ[ℂ](Fin k→ℂ) where
  toFun c j:=∑ i,c i*⟪P.v j.castSucc,Z i⟫_ℂ
  map_add' c d:=by funext j;simp [add_mul,Finset.sum_add_distrib]
  map_smul' a c:=by funext j;simp [Finset.mul_sum,mul_assoc]

theorem baur_prefix_obstruction {J:E→L[ℂ] F} {k:ℕ} (P:BaurEigenPrefix J (k+1)) (Z:Fin (k+1)→E):
    ∃ c:Fin (k+1)→ℂ,c≠0 ∧
      ‖J (∑ i,c i•Z i)‖^2≤P.μ (Fin.last k)*‖∑ i,c i•Z i‖^2 := by
  obtain ⟨c,hc,hA⟩:=baur_linear_map_codim_kernel k (baurPrefixOrthMap P Z)
  refine ⟨c,hc,P.maximal (Fin.last k) _ ?_⟩
  intro j hj
  induction j using Fin.lastCases with
  | last=>exact (lt_irrefl _ hj).elim
  | cast j=>
    rw [inner_sum]
    simp_rw [inner_smul_right]
    exact congrFun hA j

def BaurEnergyCeiling (J:E→L[ℂ] F) (n:ℕ) (γ:ℝ):Prop :=
  ∃ Z:Fin n→E,LinearIndependent ℂ Z ∧
    ∀ c:Fin n→ℂ,‖∑ i,c i•Z i‖^2-‖J (∑ i,c i•Z i)‖^2≤γ*‖J (∑ i,c i•Z i)‖^2

theorem baur_prefix_ceiling_lower {J:E→L[ℂ] F} {k:ℕ} (P:BaurEigenPrefix J (k+1)) {γ:ℝ}
    (h:BaurEnergyCeiling J (k+1) γ):
    1/P.μ (Fin.last k)-1≤γ := by
  obtain ⟨Z,hZ,hE⟩:=h
  obtain ⟨c,hc,hObs⟩:=baur_prefix_obstruction P Z
  let x:=∑ i,c i•Z i
  have hx:x≠0:=by
    intro hzero
    exact hc (funext (Fintype.linearIndependent_iff.mp hZ c hzero))
  have hxp:0<‖x‖^2:=sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hγ:=hE c
  change ‖x‖^2-‖J x‖^2≤γ*‖J x‖^2 at hγ
  have hJx:0<‖J x‖^2:=by
    by_contra! H
    have hz:‖J x‖^2=0:=le_antisymm H (sq_nonneg _)
    rw [hz] at hγ
    simp at hγ
    exact hx hγ
  have hγp:0<1+γ:=by
    by_contra! H
    have H':(1+γ)*‖J x‖^2≤0:=mul_nonpos_of_nonpos_of_nonneg H hJx.le
    nlinarith
  change ‖J x‖^2≤P.μ (Fin.last k)*‖x‖^2 at hObs
  have H:=mul_le_mul_of_nonneg_left hObs hγp.le
  have H':1≤(1+γ)*P.μ (Fin.last k):=by
    by_contra! hh
    have H2:=mul_lt_mul_of_pos_right hh hxp
    nlinarith
  have H3:1/P.μ (Fin.last k)≤1+γ:=(div_le_iff₀ (P.pos _)).mpr (by linarith)
  linarith

theorem baur_prefix_ceiling_attained {J:E→L[ℂ] F} {k:ℕ} (P:BaurEigenPrefix J (k+1)):
    BaurEnergyCeiling J (k+1) (1/P.μ (Fin.last k)-1) := by
  refine ⟨P.v,P.orthonormal.linearIndependent,?_⟩
  intro c
  have H:P.μ (Fin.last k)*‖∑ i,c i•P.v i‖^2≤‖J (∑ i,c i•P.v i)‖^2:=by
    rw [baur_prefix_sum_norm,baur_prefix_sum_mass,Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_right
      (baur_eigen_prefix_antitone P (show i≤Fin.last k by exact Fin.le_last i)) (sq_nonneg _))
  have H':‖∑ i,c i•P.v i‖^2≤‖J (∑ i,c i•P.v i)‖^2/P.μ (Fin.last k):=
    (le_div_iff₀ (P.pos _)).mpr (by linarith)
  calc
    _≤‖J (∑ i,c i•P.v i)‖^2/P.μ (Fin.last k)-‖J (∑ i,c i•P.v i)‖^2:=sub_le_sub_right H' _
    _=_:=by ring

def baurMinmaxRate (J:E→L[ℂ] F) (n:ℕ):ℝ:=sInf {γ:ℝ|BaurEnergyCeiling J n γ}

theorem baur_prefix_minmax {J:E→L[ℂ] F} {k:ℕ} (P:BaurEigenPrefix J (k+1)):
    baurMinmaxRate J (k+1)=1/P.μ (Fin.last k)-1 := by
  have H:∀ γ∈{γ:ℝ|BaurEnergyCeiling J (k+1) γ},1/P.μ (Fin.last k)-1≤γ:=fun γ h=>baur_prefix_ceiling_lower P h
  have hm:1/P.μ (Fin.last k)-1∈{γ:ℝ|BaurEnergyCeiling J (k+1) γ}:=baur_prefix_ceiling_attained P
  exact le_antisymm (csInf_le ⟨_,H⟩ hm) (le_csInf ⟨_,hm⟩ H)

#print axioms baur_prefix_sum_mass
#print axioms baur_prefix_obstruction
#print axioms baur_prefix_ceiling_lower
#print axioms baur_prefix_minmax
end BaurAnnulus
