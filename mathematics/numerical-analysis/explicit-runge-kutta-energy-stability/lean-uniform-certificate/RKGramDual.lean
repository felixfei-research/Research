import RKUniform
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Topology.Sequences
import Mathlib.Topology.Order.Bornology
import Mathlib.Tactic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2

open scoped BigOperators Topology
open Set Filter
namespace RKCertificateDual
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]

def sumCone (P : Set E) (Q : I → E) : Set E :=
  {a | ∃ p ∈ P, ∃ γ : I → ℝ, (∀ i, 0 ≤ γ i) ∧ a = p + ∑ i, γ i • Q i}

theorem sumCone_closed (P : Set E) (Q : I → E) (hP : IsClosed P)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ∀ p ∈ P, 0 ≤ ℓ p) (hQ : ∀ i, 0 < ℓ (Q i)) :
    IsClosed (sumCone P Q) := by
  classical
  rw [← closure_subset_iff_isClosed]
  intro x hx
  obtain ⟨a,ha,hat⟩ := mem_closure_iff_seq_limit.mp hx
  choose p hp γ hg hpg using ha
  have hT : Tendsto (fun n => ℓ (a n)) atTop (nhds (ℓ x)) :=
    ℓ.continuous.continuousAt.tendsto.comp hat
  obtain ⟨U,hU⟩ := (Metric.isBounded_range_of_tendsto _ hT).bddAbove
  have bound (n : ℕ) (i : I) : γ n i ≤ U/ℓ (Q i) := by
    have hlo (j : I) : 0 ≤ γ n j * ℓ (Q j) := mul_nonneg (hg n j) (le_of_lt (hQ j))
    have hh : γ n i * ℓ (Q i) ≤ ∑ j, γ n j*ℓ (Q j) :=
      Finset.single_le_sum (fun j _ => hlo j) (Finset.mem_univ i)
    have he : ℓ (a n) = ℓ (p n) + ∑ j,γ n j * ℓ (Q j) := by
      rw [hpg n,map_add,map_sum]
      simp
    have hu := hU (Set.mem_range_self n)
    rw [he] at hu
    exact (le_div_iff₀ (hQ i)).mpr (by linarith [hℓ (p n) (hp n)])
  let box : Set (I → ℝ) := Set.pi Set.univ (fun i => Set.Icc 0 (U/ℓ (Q i)))
  have hbox : IsCompact box := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hγ : ∀ n, γ n ∈ box := fun n i _ => ⟨hg n i,bound n i⟩
  obtain ⟨v,hv,φ,hφ,hvt⟩ := hbox.tendsto_subseq hγ
  have ha' := hat.comp hφ.tendsto_atTop
  have hlin : Continuous (fun v : I → ℝ => ∑ i,v i • Q i) := by fun_prop
  have hv' := hlin.continuousAt.tendsto.comp hvt
  have hp' : Tendsto (p ∘ φ) atTop (nhds (x-∑ i,v i • Q i)) := by
    convert ha'.sub hv' using 1
    funext n
    simp only [Function.comp_apply]
    rw [hpg (φ n),add_sub_cancel_right]
  have hlim := hP.mem_of_tendsto hp' (Eventually.of_forall (fun n => hp (φ n)))
  exact ⟨_,hlim,v,(fun i => (hv i (Set.mem_univ i)).1),(sub_add_cancel _ _).symm⟩

theorem sumCone_zero (P : Set E) (Q : I → E) (hp : 0 ∈ P) : 0 ∈ sumCone P Q :=
  ⟨0,hp,fun _ => 0,fun _ => le_rfl,by simp⟩

theorem sumCone_add (P : Set E) (Q : I → E)
    (hp : ∀ a ∈ P, ∀ b ∈ P, a+b∈P) {a b : E}
    (ha : a∈sumCone P Q) (hb : b∈sumCone P Q) : a+b∈sumCone P Q := by
  rcases ha with ⟨x,hx,u,hu,rfl⟩
  rcases hb with ⟨y,hy,v,hv,rfl⟩
  refine ⟨x+y,hp _ hx _ hy,fun i => u i+v i,fun i => add_nonneg (hu i) (hv i),?_⟩
  simp_rw [add_smul,Finset.sum_add_distrib]
  abel

theorem sumCone_smul (P : Set E) (Q : I → E)
    (hp : ∀ (t : ℝ), 0 ≤ t → ∀ a∈P, t • a∈P) {a : E}
    (ha : a∈sumCone P Q) (t : ℝ) (ht : 0 ≤ t) : t • a∈sumCone P Q := by
  rcases ha with ⟨x,hx,u,hu,rfl⟩
  refine ⟨t • x,hp t ht _ hx,fun i => t*u i,fun i => mul_nonneg ht (hu i),?_⟩
  simp_rw [smul_add,Finset.smul_sum,smul_smul]

theorem sumCone_dual_criterion (P : Set E) (Q : I → E) (hP : IsClosed P)
    (hzero : 0∈P) (hadd : ∀ a ∈ P, ∀ b ∈ P, a+b∈P)
    (hsmul : ∀ (t : ℝ), 0 ≤ t → ∀ a∈P, t • a∈P)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ∀ p∈P, 0 ≤ ℓ p) (hQ : ∀ i, 0 < ℓ (Q i))
    (x : E) :
    x∈sumCone P Q ↔ ∀ f : E →L[ℝ] ℝ, (∀ p∈P, 0 ≤ f p) →
      (∀ i, 0 ≤ f (Q i)) → 0 ≤ f x := by
  classical
  constructor
  · rintro ⟨p,hp,γ,hγ,rfl⟩ f hf hg
    rw [map_add,map_sum]
    apply add_nonneg (hf p hp)
    exact Finset.sum_nonneg fun i _ => by simpa using mul_nonneg (hγ i) (hg i)
  · intro h
    by_contra hn
    have hc : Convex ℝ (sumCone P Q) := by
      intro a ha b hb u v hu hv _
      exact sumCone_add P Q hadd (sumCone_smul P Q hsmul ha u hu) (sumCone_smul P Q hsmul hb v hv)
    obtain ⟨f,c,hfc,hcf⟩ := geometric_hahn_banach_point_closed hc
      (sumCone_closed P Q hP ℓ hℓ hQ) hn
    have hc0 : c < 0 := by simpa using hcf 0 (sumCone_zero P Q hzero)
    have hp (a) (ha : a∈sumCone P Q) : 0 ≤ f a := by
      by_contra! hneg
      let t := (c-1)/f a
      have ht : 0 ≤ t := by
        dsimp [t]
        rw [div_eq_mul_inv]
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (inv_nonpos.mpr (le_of_lt hneg))
      have hca := hcf (t • a) (sumCone_smul P Q hsmul ha t ht)
      rw [map_smul,smul_eq_mul] at hca
      have he : t*f a=c-1 := by dsimp [t]; exact div_mul_cancel₀ _ (ne_of_lt hneg)
      linarith
    have hP' (p : E) (hpi : p∈P) : 0 ≤ f p :=
      hp p ⟨p,hpi,fun _ => 0,fun _ => le_rfl,by simp⟩
    have hQi (i : I) : 0 ≤ f (Q i) := by
      refine hp _ ⟨0,hzero,fun j => if j=i then 1 else 0,fun j => by change 0 ≤ (if j=i then (1:ℝ) else 0); split_ifs <;> norm_num,?_⟩
      simp [ite_smul]
    linarith [h f hP' hQi]
#print axioms sumCone_dual_criterion
end RKCertificateDual
open scoped Matrix InnerProductSpace BigOperators Topology
open Set
namespace RKCertificateDual
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev Flat (I : Type*) := EuclideanSpace ℝ (I×I)

def flatten (M : Matrix I I ℝ) : Flat I := WithLp.toLp 2 (fun i => M i.1 i.2)
def unflatten (v : Flat I) : Matrix I I ℝ := fun i j => v (i,j)

theorem unflatten_flatten (M : Matrix I I ℝ) : unflatten (flatten M) = M := rfl
theorem flatten_unflatten (v : Flat I) : flatten (unflatten v) = v := by
  apply (EuclideanSpace.equiv (I×I) ℝ).injective
  funext i
  cases i
  rfl

def frobenius (M N : Matrix I I ℝ) : ℝ := ∑ i,∑ j,M i j*N i j

theorem frobenius_flat (M N : Matrix I I ℝ) : ⟪flatten M, flatten N⟫_ℝ = frobenius M N := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [flatten,frobenius,dotProduct,Fintype.sum_prod_type,mul_comm]

theorem frobenius_transpose_swap (M N : Matrix I I ℝ) :
    frobenius M Nᵀ = frobenius Mᵀ N := by
  unfold frobenius
  rw [Finset.sum_comm]
  rfl

def symmPart (M : Matrix I I ℝ) : Matrix I I ℝ := (1/2:ℝ) • (M+Mᵀ)

theorem frob_symmPart_right (M N : Matrix I I ℝ) (hM : Mᵀ=M) :
    frobenius M (symmPart N)=frobenius M N := by
  have h₁ : frobenius M Nᵀ = frobenius M N :=
    (frobenius_transpose_swap M N).trans (congrArg (fun U => frobenius U N) hM)
  unfold symmPart
  change (∑ i,∑ j,M i j * ((1/2) * (N i j + Nᵀ i j))) = _
  simp_rw [mul_add,Finset.sum_add_distrib]
  have hg (U : Matrix I I ℝ) :
      (∑ i,∑ j,M i j * ((1/2)*U i j)) = (1/2)*frobenius M U := by
    unfold frobenius
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  rw [hg,hg,h₁]
  ring

theorem symmPart_isSymm (M : Matrix I I ℝ) : (symmPart M)ᵀ = symmPart M := by
  ext i j
  change (1/2:ℝ)*(M j i+M i j)=(1/2)*(M i j+M j i)
  ring

def psdFlat : Set (Flat I) := {v | (unflatten v).PosSemidef}

theorem isClosed_psdFlat : IsClosed (psdFlat (I:=I)) := by
  let S : Set (Flat I) := ⋂ i : I, ⋂ j : I, {v | v (i,j)=v (j,i)}
  let T : Set (Flat I) := ⋂ a : I → ℝ, {v | 0 ≤ ∑ i,∑ j,a i * (v (i,j)*a j)}
  have hs : IsClosed S := isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_eq (EuclideanSpace.proj (i,j)).continuous (EuclideanSpace.proj (j,i)).continuous
  have ht : IsClosed T := isClosed_iInter fun a => by
    have hc (i j : I) : Continuous (fun v : Flat I => a i*(v (i,j)*a j)) :=
      continuous_const.mul ((EuclideanSpace.proj (i,j)).continuous.mul continuous_const)
    exact isClosed_le continuous_const (continuous_finset_sum _ fun i _ =>
      continuous_finset_sum _ fun j _ => hc i j)
  have he : psdFlat (I:=I) = S ∩ T := by
    ext v
    simp only [psdFlat,S,T,mem_setOf_eq,mem_inter_iff,mem_iInter,Matrix.PosSemidef,
      Matrix.IsHermitian,Matrix.ext_iff, Matrix.conjTranspose_apply,star_trivial,
      starRingEnd_apply,unflatten,Matrix.mulVec,dotProduct,Finset.mul_sum]
    constructor
    · rintro ⟨h,q⟩
      refine ⟨?_,q⟩
      funext i j
      have e := congrFun (congrFun h i) j
      simpa [unflatten] using e.symm
    · rintro ⟨h,q⟩
      refine ⟨?_,q⟩
      ext i j
      have e := congrFun (congrFun h i) j
      simpa [unflatten] using e.symm
  rw [he]
  exact hs.inter ht

theorem psd_dual_from_outer (M : Matrix I I ℝ) (hM : Mᵀ=M)
    (hp : ∀ S : Matrix I I ℝ, S.PosSemidef → 0 ≤ frobenius S M) :
    M.PosSemidef := by
  refine ⟨?_,fun v => ?_⟩
  · simpa [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using hM
  · let S := Matrix.vecMulVec v v
    have hS : S.PosSemidef := by
      let U : Matrix I Unit ℝ := fun i _ => v i
      have he : S=U*Uᴴ := by ext i j; simp [S,U,Matrix.mul_apply, Matrix.vecMulVec_apply]
      exact he ▸ Matrix.posSemidef_self_mul_conjTranspose U
    have hn := hp S hS
    unfold S frobenius at hn
    simp only [Matrix.vecMulVec_apply] at hn
    unfold Matrix.mulVec dotProduct
    simp_rw [star_trivial,Finset.mul_sum]
    convert hn using 1
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring

#print axioms isClosed_psdFlat
#print axioms psd_dual_from_outer
end
end RKCertificateDual
open scoped Matrix InnerProductSpace BigOperators
namespace RKCertificateDual
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def gram (p : I → H) : Matrix I I ℝ := fun i j => ⟪p i,p j⟫_ℝ

theorem gram_psd (p : I → H) : (gram p).PosSemidef := by
  refine ⟨?_,fun v => ?_⟩
  · ext i j
    simp [gram,real_inner_comm]
  · have hh := RKUniform.outer_pairing v p
    unfold RKUniform.pairing at hh
    have he : (star v ⬝ᵥ (gram p *ᵥ v)) =
        ∑ i,∑ j,v i * v j * ⟪p i,p j⟫_ℝ := by
      simp only [star_trivial,Matrix.mulVec,dotProduct,Finset.mul_sum,gram]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      ring
    rw [he,hh]
    positivity

theorem frobenius_gram_pairing (M : Matrix I I ℝ) (p : I → H) :
    frobenius M (gram p) = RKUniform.pairing M p := rfl

theorem gram_with_unit_of_psd (G : Matrix I I ℝ) (hG : G.PosSemidef) :
    ∃ (u : EuclideanSpace ℝ (Option I)) (p : I → EuclideanSpace ℝ (Option I)),
      ‖u‖=1 ∧ (∀ i, ⟪u,p i⟫_ℝ=0) ∧ gram p=G := by
  classical
  obtain ⟨B,rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hG
  let u : EuclideanSpace ℝ (Option I) := WithLp.toLp 2 (fun i => i.elim 1 (fun _ => 0))
  let p (j : I) : EuclideanSpace ℝ (Option I) := WithLp.toLp 2 (fun i => i.elim 0 (fun i => B i j))
  have huo : ⟪u,u⟫_ℝ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [u,dotProduct,Fintype.sum_option]
  refine ⟨u,p, ?_, ?_, ?_⟩
  · rw [real_inner_self_eq_norm_sq] at huo
    nlinarith [norm_nonneg u]
  · intro i
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [u,p,dotProduct,Fintype.sum_option]
  · ext i j
    have hh : gram p i j = ⟪p i,p j⟫_ℝ := rfl
    rw [hh,EuclideanSpace.inner_eq_star_dotProduct,Matrix.mul_apply]
    simp [p,dotProduct,Fintype.sum_option,mul_comm]

theorem frob_psd_nonneg (M G : Matrix I I ℝ) (hM : M.PosSemidef) (hG : G.PosSemidef) :
    0 ≤ frobenius M G := by
  obtain ⟨u,p,_,_,he⟩ := gram_with_unit_of_psd G hG
  rw [← he,frobenius_gram_pairing]
  exact RKUniform.psd_pairing M hM p

theorem frobenius_comm (M G : Matrix I I ℝ) : frobenius M G=frobenius G M := by
  simp [frobenius,mul_comm]
#print axioms gram_with_unit_of_psd
#print axioms frob_psd_nonneg
end
end RKCertificateDual
open scoped Matrix InnerProductSpace BigOperators
namespace RKUniform
open RKCertificateDual
noncomputable section
variable {n : ℕ}

def uniformM (A : Tableau n) : Matrix (Fin n) (Fin n) ℝ := fun i j => m A.a A.b i j

theorem uniformM_symm (A : Tableau n) : (uniformM A)ᵀ=uniformM A := by
  ext i j; simp [uniformM,m]; ring

theorem q_symm (A : Tableau n) (ρ : ℝ) (e : Edges A) : (q A ρ e)ᵀ=q A ρ e := by
  ext i j; simp [q]; ring

theorem certificate_from_nonnegative_gram
    (A : Tableau n) (ρ : ℝ) (G₀ : Matrix (Fin n) (Fin n) ℝ) (hp : G₀.PosSemidef)
    (hstrict : ∀ e, 0 < frobenius (q A ρ e) G₀)
    (h : ∀ G : Matrix (Fin n) (Fin n) ℝ, G.PosSemidef →
      (∀ e, 0 ≤ frobenius (q A ρ e) G) → 0 ≤ frobenius (uniformM A) G) :
    ∃ γ : Edges A → ℝ, (∀ e, 0 ≤ γ e) ∧ (certificate A ρ γ).PosSemidef := by
  classical
  let P : Set (Flat (Fin n)) := psdFlat
  let Q (e : Edges A) := flatten (q A ρ e)
  let ℓ : Flat (Fin n) →L[ℝ] ℝ := innerSL ℝ (flatten G₀)
  have hzero : 0 ∈ P := Matrix.PosSemidef.zero
  have hadd (a) (ha : a∈P) (b) (hb : b∈P) : a+b∈P := by
    exact Matrix.PosSemidef.add ha hb
  have hsmul (t : ℝ) (ht : 0 ≤ t) (a) (ha : a∈P) : t • a∈P := by
    exact Matrix.PosSemidef.smul ha ht
  have hℓ (a : Flat (Fin n)) (ha : a∈P) : 0 ≤ ℓ a := by
    change 0 ≤ ⟪flatten G₀,a⟫_ℝ
    rw [← flatten_unflatten a, frobenius_flat]
    exact frob_psd_nonneg G₀ (unflatten a) hp ha
  have hQ (e) : 0 < ℓ (Q e) := by
    change 0 < ⟪flatten G₀,flatten (q A ρ e)⟫_ℝ
    rw [frobenius_flat,frobenius_comm]
    exact hstrict e
  have hm : flatten (uniformM A)∈sumCone P Q := by
    apply (sumCone_dual_criterion P Q isClosed_psdFlat hzero hadd hsmul ℓ hℓ hQ _).mpr
    intro f hf hg
    let W := unflatten ((InnerProductSpace.toDual ℝ (Flat (Fin n))).symm f)
    let G := symmPart W
    have hEq (S : Matrix (Fin n) (Fin n) ℝ) (hs : Sᵀ=S) : f (flatten S) = frobenius S G := by
      have hu : ((InnerProductSpace.toDual ℝ (Flat (Fin n))).symm f) = flatten W :=
        (flatten_unflatten _).symm
      rw [← InnerProductSpace.toDual_symm_apply,hu,frobenius_flat,frobenius_comm W,
        ← frob_symmPart_right S W hs]
    have hP' (S : Matrix (Fin n) (Fin n) ℝ) (hs : S.PosSemidef) : 0 ≤ frobenius S G := by
      have ht : Sᵀ=S := by simpa [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using hs.isHermitian
      rw [← hEq _ ht]
      exact hf (flatten S) hs
    have hG : G.PosSemidef := psd_dual_from_outer G (symmPart_isSymm _) hP'
    have hq (e) : 0 ≤ frobenius (q A ρ e) G := by
      rw [← hEq _ (q_symm A ρ e)]
      exact hg e
    rw [hEq _ (uniformM_symm A)]
    exact h G hG hq
  obtain ⟨S,hS,γ,hγ,he⟩ := hm
  refine ⟨γ,hγ,?_⟩
  have hmat : certificate A ρ γ = unflatten S := by
    ext i j
    have hEq := congrArg (EuclideanSpace.proj (i,j)) he
    rw [map_add,map_sum] at hEq
    simp_rw [map_smul,smul_eq_mul] at hEq
    change uniformM A i j = S (i,j)+∑ e,γ e*q A ρ e i j at hEq
    change uniformM A i j-∑ e,γ e*q A ρ e i j=S (i,j)
    linarith
  rw [hmat]
  exact hS
#print axioms certificate_from_nonnegative_gram
end
end RKUniform