import MZRawRangeSufficiency
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace MZFeedbackUnrestricted

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (K : Submodule ℂ H) [CompleteSpace K] [K.HasOrthogonalProjection]

def Q : H →L[ℂ] K := K.orthogonalProjection

theorem Q_coe (x : K) : Q K (x:H) = x := by
  apply Subtype.ext
  exact K.starProjection_mem_subspace_eq_self x

theorem remainder_in_perp (v : H) : v - (Q K v : H) ∈ Kᗮ :=
  K.sub_starProjection_mem_orthogonal v

theorem ambient_inner_split (v : H) (y : K) (ρ : ℝ) :
    (inner ℂ v ((y:H)+(ρ:ℂ) • (v-(Q K v:H)))).re =
      (inner ℂ (Q K v) y).re + ρ * ‖v-(Q K v:H)‖^2 := by
  let w := v-(Q K v:H)
  have hw : w ∈ Kᗮ := remainder_in_perp K v
  have hwy : inner ℂ (y:H) w = 0 := ((K.mem_orthogonal w).mp hw) _ y.property
  have hwq : inner ℂ (Q K v:H) w = 0 := ((K.mem_orthogonal w).mp hw) _ (Q K v).property
  have hwyp : inner ℂ w (y:H) = 0 := by rw [← inner_conj_symm,hwy,map_zero]
  have hv : v = (Q K v:H)+w := by dsimp [w]; abel
  change (inner ℂ v ((y:H)+(ρ:ℂ) • w)).re = _
  calc
    _ = (inner ℂ ((Q K v:H)+w) ((y:H)+(ρ:ℂ) • w)).re := congrArg (fun z => (inner ℂ z ((y:H)+(ρ:ℂ) • w)).re) hv
    _ = _ := by
      rw [inner_add_right,inner_add_left,inner_smul_right,inner_add_left,hwyp,hwq,add_zero,zero_add,inner_self_eq_norm_sq_to_K]
      simp [Complex.add_re,Complex.mul_re,← Complex.ofReal_pow,w]

def transition (R : H →L[ℂ] H) : K →L[ℂ] K := (Q K).comp (R.comp K.subtypeL)

def graph (R : H →L[ℂ] H) (ρ : ℝ) : Submodule ℂ (K × K) :=
  LinearMap.range ((transition K R).toLinearMap.prod
    ((ρ:ℂ) • (transition K R).toLinearMap - LinearMap.id))

theorem graph_mem (R : H →L[ℂ] H) (ρ : ℝ) (x y : K) :
    (x,y) ∈ graph K R ρ ↔ ∃ k : K, transition K R k=x ∧ (ρ:ℂ) • x-k=y := by
  constructor
  · rintro ⟨k,hk⟩
    have hx : transition K R k=x := congrArg Prod.fst hk
    have hy : (ρ:ℂ) • transition K R k-k=y := congrArg Prod.snd hk
    exact ⟨k,hx,by rwa [←hx]⟩
  · rintro ⟨k,hx,hy⟩
    refine ⟨k,Prod.ext hx ?_⟩
    change (ρ:ℂ) • transition K R k-k=y
    rwa [hx]

theorem graph_energy (L : H →ₗ.[ℂ] H) (hL : MZYosida.Dissipative L)
    (R : H →L[ℂ] H) (ρ : ℝ)
    (hR : ∀ k : H, (R k,(ρ:ℂ) • R k-k) ∈ L.graph)
    {x y : K} (hxy : (x,y) ∈ graph K R ρ) :
    ∃ v : H, Q K v=x ∧ (v,(y:H)+(ρ:ℂ) • (v-(x:H))) ∈ L.graph ∧
      (inner ℂ x y).re + ρ * ‖v-(x:H)‖^2 ≤ 0 := by
  obtain ⟨k,hk,hy⟩ := (graph_mem K R ρ x y).mp hxy
  let v := R (k:H)
  have hv : Q K v=x := hk
  have hval : (ρ:ℂ) • (x:H)-(k:H)=(y:H) :=
    congrArg (fun z : K => (z:H)) hy
  have heq : (ρ:ℂ) • v-(k:H)=(y:H)+(ρ:ℂ) • (v-(x:H)) := by
    rw [←hval,smul_sub]
    abel
  have hgv := hR (k:H)
  change (v,(ρ:ℂ) • v-(k:H)) ∈ L.graph at hgv
  rw [heq] at hgv
  refine ⟨v,hv,hgv,?_⟩
  obtain ⟨u,hu,hLu⟩ := L.mem_graph_iff.mp hgv
  have hd := hL u
  rw [hu,hLu] at hd
  change (inner ℂ v ((y:H)+(ρ:ℂ) • (v-(x:H)))).re ≤ 0 at hd
  simpa only [hv] using (show (inner ℂ (Q K v) y).re + ρ * ‖v-(Q K v:H)‖^2 ≤ 0 by
    rw [← ambient_inner_split K v y ρ,hv]; exact hd)

theorem graph_single (L : H →ₗ.[ℂ] H) (hL : MZYosida.Dissipative L)
    (R : H →L[ℂ] H) (ρ : ℝ) (hρ : 0<ρ)
    (hR : ∀ k : H, (R k,(ρ:ℂ) • R k-k) ∈ L.graph)
    {y : K} (hy : ((0:K),y) ∈ graph K R ρ) : y=0 := by
  obtain ⟨v,_,hv,hd⟩ := graph_energy K L hL R ρ hR hy
  simp only [inner_zero_left,Complex.zero_re,zero_add,Submodule.coe_zero,sub_zero] at hd hv
  have hz : v=0 := by
    by_contra hn
    exact (not_lt_of_ge hd) (mul_pos hρ (pow_pos (norm_pos_iff.mpr hn) _))
  rw [hz,smul_zero,add_zero] at hv
  obtain ⟨u,hu,hLu⟩ := L.mem_graph_iff.mp hv
  have hu0 : u=0 := Subtype.ext hu
  rw [hu0] at hLu
  exact Subtype.ext (by simpa using hLu.symm)


def compressed (R : H →L[ℂ] H) (ρ : ℝ) : K →ₗ.[ℂ] K :=
  (graph K R ρ).toLinearPMap

theorem compressed_graph (L : H →ₗ.[ℂ] H) (hL : MZYosida.Dissipative L)
    (R : H →L[ℂ] H) (ρ : ℝ) (hρ : 0<ρ)
    (hR : ∀ k : H, (R k,(ρ:ℂ) • R k-k) ∈ L.graph) :
    (compressed K R ρ).graph = graph K R ρ := by
  apply Submodule.toLinearPMap_graph_eq
  rintro ⟨x,y⟩ hxy hx
  change x=0 at hx
  subst x
  exact graph_single K L hL R ρ hρ hR hxy

theorem actual_hidden_feedback_semigroup (L : H →ₗ.[ℂ] H) (hL : MZYosida.Dissipative L)
    (R : H →L[ℂ] H) (ρ : ℝ) (hρ : 0<ρ)
    (hR : ∀ k : H, (R k,(ρ:ℂ) • R k-k) ∈ L.graph) :
    ∃ S : ℝ → K →L[ℂ] K, MZRawDyson.SemigroupOnPositive S ∧
      MZRawDyson.GeneratedBy (compressed K R ρ) S ∧
      (∀ t≥0,∀ x, ‖S t x‖ ≤ ‖x‖) ∧
      ∀ t≥0,∀ x, ((∫ s in (0:ℝ)..t, S s x),S t x - x) ∈ graph K R ρ := by
  let A := compressed K R ρ
  have hA : A.graph = graph K R ρ := compressed_graph K L hL R ρ hρ hR
  have hd : MZYosida.Dissipative A := by
    intro x
    have h := A.mem_graph x
    rw [hA] at h
    obtain ⟨v,_,_,he⟩ := graph_energy K L hL R ρ hR h
    exact le_trans (le_add_of_nonneg_right (mul_nonneg hρ.le (sq_nonneg _))) he
  have hs : Function.Surjective (MZYosida.shift A ρ) := by
    intro k
    let x := transition K R k
    have hg : (x,(ρ:ℂ) • x-k) ∈ A.graph := by
      rw [hA,graph_mem]
      exact ⟨k,rfl,rfl⟩
    obtain ⟨u,hu,hAu⟩ := A.mem_graph_iff.mp hg
    refine ⟨u,?_⟩
    rw [MZYosida.shift_apply,hAu,hu]
    change (ρ:ℂ) • x - ((ρ:ℂ) • x - k)=k
    exact sub_sub_cancel _ _
  obtain ⟨S, hS, hgen, hc, hg⟩ := MZYosida.yosida_actual_contractive_generation A hd hρ hs
  exact ⟨S,hS,hgen,hc,by simpa only [hA] using hg⟩

end MZFeedbackUnrestricted
