import MakLiftBilinear
open Finset
open scoped InnerProductSpace
namespace MakWindow
open WiredTransfer
variable {U V E I : Type*} [DecidableEq U] [DecidableEq V] [DecidableEq E]
    [Fintype I]

theorem retained_keep_iff_lifted_nbr (N : Network U E) (P : E→Prop)
    (T : BoundedIncidence (subNetwork N P)) (e : U↪V) (f : E) (u v : U)
    (h : joins N u v f) (hu : ∀ g,joins N u v g → g=f) :
    e v∈(T.lift e).nbr (e u) ↔ P f := by
  rw [lift_nbr_at]
  have hh : e v∈(T.nbr u).map e ↔ v∈T.nbr u := by simp
  rw [hh,T.mem_nbr_iff]
  constructor
  · rintro ⟨g,hg⟩
    have he := hu g.val hg
    exact he ▸ g.property
  · exact fun hp => ⟨⟨f,hp⟩,h⟩

theorem sign_cut_entry_is_lifted (N : Network U E) (P : E→Prop)
    (T : BoundedIncidence (subNetwork N P)) (e : U↪V)
    (slot : I→E) (s : I→ℝ) (u v : I→U)
    (hj : ∀ i,joins N (u i) (v i) (slot i))
    (hu : ∀ i f,joins N (u i) (v i) f → f=slot i)
    (hx : ∀ i,(s i)^2=1)
    (hi : ∀ i,incidence (liftNetwork e N) (slot i) =
       s i • orientedBond (e (u i)) (e (v i)) (N.conductance (slot i)))
    {ε : ℝ} (hε : 0<ε) (i j : I) :
    s i*retainedCutMatrix N P ε slot i j*s j =
      if e (v i)∈(T.lift e).nbr (e (u i)) ∧ e (v j)∈(T.lift e).nbr (e (u j)) then
        ⟪orientedBond (e (u i)) (e (v i)) (N.conductance (slot i)),
          vertexResolvent (liftNetwork e (subNetwork N P)) ε
            (orientedBond (e (u j)) (e (v j)) (N.conductance (slot j)))⟫_ℝ else 0 := by
  classical
  simp only [retained_keep_iff_lifted_nbr N P T e (slot i) (u i) (v i) (hj i) (hu i),
    retained_keep_iff_lifted_nbr N P T e (slot j) (u j) (v j) (hj j) (hu j)]
  by_cases hp : P (slot i) ∧ P (slot j)
  · simp only [retainedCutMatrix,dif_pos hp,if_pos hp,regularized_kernel_is_transfer_current _ hε]
    have hl := lift_incidence_pair e (subNetwork N P) (subNetwork N P) hε
      ⟨slot i,hp.1⟩ ⟨slot j,hp.2⟩
    change ⟪incidence (liftNetwork e N) (slot i),
      vertexResolvent (liftNetwork e (subNetwork N P)) ε
        (incidence (liftNetwork e N) (slot j))⟫_ℝ =
      ⟪incidence (subNetwork N P) ⟨slot i,hp.1⟩,
        vertexResolvent (subNetwork N P) ε (incidence (subNetwork N P) ⟨slot j,hp.2⟩)⟫_ℝ at hl
    rw [←hl,hi i,hi j,resolvent_smul,real_inner_smul_left,real_inner_smul_right]
    let z := ⟪orientedBond (e (u i)) (e (v i)) (N.conductance (slot i)),
          vertexResolvent (liftNetwork e (subNetwork N P)) ε
            (orientedBond (e (u j)) (e (v j)) (N.conductance (slot j)))⟫_ℝ
    change s i * (s i * (s j * z)) * s j = z
    calc
      _ = (s i)^2*(s j)^2*z := by ring
      _ = _ := by rw [hx,hx,one_mul,one_mul]

  · simp [retainedCutMatrix,hp]

end MakWindow
