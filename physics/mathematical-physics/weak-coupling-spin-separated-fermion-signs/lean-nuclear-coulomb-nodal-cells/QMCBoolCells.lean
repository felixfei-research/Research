import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

open Set
namespace QMCFinite
noncomputable section

def minus {X : Type*} (u : X→ℝ) : Set X := {x | u x<0}
def plus {X : Type*} (u : X→ℝ) : Set X := {x | 0<u x}
def nonnode {X : Type*} (u : X→ℝ) : Set X := {x | u x≠0}

variable {X : Type*} [TopologicalSpace X]

structure FormGround {V : Type*} [AddCommGroup V] [Module ℝ V] (ev : V→ₗ[ℝ] (X→ℝ)) where
  form : V→ₗ[ℝ] V→ₗ[ℝ] ℝ
  mass : V→ₗ[ℝ] V→ₗ[ℝ] ℝ
  energy : ℝ
  ground : V
  weak : ∀ test, form ground test = energy * mass ground test
  simple : ∀ v, form v v = energy * mass v v → ∃ c : ℝ, v=c • ground

/-- Nodal restriction is the usual zero-extension plus locality of the forms.
The equality of the nodal orbit with the whole nonzero locus is a conclusion. -/
structure CutForm {V : Type*} [AddCommGroup V] [Module ℝ V] {ev : V→ₗ[ℝ] (X→ℝ)}
    (H : FormGround ev) (W : Set X) where
  cut : V
  in_cut : ∀ x∈W, ev cut x = ev H.ground x
  out_cut : ∀ x∉W, ev cut x = 0
  e_local : H.form cut cut = H.form H.ground cut
  m_local : H.mass cut cut = H.mass H.ground cut

lemma cut_covers {V : Type*} [AddCommGroup V] [Module ℝ V] {ev : V→ₗ[ℝ] (X→ℝ)}
    (H : FormGround ev) {W : Set X} (cut : CutForm H W)
    {x : X} (hx : x∈W) (hval : ev H.ground x≠0) :
    nonnode (ev H.ground) ⊆ W := by
  obtain ⟨c,hc⟩ := H.simple cut.cut (by rw [cut.e_local,cut.m_local,H.weak])
  have hc0 : c≠0 := by
    intro h
    have hh := cut.in_cut x hx
    rw [hc,h,zero_smul,map_zero,Pi.zero_apply] at hh
    exact hval hh.symm
  intro y hy
  by_contra hn
  have hh := cut.out_cut y hn
  rw [hc,map_smul,Pi.smul_apply,smul_eq_mul] at hh
  exact mul_ne_zero hc0 hy hh

lemma opposite_component {u : X→ℝ} (hc : Continuous u) {z w : X}
    (hw : w ∈ connectedComponentIn (nonnode u) z)
    (h : u z<0) : u w<0 := by
  have hW : w∈nonnode u := connectedComponentIn_subset _ _ hw
  by_contra hbad
  have hwPos : 0<u w := lt_of_le_of_ne (le_of_not_gt hbad) (Ne.symm hW)
  obtain ⟨a, ha, hv⟩ := isPreconnected_connectedComponentIn.intermediate_value
    (mem_connectedComponentIn (show z∈nonnode u from ne_of_lt h)) hw hc.continuousOn ⟨h.le,hwPos.le⟩
  exact (connectedComponentIn_subset _ _ ha) hv

lemma two_components_of_sign_paths {u : X→ℝ} (hc : Continuous u)
    (hn : IsPathConnected (minus u)) (hp : IsPathConnected (plus u)) :
    ∀ z∈nonnode u, connectedComponentIn (nonnode u) z =
      if u z<0 then minus u else plus u := by
  intro z hz
  split_ifs with h
  · exact Set.Subset.antisymm (fun _ hw => opposite_component hc hw h)
      (hn.isConnected.isPreconnected.subset_connectedComponentIn h (fun _ hv => ne_of_lt hv))
  · have hz' : 0<u z := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hz)
    have he : nonnode (fun x => -u x) = nonnode u := by ext x; simp [nonnode]
    refine Set.Subset.antisymm (fun w hw => ?_)
      (hp.isConnected.isPreconnected.subset_connectedComponentIn hz' (fun _ hv => ne_of_gt hv))
    have hww : w∈connectedComponentIn (nonnode (fun x => -u x)) z := by rwa [he]
    exact neg_neg_iff_pos.mp (opposite_component hc.neg hww (neg_lt_zero.mpr hz'))

/-- A finite sign orbit with its even branch joined to the reference point.
Only this theorem, rather than a supplied cell count, is used after
the local exchange path is constructed. -/
lemma finite_sign_orbit_completion {G : Type*} {u : X→ℝ} (hc : Continuous u)
    (act : G→X→X) (A : ∀ g, Continuous (act g)) (sgn : G→Bool)
    (hs : ∀ g x, u (act g x) = if sgn g then -u x else u x)
    (p : X) (hp : u p<0) (gneg : G) (hgneg : sgn gneg=true)
    (hflip : Function.Involutive (act gneg))
    (horbit : ∀ g, sgn g=false → JoinedIn (minus u) p (act g p))
    (hcover : ∀ z, u z≠0 → ∃ g y, JoinedIn (minus u) p y ∧ act g y=z) :
    IsPathConnected (minus u) ∧ IsPathConnected (plus u) := by
  have hMinus (x : X) (hx : x∈minus u) : JoinedIn (minus u) p x := by
    obtain ⟨g,y,hy,rfl⟩ := hcover x (ne_of_lt hx)
    cases hg : sgn g
    · exact (horbit g hg).trans ((hy.map (A g)).mono (by
        rintro z ⟨v,hv,rfl⟩
        change u (act g v)<0
        simpa [hs,hg] using (show u v<0 from hv)))
    · have hY : u y<0 := hy.mem.2
      have he := hs g y
      simp only [hg, if_true, Bool.true_eq] at he
      exact (not_lt_of_ge (he.symm ▸ (neg_pos.mpr hY).le) hx).elim
  refine ⟨⟨p,hp,hMinus⟩,⟨act gneg p, ?_,?_⟩⟩
  · change 0<u (act gneg p)
    simp only [hs,hgneg,if_true,Bool.true_eq]
    exact neg_pos.mpr hp
  · intro z hz
    have hz' : act gneg z ∈ minus u := by
      change u (act gneg z)<0
      simp [hs,hgneg,show 0<u z from hz]
    have hZ : JoinedIn (plus u) (act gneg p) (act gneg (act gneg z)) :=
      ((hMinus _ hz').map (A gneg)).mono (by
        rintro t ⟨w,hw,rfl⟩
        change 0<u (act gneg w)
        simp [hs,hgneg,show u w<0 from hw])
    exact hflip z ▸ hZ

end
end QMCFinite
