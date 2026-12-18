import CDBipCaratheodory
import CDBipMomentVector
import CDBipTangent
import CDBipMomentCompact

open Set Filter
open scoped Topology
noncomputable section
namespace CDBipartite

def omega : Set (ℝ × ℝ × ℝ) := {p | SphereQuartic p.1 p.2.1 p.2.2}

theorem compact_omega : IsCompact omega := by
  apply (isCompact_Icc (α := ℝ × ℝ × ℝ) (a := (-2,-2,-2)) (b := (2,2,2))).of_isClosed_subset
  · apply isClosed_eq
    · change Continuous (fun p : ℝ×ℝ×ℝ => p.1^2+p.2.1^2+p.2.2^2)
      fun_prop
    · exact continuous_const
  · intro p hp
    change p.1^2+p.2.1^2+p.2.2^2=(3:ℝ) at hp
    change ((-2:ℝ)≤p.1 ∧ (-2:ℝ)≤p.2.1 ∧ (-2:ℝ)≤p.2.2) ∧
      (p.1≤2 ∧ p.2.1≤2 ∧ p.2.2≤2)
    have bound {x : ℝ} (h : x^2≤3) : -2≤x ∧ x≤2 := by
      constructor <;> by_contra! hh <;> nlinarith
    have a := bound (x := p.1) (by nlinarith [sq_nonneg p.2.1,sq_nonneg p.2.2])
    have b := bound (x := p.2.1) (by nlinarith [sq_nonneg p.1,sq_nonneg p.2.2])
    have c := bound (x := p.2.2) (by nlinarith [sq_nonneg p.1,sq_nonneg p.2.1])
    exact ⟨⟨a.1,b.1,c.1⟩,⟨a.2,b.2,c.2⟩⟩

def featXYZ (p : ℝ × ℝ × ℝ) : V25 := feat p.1 p.2.1 p.2.2
def moments : Set V25 := convexHull ℝ (featXYZ '' omega)
def massCLM : V25 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 25 => ℝ) 0

theorem compact_moments : IsCompact moments :=
  exact_compact_convexHull (compact_omega.image continuous_feat)

theorem pair_left_continuous (m : V25) : Continuous (fun a=>pair25 a m) := by
  have h : (fun a=>pair25 a m)=(fun a=>pair25 m a) := by
    funext a
    unfold pair25
    congr 1
    ext i
    ring
  rw [h]
  exact (pairLinear m).continuous

theorem mass_moment {m : V25} (hm : m∈moments) : m 0=1 := by
  have hSet : Convex ℝ {m : V25 | massCLM m = 1} := (convex_singleton (1:ℝ)).linear_preimage massCLM.toLinearMap
  have hh : m∈{m : V25 | massCLM m = 1} := (convexHull_min (by
    rintro _ ⟨p,_,rfl⟩
    change featXYZ p 0=1
    simp [featXYZ,feat]) hSet) hm
  exact hh

theorem dual_is_pairing (f : V25 →L[ℝ] ℝ) (m : V25) :
    f m = pair25 (fun i=>f (Pi.single i 1)) m := by
  have h : m = ∑ i, m i • (Pi.single i (1:ℝ) : V25) := by
    ext j; simp [Pi.single_apply]
  calc
    f m = f (∑ i, m i • (Pi.single i (1:ℝ) : V25)) := congrArg f h
    _ = _ := by simp [pair25,mul_comm]

def nonnegCert (a : V25) := ∀ p∈omega, 0≤pair25 a (featXYZ p)

theorem moment_iff_positive {m : V25} (hMass : m 0=1) :
    m∈moments ↔ ∀ a, nonnegCert a → 0≤pair25 a m := by
  constructor
  · intro hm a ha
    let P := {m : V25 | (pairLinear a) m ∈ Ici 0}
    have hP : Convex ℝ P := (convex_Ici (0:ℝ)).linear_preimage (pairLinear a).toLinearMap
    have hIn : featXYZ '' omega ⊆ P := by rintro _ ⟨p,hp,rfl⟩; exact ha p hp
    exact (convexHull_min hIn hP) hm
  · intro h
    by_contra hm
    obtain ⟨f,u,hf,hu⟩ :=
      geometric_hahn_banach_closed_point (convex_convexHull ℝ _) compact_moments.isClosed hm
    let g := u • massCLM-f
    let a := fun i=>g (Pi.single i 1)
    have hEq (v : V25) : pair25 a v=u*v 0-f v := by rw [←dual_is_pairing g v]; rfl
    have hcert : nonnegCert a := by
      intro v hv
      rw [hEq]
      have hF := hf (featXYZ v) (subset_convexHull ℝ _ ⟨v,hv,rfl⟩)
      have hm0 := mass_moment (subset_convexHull ℝ _ ⟨v,hv,rfl⟩)
      rw [hm0,mul_one]
      linarith
    have hh := h a hcert
    rw [hEq,hMass,mul_one] at hh
    linarith

def unitCert : Set V25 := Metric.sphere 0 1 ∩ {a | nonnegCert a}

theorem compact_unitCert : IsCompact unitCert := by
  apply (isCompact_sphere (x := (0:V25)) (r := 1)).inter_right
  have he : {a : V25 | nonnegCert a} = ⋂ p : omega, {a | 0≤pair25 a (featXYZ p)} := by
    ext a
    simp [nonnegCert,Subtype.forall]
  rw [he]
  exact isClosed_iInter fun p=>isClosed_le continuous_const (pair_left_continuous (featXYZ p))

end CDBipartite
