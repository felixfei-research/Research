import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic
open Finset
noncomputable section
namespace IDLAPositiveAxis

/-- The actual no-pole-hit expression for the killed probe: all boundary
stops carry the same centered boundary value c. -/
def killedProbe {X : Type*} (n : ℕ) (c : ℝ) (B : Finset X) (g : X→ℝ) :=
  (n:ℝ)*c+∑ x∈B,g x

/-- Eq.(11), exact filling inequality for the killed interior subset.
h_zeta=g_zeta+c in the chosen normalization. -/
theorem vacancy_probe_upper {X : Type*} [DecidableEq X] (n : ℕ) (c : ℝ)
    (B Ω : Finset X) (g : X→ℝ) (hB : B⊆Ω)
    (hg : ∀ x∈Ω, 0≤g x) :
    killedProbe n c B g ≤ ((n:ℝ)-Ω.card)*c+∑ x∈Ω,(g x+c) := by
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hB (fun x hx _ => hg x hx)
  unfold killedProbe
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  linarith

/-- The exact algebra of the disk mean, allowing an independently chosen
or cluster-dependent radius b on either side of r. Here N and D are the
literal explorer and disk counts, c=b_zeta−H_zeta(0), and H=sum h_zeta. -/
theorem centered_disk_mean_exact (r b ρ N D c H e eC : ℝ)
    (hρ : ρ≠0)
    (hN : N-D=Real.pi*(r^2-b^2)+e)
    (hc : c= -(1/(2*ρ))+eC) :
    (N-D)*c+H-Real.pi*(b-r) =
      Real.pi*(b-r)*(r+b-2*ρ)/(2*ρ)-e/(2*ρ)+
        (Real.pi*(r^2-b^2)+e)*eC+H := by
  rw [hN,hc]
  field_simp
  ring

/-- Uniform explicit error budget for the same disk mean. In the
application d=O(log r), rho≈r, error e=O(r) and eC=O(r^{-2}).
No ordering b≤r is imposed, which is decisive for the random filled core. -/
theorem centered_disk_mean_bound (r b ρ N D c H e eC d E S P : ℝ)
    (hρ : 0<ρ) (hd : 0≤d) (hbr : |b-r|≤d) (hρr : |ρ-r|≤d)
    (he : |e|≤E) (hH : |H|≤S) (hprod : |(Real.pi*(r^2-b^2)+e)*eC|≤P)
    (hN : N-D=Real.pi*(r^2-b^2)+e) (hc : c= -(1/(2*ρ))+eC) :
    |(N-D)*c+H-Real.pi*(b-r)| ≤ 3*Real.pi*d^2/(2*ρ)+E/(2*ρ)+P+S := by
  rw [centered_disk_mean_exact r b ρ N D c H e eC hρ.ne' hN hc]
  have hdiff : |r+b-2*ρ|≤3*d := by
    have h1 : |r-ρ|≤d := by rwa [abs_sub_comm]
    calc
      _ = |(b-r)+2*(r-ρ)| := by congr 1; ring
      _ ≤ |b-r|+|2*(r-ρ)| := abs_add_le _ _
      _ ≤ _ := by rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]; linarith
  have hfirst : |Real.pi*(b-r)*(r+b-2*ρ)/(2*ρ)|≤3*Real.pi*d^2/(2*ρ) := by
    rw [abs_div,abs_mul,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos (by positivity : 0<2*ρ)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hh := mul_le_mul hbr hdiff (abs_nonneg _) hd
    nlinarith [mul_le_mul_of_nonneg_left hh Real.pi_pos.le]
  have hsecond : |e/(2*ρ)|≤E/(2*ρ) := by
    rw [abs_div,abs_of_pos (by positivity : 0<2*ρ)]
    exact div_le_div_of_nonneg_right he (by positivity)
  have ht := abs_add_le (Real.pi*(b-r)*(r+b-2*ρ)/(2*ρ)-e/(2*ρ)+
        (Real.pi*(r^2-b^2)+e)*eC) H
  have ht2 := abs_add_le (Real.pi*(b-r)*(r+b-2*ρ)/(2*ρ)-e/(2*ρ)) ((Real.pi*(r^2-b^2)+e)*eC)
  have ht3 := abs_sub_le (Real.pi*(b-r)*(r+b-2*ρ)/(2*ρ)) 0 (e/(2*ρ))
  simp only [sub_zero,zero_sub,abs_neg] at ht3
  linarith

/-- Exact decomposition of the finite cluster into the killed interior
and the resumed occupied sites; no independence assumptions. -/
theorem resumed_subset_decomposition {X : Type*} [DecidableEq X]
    (A B Ω : Finset X) (g : X→ℝ) (hB : B⊆A∩Ω) :
    (∑ x∈B,g x)+(∑ x∈((A\B)∩Ω),g x)=∑ x∈A∩Ω,g x := by
  have heq : (A∩Ω)\B=(A\B)∩Ω := by ext x; simp only [mem_sdiff,mem_inter]; tauto
  rw [← heq,add_comm]
  exact Finset.sum_sdiff hB

/-- Eq.(20), actual finite sum lower bound from the possibly random
filled radius D and disjoint occupied bump T. The missing disk sum
and restart payoff are bounded separately, exactly as in the paper. -/
theorem outer_probe_lower {X : Type*} [DecidableEq X]
    (n : ℕ) (c : ℝ) (A B Ω D T : Finset X) (g : X→ℝ)
    (hB : B⊆A∩Ω) (hD : D⊆Ω) (hT : T⊆A∩Ω)
    (hdis : Disjoint D T) (hg : ∀ x∈Ω, 0≤g x)
    (hole restart bump : ℝ)
    (hHole : (∑ x∈D\A,g x)≤hole)
    (hRestart : (∑ x∈(A\B)∩Ω,g x)≤restart)
    (hBump : bump≤∑ x∈T,g x) :
    ((n:ℝ)-D.card)*c+(∑ x∈D,(g x+c))+bump-hole-restart ≤
      killedProbe n c B g := by
  have hDA : D∩A⊆A∩Ω := by
    intro x hx
    exact mem_inter.mpr ⟨(mem_inter.mp hx).2,hD (mem_inter.mp hx).1⟩
  have hu : (D∩A)∪T⊆A∩Ω := union_subset hDA hT
  have hd : Disjoint (D∩A) T := hdis.mono_left inter_subset_left
  have hsU := Finset.sum_le_sum_of_subset_of_nonneg hu (fun x hx _ => hg x (mem_inter.mp hx).2)
  rw [Finset.sum_union hd] at hsU
  have hDsum : (∑ x∈D\A,g x)+(∑ x∈D∩A,g x)=∑ x∈D,g x := by
    have heq : D\(D∩A)=D\A := by ext x; simp only [mem_sdiff,mem_inter]; tauto
    rw [← heq]
    exact Finset.sum_sdiff inter_subset_left
  have hRsum := resumed_subset_decomposition A B Ω g hB
  unfold killedProbe
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  linarith

#print axioms vacancy_probe_upper
#print axioms centered_disk_mean_exact
#print axioms centered_disk_mean_bound
#print axioms resumed_subset_decomposition
#print axioms outer_probe_lower
end IDLAPositiveAxis

