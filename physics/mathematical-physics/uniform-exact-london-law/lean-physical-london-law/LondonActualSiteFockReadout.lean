import LondonActualSiteFockEmbedding
namespace LondonLower
noncomputable section
open scoped BigOperators
set_option maxHeartbeats 21000000
set_option linter.unusedSectionVars false
variable {S ι:Type*} [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι]

lemma london_fock_annihilate_mass (i:ι)(F:(ι→Fin 3)→ℝ)(hF:∀n,n i=2→F n=0):
    euclidSq (londonFockAnnihilate i F)=∑n:(ι→Fin 3),(if n i=1 then (F n)^2 else 0):=by
  unfold euclidSq
  apply Fintype.sum_equiv (londonFockShift i)
  intro n
  unfold londonFockAnnihilate
  let m:=londonFockShift i n
  change (londonFockWeight (n i)*F m)^2=(if m i=1 then (F m)^2 else 0)
  have E:(londonFockShift i).symm m=n:=(londonFockShift i).symm_apply_apply n
  rw [←E]
  rw [london_fock_shift_symm_apply,if_pos rfl]
  have H:m i=0∨m i=1∨m i=2:=by omega
  rcases H with H|H|H
  · rw [H]
    have hMinus:(0:Fin 3)-1=2:=by decide
    have h20:(2:Fin 3)≠0:=by decide
    have h21:(2:Fin 3)≠1:=by decide
    have h01:(0:Fin 3)≠1:=by decide
    simp [hMinus,londonFockWeight,h20,h21,h01]
  · rw [H]
    have hMinus:(1:Fin 3)-1=0:=by decide
    simp [hMinus,londonFockWeight]
  · rw [hF m H,H]
    simp

/-- Actual free excitation energy in the physical finite tensor product:
annihilation counts precisely the occupied cell eigenmode. -/
theorem actual_london_site_fock_free_energy (home:ι→S)(F:LondonSiteOccupation home→ℝ)(a:ι→ℝ):
    modeEnergy a (fun i=>londonFockAnnihilate i (londonFockLift home F))=
      ∑c:LondonSiteOccupation home,(∑i:ι,if c.val (home i)=some i then a i else 0)*(F c)^2:=by
  unfold modeEnergy
  simp_rw [london_fock_annihilate_mass _ _ (fun n h=>london_fock_lift_binary home F n _ h)]
  have E(i:ι):(∑n:(ι→Fin 3),if n i=1 then (londonFockLift home F n)^2 else 0)=
      ∑c:LondonSiteOccupation home,if c.val (home i)=some i then (F c)^2 else 0:=by
    have H:=london_fock_lift_weighted home F (fun n=>if n i=1 then 1 else 0)
    simp only [ite_mul,one_mul,zero_mul,london_site_occ_one] at H
    exact H
  simp_rw [E,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h:c.val (home i)=some i <;> simp [h]

lemma london_fock_lift_bilinear (home:ι→S)(F:LondonSiteOccupation home→ℝ)(G:(ι→Fin 3)→ℝ):
    rowDot G (londonFockLift home F)=∑c:LondonSiteOccupation home,G (londonSiteOccMap home c)*F c:=by
  unfold rowDot londonFockLift
  simp_rw [Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_eq_single (londonSiteOccMap home c)]
  · simp
  · intro n _ hn
    simp [Ne.symm hn]
  · simp

/-- Excite two distinct vacuum sites into their prescribed real modes. -/
def londonSiteExcitePair (home:ι→S)(c:LondonSiteOccupation home)(i j:ι)(h:home i≠home j):
    LondonSiteOccupation home:=
  ⟨Function.update (Function.update c.val (home i) (some i)) (home j) (some j),by
    intro s k hk
    by_cases hj:s=home j
    · subst s
      simp only [Function.update_self,Option.some.injEq] at hk
      subst k;rfl
    · rw [Function.update_of_ne hj] at hk
      by_cases hi:s=home i
      · subst s
        simp only [Function.update_self,Option.some.injEq] at hk
        subst k;rfl
      · rw [Function.update_of_ne hi] at hk
        exact c.property s k hk⟩

lemma london_site_pair_embed (home:ι→S)(c:LondonSiteOccupation home)(i j:ι)(h:home i≠home j)
    (hi:c.val (home i)=none)(hj:c.val (home j)=none):
    londonSiteOccMap home (londonSiteExcitePair home c i j h)=
      londonFockShift i (londonFockShift j (londonSiteOccMap home c)):=by
  funext k
  unfold londonSiteOccMap londonSiteExcitePair
  simp only [london_fock_shift_apply]
  by_cases hki:k=i
  · subst k
    have hij:i≠j:=fun H=>h (congrArg home H)
    simp [h,hij,hi]
  · by_cases hkj:k=j
    · subst k
      simp [hki,hj]
    · by_cases hS:home k=home i
      · have hS':home k≠home j:=fun H=>h (hS.symm.trans H)
        have HH:Function.update (Function.update c.val (home i) (some i)) (home j) (some j) (home k)=some i:=by
          rw [Function.update_of_ne hS',hS,Function.update_self]
        simp [HH,hki,hkj,hS,hi,Ne.symm hki]
      · by_cases hS':home k=home j
        · have HH:Function.update (Function.update c.val (home i) (some i)) (home j) (some j) (home k)=some j:=by
            rw [hS',Function.update_self]
          simp [HH,hki,hkj,hS',hj,Ne.symm hkj]
        · simp [hki,hkj,hS,hS']

lemma london_site_pair_vacuum_necessary (home:ι→S)(F:LondonSiteOccupation home→ℝ)
    (c:LondonSiteOccupation home)(i j:ι)(hs:home i≠home j)
    (hV:c.val (home i)≠none∨c.val (home j)≠none):
    londonFockLift home F (londonFockShift i (londonFockShift j (londonSiteOccMap home c)))=0:=by
  have hij:i≠j:=fun H=>hs (congrArg home H)
  let n:=londonFockShift i (londonFockShift j (londonSiteOccMap home c))
  have hEvidence(k:ι)(hk:k=i∨k=j)(hOcc:c.val (home k)≠none):londonFockLift home F n=0:=by
    obtain ⟨v,hv⟩:=Option.ne_none_iff_exists'.mp hOcc
    have hvHome:=c.property (home k) v hv
    have hvOne: londonSiteOccMap home c v=1:=(london_site_occ_one home c v).2 (by rw [hvHome,hv])
    have hOther:∀l:ι,l=i∨l=j→l≠k→home l≠home k:=by
      intro l hl hlk
      rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;> simp_all [Ne.symm hs]
    have hnk:n k=londonSiteOccMap home c k+1:=by
      unfold n
      rcases hk with rfl|rfl <;> simp [london_fock_shift_apply,hij,Ne.symm hij]
    by_cases hvk:v=k
    · subst v
      rw [hvOne] at hnk
      have H:(1:Fin 3)+1=2:=by decide
      rw [H] at hnk
      exact london_fock_lift_binary home F n k hnk
    · have hvnoti:v≠i:=by
        intro hvi
        subst v
        exact hOther i (Or.inl rfl) hvk hvHome
      have hvnotj:v≠j:=by
        intro hvj
        subst v
        exact hOther j (Or.inr rfl) hvk hvHome
      have hnv:n v=1:=by
        simp [n,london_fock_shift_apply,hvnoti,hvnotj,hvOne]
      have hk0:londonSiteOccMap home c k=0:=by
        rcases london_site_occ_binary home c k with H|H
        · exact H
        · have HH:=(london_site_occ_one home c k).1 H
          rw [hv] at HH
          exact (hvk (Option.some.inj HH)).elim
      rw [hk0,zero_add] at hnk
      exact (actual_london_site_fock_mass home F).2.2 n v k hvk hvHome hnv hnk
  rcases hV with hV|hV
  · exact hEvidence i (Or.inl rfl) hV
  · exact hEvidence j (Or.inr rfl) hV

/-- Exact cross creation block equals the actual two-vacuum to
two-excitation transition, with no occupation-number factor. -/
theorem actual_london_site_fock_pair_readout (home:ι→S)(F:LondonSiteOccupation home→ℝ)
    (i j:ι)(h:home i≠home j):
    rowDot (londonFockAnnihilate i (londonFockLift home F))
      (londonFockCreate j (londonFockLift home F))=
      ∑c:LondonSiteOccupation home,
        if c.val (home i)=none ∧ c.val (home j)=none then
          F (londonSiteExcitePair home c i j h)*F c else 0:=by
  rw [←london_fock_adjoint j,london_fock_lift_bilinear]
  apply Finset.sum_congr rfl
  intro c _
  have hij:i≠j:=fun H=>h (congrArg home H)
  unfold londonFockAnnihilate
  simp only [london_fock_shift_apply,if_neg hij]
  by_cases hV:c.val (home i)=none ∧ c.val (home j)=none
  · have HA:londonSiteOccMap home c i=0:=by simp [londonSiteOccMap,hV.1]
    have HB:londonSiteOccMap home c j=0:=by simp [londonSiteOccMap,hV.2]
    rw [HA,HB,←london_site_pair_embed home c i j h hV.1 hV.2,london_fock_lift_on]
    simp [hV,londonFockWeight]
  · rw [if_neg hV]
    have hV':c.val (home i)≠none∨c.val (home j)≠none:=not_and_or.mp hV
    rw [london_site_pair_vacuum_necessary home F c i j h hV']
    ring

#print axioms actual_london_site_fock_free_energy
#print axioms actual_london_site_fock_pair_readout
end
end LondonLower
