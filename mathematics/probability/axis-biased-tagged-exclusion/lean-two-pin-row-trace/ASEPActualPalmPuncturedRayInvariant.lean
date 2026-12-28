import ASEPActualPalmClosedGraphExchangeBound
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmPuncturedRayInvariantZeros (f:GlobalCloudL2) (B:Finset Site) (a:Site) (ha:a∈B)
    (z:Site) (q:Site→+ℤ) (hq:q z=1)
    (hmax:∀b∈B,q (unSqueezeSite b)≤q (unSqueezeSite a)) (hpos:0≤q (unSqueezeSite a))
    (hf:∀x:Site,x≠0→x+z≠0→∀C:Finset Site,f C=f (swapSet (squeezeSite x) (squeezeSite (x+z)) C)):
    f B=0:=by
  let W:=B.erase a
  let r:=fun n:ℕ=>unSqueezeSite a+n • z
  have hrq:∀n:ℕ,q (r n)=q (unSqueezeSite a)+(n:ℤ):=by
    intro n
    unfold r
    rw [map_add,map_nsmul,hq]
    simp
  have hrn:∀n:ℕ,r n≠0:=by
    intro n hn
    cases n with
    | zero=>exact unSqueezeSite_nonzero a (by simpa [r] using hn)
    | succ n=>
      have h:=hrq (n+1)
      rw [hn,map_zero] at h
      omega
  let y:=fun n:ℕ=>squeezeSite (r n)
  let A:=fun n:ℕ=>insert (y n) W
  have hyq:∀n:ℕ,q (unSqueezeSite (y n))=q (unSqueezeSite a)+(n:ℤ):=by
    intro n
    rw [show unSqueezeSite (y n)=r n from unSqueeze_squeeze _ (hrn n)]
    exact hrq n
  have hfar:∀n:ℕ,y n∉W:=by
    intro n hn
    have hm:=Finset.mem_erase.mp hn
    have h:=hmax _ hm.2
    rw [hyq] at h
    have hn0:n=0:=by omega
    subst n
    exact hm.1 (by simp [y,r,squeeze_unSqueeze])
  have hinjy:Function.Injective y:=by
    intro n m he
    have hh:=congrArg (fun t=>q (unSqueezeSite t)) he
    change q (unSqueezeSite (y n))=q (unSqueezeSite (y m)) at hh
    rw [hyq,hyq] at hh
    omega
  have hinj:Function.Injective A:=by
    intro n m he
    have hz:y n∈A m:=by rw [←he];exact Finset.mem_insert_self _ _
    exact hinjy ((Finset.mem_insert.mp hz).resolve_right (hfar n))
  have hA0:A 0=B:=by unfold A y r W;simp [ha,squeeze_unSqueeze]
  have hrstep:∀n:ℕ,r (n+1)=r n+z:=by
    intro n;unfold r;rw [add_nsmul,one_nsmul];abel
  have hstep:∀n:ℕ,f (A (n+1))=f (A n):=by
    intro n
    have hne:y n≠y (n+1):=fun h=>by have :=hinjy h;omega
    have h:=hf (r n) (hrn n) (by rw [←hrstep];exact hrn _) (A n)
    rw [←hrstep] at h
    change f (A n)=f (swapSet (y n) (y (n+1)) (insert (y n) W)) at h
    rw [actualPalmSwapInsertFresh _ _ W (hfar n) (hfar (n+1)) hne] at h
    exact h.symm
  have he:∀n:ℕ,f (A n)=f B:=by
    intro n
    induction n with
    | zero=>rw [hA0]
    | succ n ih=>exact (hstep n).trans ih
  have hsumF:Summable (fun B:Finset Site=>‖f B‖^2):=by simpa using (lp.memℓp f).summable (by norm_num:0<(2:ℝ≥0∞).toReal)
  have hsum:Summable (fun n:ℕ=>‖f (A n)‖^2):=hsumF.comp_injective hinj
  have hlim:=hsum.tendsto_atTop_zero
  simp_rw [he] at hlim
  have hzero:‖f B‖^2=0:=tendsto_nhds_unique tendsto_const_nhds hlim
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (f B)])

theorem actualPalmPuncturedRayReverseInvariant (f:GlobalCloudL2) (z:Site)
    (hf:∀x:Site,x≠0→x+z≠0→∀C:Finset Site,f C=f (swapSet (squeezeSite x) (squeezeSite (x+z)) C)):
    ∀x:Site,x≠0→x+(-z)≠0→∀C:Finset Site,f C=f (swapSet (squeezeSite x) (squeezeSite (x+(-z))) C):=by
  intro x hx hy C
  have h:=hf (x+(-z)) hy (by simpa) C
  rw [show x+(-z)+z=x by abel,swapSet_symm] at h
  exact h

theorem actualPalmPuncturedAxisInvariantZeros (f:GlobalCloudL2) (z:Site) (q:Site→+ℤ) (hq:q z=1)
    (hf:∀x:Site,x≠0→x+z≠0→∀C:Finset Site,f C=f (swapSet (squeezeSite x) (squeezeSite (x+z)) C))
    (B:Finset Site) (hB:B.Nonempty):f B=0:=by
  obtain ⟨a,ha,hmax⟩:=Finset.exists_max_image B (fun b=>q (unSqueezeSite b)) hB
  by_cases hp:0≤q (unSqueezeSite a)
  · exact actualPalmPuncturedRayInvariantZeros f B a ha z q hq hmax hp hf
  · let q':Site→+ℤ := -q
    obtain ⟨b,hb,hmax'⟩:=Finset.exists_max_image B (fun b=>q' (unSqueezeSite b)) hB
    have hq':q' (-z)=1:=by simp [q',hq]
    have hp':0≤q' (unSqueezeSite b):=by
      have h:=hmax' a ha
      change -q (unSqueezeSite a)≤-q (unSqueezeSite b) at h
      change 0≤-q (unSqueezeSite b)
      omega
    exact actualPalmPuncturedRayInvariantZeros f B b hb (-z) q' hq' hmax' hp' (actualPalmPuncturedRayReverseInvariant f z hf)

#print axioms actualPalmPuncturedAxisInvariantZeros
end
end ASEPTwoPin
