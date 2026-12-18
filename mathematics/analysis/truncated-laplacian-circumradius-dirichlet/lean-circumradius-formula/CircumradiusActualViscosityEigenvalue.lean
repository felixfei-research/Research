import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Semicontinuous
import Mathlib.Topology.Order.LocalExtr
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Convex.Function

namespace Circumradius
open Set Filter Metric
open scoped Topology BigOperators
noncomputable section

theorem exists_compact_lower_min {X : Type*} [TopologicalSpace X]
    (K : Set X) (hK : IsCompact K) (hN : K.Nonempty) (f : X → ℝ)
    (hf : LowerSemicontinuousOn f K) : ∃ x∈K,∀ y∈K, f x≤f y := by
  classical
  by_contra! h
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F : K → ℝ := fun x => f x.1
  have hF : LowerSemicontinuous F := by
    intro x r hr
    have ht := hf x.1 x.2 r hr
    rw [nhdsWithin_eq_map_subtype_coe x.2] at ht
    exact ht
  let U : K → Set K := fun x => F ⁻¹' Ioi (F x)
  have hU : ∀ x, IsOpen (U x) := fun x => hF.isOpen_preimage (F x)
  have hCover : (univ : Set K) ⊆ ⋃ x,U x := by
    intro x _
    obtain ⟨y,hy,hyx⟩ := h x.1 x.2
    exact mem_iUnion.mpr ⟨⟨y,hy⟩,hyx⟩
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover U hU hCover
  obtain ⟨x,hx⟩ := hN
  obtain ⟨y,hy,_⟩ := mem_iUnion₂.mp (hS (mem_univ (⟨x,hx⟩ : K)))
  obtain ⟨z,hz,hzmin⟩ := Finset.exists_min_image S F ⟨y,hy⟩
  obtain ⟨j,hj,hjz⟩ := mem_iUnion₂.mp (hS (mem_univ z))
  exact (not_lt_of_ge (hzmin j hj)) hjz

def LowerTestAt (u φ : ℝ → ℝ) (x : ℝ) : Prop :=
  φ x=u x ∧ ∀ᶠ y in 𝓝 x, φ y≤u y

def ViscosityLineSupersolution (I : Set ℝ) (μ : ℝ) (u : ℝ→ℝ) : Prop :=
  ∀ x∈I,∀ φ : ℝ→ℝ, ContDiffAt ℝ 2 φ x → LowerTestAt u φ x →
    deriv (deriv φ) x + μ*u x≤0

theorem viscosity_line_supports_chord (I : Set ℝ) (hI : Convex ℝ I) (μ : ℝ)
    (hμ : 0≤μ) (u : ℝ→ℝ) (hu : LowerSemicontinuousOn u I)
    (hpos : ∀ x∈I,0<u x) (hv : ViscosityLineSupersolution I μ u)
    (a b : ℝ) (ha : a∈I) (hb : b∈I) (hab : a<b) :
    ∀ t∈Icc a b, u a+(t-a)/(b-a)*(u b-u a)≤u t := by
  intro t ht
  by_contra! hlt
  let q := fun x=>u a+(x-a)/(b-a)*(u b-u a)
  have hq_a : q a=u a := by simp [q]
  have hq_b : q b=u b := by
    have hn := ne_of_gt (sub_pos.mpr hab)
    simp [q,hn]
  have hta : a<t := lt_of_le_of_ne ht.1 (by intro he; subst t; simpa [q] using hlt)
  have htb : t<b := lt_of_le_of_ne ht.2 (by intro he; subst t; rw [show u a+(b-a)/(b-a)*(u b-u a)=u b from hq_b] at hlt; exact lt_irrefl _ hlt)
  have hm : 0<(t-a)*(b-t) := mul_pos (sub_pos.mpr hta) (sub_pos.mpr htb)
  let ε := (q t-u t)/(2*((t-a)*(b-t)))
  have hε : 0<ε := div_pos (sub_pos.mpr hlt) (by positivity)
  let p := fun x=>q x-ε*(x-a)*(b-x)
  have hp₁ : p a=u a := by simp [p,hq_a]
  have hp₂ : p b=u b := by simp [p,hq_b]
  have hp_bad : u t<p t := by
    have hh : ε*(t-a)*(b-t)=(q t-u t)/2 := by
      rw [mul_assoc]
      have aux (X M : ℝ) (hM : M≠0) : X/(2*M)*M=X/2 := by
        field_simp [hM]
      exact aux _ _ (ne_of_gt hm)
    change u t<q t-ε*(t-a)*(b-t)
    rw [hh]
    change u t<q t at hlt
    linarith only [hlt]
  have hSub : Icc a b⊆I := hI.ordConnected.out ha hb
  have hpc : ContDiff ℝ 2 p := by unfold p q; fun_prop
  have hLS : LowerSemicontinuousOn (fun x => u x-p x) (Icc a b) :=
    (hu.mono hSub).add hpc.continuous.neg.continuousOn.lowerSemicontinuousOn
  obtain ⟨x,hx,hMin⟩ := exists_compact_lower_min (Icc a b) isCompact_Icc ⟨t,ht⟩ _ hLS
  have hxneg : u x-p x<0 := (hMin _ ht).trans_lt (sub_neg.mpr hp_bad)
  have hxa : a<x := lt_of_le_of_ne hx.1 (by intro he; subst x; rw [hp₁,sub_self] at hxneg; exact (lt_irrefl _) hxneg)
  have hxb : x<b := lt_of_le_of_ne hx.2 (by intro he; subst x; rw [hp₂,sub_self] at hxneg; exact (lt_irrefl _) hxneg)
  let ψ := fun y=>p y+(u x-p x)
  have hψ : ContDiff ℝ 2 ψ := hpc.add contDiff_const
  have htest : LowerTestAt u ψ x := by
    refine ⟨by dsimp [ψ]; ring,?_⟩
    filter_upwards [Icc_mem_nhds hxa hxb] with y hy
    have hh := hMin y hy
    dsimp only [ψ]
    linarith
  have hder : ∀ z,HasDerivAt ψ ((u b-u a)/(b-a)-ε*(b-z)+ε*(z-a)) z := by
    intro z
    have h₁ := ((hasDerivAt_id z).sub_const a).div_const (b-a)
    have h₂ := (hasDerivAt_const z (u a)).add (h₁.mul_const (u b-u a))
    have h₃ := ((hasDerivAt_id z).sub_const a).const_mul ε
    have h₄ := (hasDerivAt_const z b).sub (hasDerivAt_id z)
    have hh := (h₂.sub (h₃.mul h₄)).add_const (u x-p x)
    convert hh using 1
    simp
    ring
  have hder' : deriv (deriv ψ) x=2*ε := by
    rw [show deriv ψ=(fun z=> (u b-u a)/(b-a)-ε*(b-z)+ε*(z-a)) from funext (fun z=>(hder z).deriv)]
    have hh := ((hasDerivAt_const x ((u b-u a)/(b-a))).sub
      (((hasDerivAt_const x b).sub (hasDerivAt_id x)).const_mul ε)).add
      (((hasDerivAt_id x).sub_const a).const_mul ε)
    convert hh.deriv using 1 <;> ring
  have hcontr := hv x (hSub hx) ψ hψ.contDiffAt htest
  rw [hder'] at hcontr
  nlinarith only [hcontr,hε,mul_nonneg hμ (hpos x (hSub hx)).le]

end
end Circumradius
#print axioms Circumradius.viscosity_line_supports_chord

namespace Circumradius
open Set Filter Metric
open scoped Topology BigOperators
noncomputable section

theorem viscosity_line_concave (I : Set ℝ) (hI : Convex ℝ I) (μ : ℝ)
    (hμ : 0≤μ) (u : ℝ→ℝ) (hu : LowerSemicontinuousOn u I)
    (hpos : ∀ x∈I,0<u x) (hv : ViscosityLineSupersolution I μ u) :
    ConcaveOn ℝ I u := by
  rw [concaveOn_iff_pairwise_pos]
  refine ⟨hI,?_⟩
  intro x hx y hy hne a b ha hb hab
  wlog hxy : x<y generalizing x y a b
  · rw [add_comm (a • u x),add_comm (a • x)]
    exact this hy hx hne.symm hb ha (by linarith) (lt_of_le_of_ne (le_of_not_gt hxy) hne.symm)
  let t := a*x+b*y
  have heq : t-x=b*(y-x) := by
    dsimp [t]
    nlinarith only [congrArg (fun r=>r*x) hab]
  have heq' : y-t=a*(y-x) := by
    dsimp [t]
    nlinarith only [congrArg (fun r=>r*y) hab]
  have hxt : x≤t := sub_nonneg.mp (heq.symm ▸ mul_nonneg hb.le (sub_nonneg.mpr hxy.le))
  have hty : t≤y := sub_nonneg.mp (heq'.symm ▸ mul_nonneg ha.le (sub_nonneg.mpr hxy.le))
  have he : (t-x)/(y-x)=b := by
    apply (div_eq_iff (ne_of_gt (sub_pos.mpr hxy))).mpr
    exact heq
  have hc := viscosity_line_supports_chord I hI μ hμ u hu hpos hv x y hx hy hxy t ⟨hxt,hty⟩
  rw [he] at hc
  change a*u x+b*u y≤u t
  nlinarith only [hc,congrArg (fun r=>r*u x) hab]

theorem viscosity_line_compare_harmonic (I : Set ℝ) (μ : ℝ) (u w σ : ℝ→ℝ)
    (hv : ViscosityLineSupersolution I μ u)
    (a b : ℝ) (hab : a<b) (hSub : Icc a b⊆I)
    (hu : ContinuousOn u (Icc a b)) (hw : ContDiff ℝ 2 w) (hs : ContDiff ℝ 2 σ)
    (hwODE : ∀ x∈Icc a b, deriv (deriv w) x+μ*w x=0)
    (hsODE : ∀ x∈Icc a b, deriv (deriv σ) x+μ*σ x<0)
    (hsPos : ∀ x∈Icc a b,0<σ x)
    (hwa : w a≤u a) (hwb : w b≤u b) :
    ∀ t∈Icc a b,w t≤u t := by
  intro t ht
  by_contra! hlt
  let R := fun x=>(u x-w x)/σ x
  have hR : ContinuousOn R (Icc a b) :=
    (hu.sub hw.continuous.continuousOn).div hs.continuous.continuousOn
      (fun x hx=>ne_of_gt (hsPos x hx))
  obtain ⟨x,hx,hxmin⟩ := isCompact_Icc.exists_isMinOn ⟨t,ht⟩ hR
  have hM : R x<0 := (hxmin ht).trans_lt
    (div_neg_of_neg_of_pos (sub_neg.mpr hlt) (hsPos t ht))
  have hRa : 0≤R a := div_nonneg (sub_nonneg.mpr hwa) (hsPos a ⟨le_rfl,hab.le⟩).le
  have hRb : 0≤R b := div_nonneg (sub_nonneg.mpr hwb) (hsPos b ⟨hab.le,le_rfl⟩).le
  have hxa : a<x := lt_of_le_of_ne hx.1 (by intro he; subst x; linarith only [hRa,hM])
  have hxb : x<b := lt_of_le_of_ne hx.2 (by intro he; subst x; linarith only [hRb,hM])
  let ψ := fun y=>w y+R x*σ y
  have hψ : ContDiff ℝ 2 ψ := hw.add (contDiff_const.mul hs)
  have hψx : ψ x=u x := by
    dsimp only [ψ,R]
    field_simp [ne_of_gt (hsPos x hx)]
    <;> ring
  have hφ : LowerTestAt u ψ x := by
    refine ⟨hψx,?_⟩
    filter_upwards [Icc_mem_nhds hxa hxb] with y hy
    have he := (le_div_iff₀ (hsPos y hy)).mp (hxmin hy)
    dsimp only [ψ]
    linarith only [he]
  have hwd (y : ℝ) : HasDerivAt w (deriv w y) y :=
    ((hw.differentiable (by norm_num)) y).hasDerivAt
  have hsd (y : ℝ) : HasDerivAt σ (deriv σ y) y :=
    ((hs.differentiable (by norm_num)) y).hasDerivAt
  have hwd' (y : ℝ) : HasDerivAt (deriv w) (deriv (deriv w) y) y :=
    (((hw.deriv' (n:=1)).differentiable (by norm_num)) y).hasDerivAt
  have hsd' (y : ℝ) : HasDerivAt (deriv σ) (deriv (deriv σ) y) y :=
    (((hs.deriv' (n:=1)).differentiable (by norm_num)) y).hasDerivAt
  have hd (y : ℝ) : deriv ψ y=deriv w y+R x*deriv σ y :=
    ((hwd y).add ((hsd y).const_mul (R x))).deriv
  have hd' : deriv (deriv ψ) x=deriv (deriv w) x+R x*deriv (deriv σ) x := by
    rw [show deriv ψ=(fun y=>deriv w y+R x*deriv σ y) from funext hd]
    exact ((hwd' x).add ((hsd' x).const_mul (R x))).deriv
  have hV := hv x (hSub hx) ψ hψ.contDiffAt hφ
  rw [hd',← hψx] at hV
  change deriv (deriv w) x+R x*deriv (deriv σ) x+μ*(w x+R x*σ x)≤0 at hV
  have hneg := mul_pos_of_neg_of_neg hM (hsODE x hx)
  nlinarith only [hV,hneg,hwODE x hx,mul_eq_zero_of_right (R x) (hwODE x hx)]

end
end Circumradius
#print axioms Circumradius.viscosity_line_compare_harmonic






namespace Circumradius
open Set Filter Metric
open scoped Topology BigOperators InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def enclosingRadiusAt (K : Set E) (c : E) : ℝ := sSup ((fun x=>‖x-c‖) '' K)

theorem enclosingRadiusAt_achieved (K : Set E) (hK : IsCompact K) (hN : K.Nonempty) (c : E) :
    ∃ x∈K, enclosingRadiusAt K c=‖x-c‖ := by
  obtain ⟨x,hx,hmax⟩ := hK.exists_isMaxOn hN
    ((continuous_id.sub continuous_const).norm.continuousOn : ContinuousOn (fun x=>‖x-c‖) K)
  have hUpper : ∀ y∈K,‖y-c‖≤‖x-c‖ := fun y hy=>hmax hy
  have hc : BddAbove ((fun x=>‖x-c‖) '' K) := ⟨‖x-c‖,by
    rintro _ ⟨y,hy,rfl⟩; exact hUpper y hy⟩
  refine ⟨x,hx,le_antisymm ?_ (le_csSup hc ⟨x,hx,rfl⟩)⟩
  exact csSup_le (hN.image _) (by rintro _ ⟨y,hy,rfl⟩; exact hUpper y hy)

theorem enclosingRadiusAt_upper (K : Set E) (hK : IsCompact K) (hN : K.Nonempty) (c : E) :
    ∀ x∈K,‖x-c‖≤enclosingRadiusAt K c := by
  have hc := (hK.image (continuous_id.sub continuous_const).norm : IsCompact ((fun x=>‖x-c‖) '' K)).bddAbove
  exact fun x hx=>le_csSup hc ⟨x,hx,rfl⟩

theorem enclosingRadiusAt_difference (K : Set E) (hK : IsCompact K) (hN : K.Nonempty) (b c : E) :
    enclosingRadiusAt K b-enclosingRadiusAt K c≤‖b-c‖ := by
  obtain ⟨x,hx,hr⟩ := enclosingRadiusAt_achieved K hK hN b
  rw [hr]
  have he := norm_add_le (x-c) (c-b)
  rw [sub_add_sub_cancel,norm_sub_rev c b] at he
  linarith only [he,enclosingRadiusAt_upper K hK hN c x hx]

theorem enclosingRadiusAt_continuous (K : Set E) (hK : IsCompact K) (hN : K.Nonempty) :
    Continuous (enclosingRadiusAt K) := by
  apply (lipschitzWith_iff_dist_le_mul (K:=1)).mpr ?_ |> LipschitzWith.continuous
  intro b c
  rw [Real.dist_eq,dist_eq_norm,NNReal.coe_one,one_mul,abs_sub_le_iff]
  exact ⟨enclosingRadiusAt_difference K hK hN b c,by
    rw [norm_sub_rev]; exact enclosingRadiusAt_difference K hK hN c b⟩

theorem exists_circumcenter (K : Set E) (hK : IsCompact K) (hN : K.Nonempty) :
    ∃ b : E, ∀ c : E, enclosingRadiusAt K b≤enclosingRadiusAt K c := by
  obtain ⟨x,hx⟩ := hN
  have hN : K.Nonempty := ⟨x,hx⟩
  let R := enclosingRadiusAt K x
  have hR : 0≤R := (norm_nonneg (x-x)).trans (enclosingRadiusAt_upper K hK hN x x hx)
  obtain ⟨b,hb,hmin⟩ := (isCompact_closedBall x R).exists_isMinOn
    ⟨x,mem_closedBall_self hR⟩ (enclosingRadiusAt_continuous K hK hN).continuousOn
  refine ⟨b,fun c=>?_⟩
  by_cases hc : c∈closedBall x R
  · exact hmin hc
  · have hle := hmin (mem_closedBall_self hR)
    have hlt : R<‖x-c‖ := by simpa [mem_closedBall,dist_eq_norm,norm_sub_rev c x] using hc
    exact hle.trans (hlt.le.trans (enclosingRadiusAt_upper K hK hN c x hx))

def circContact (K : Set E) (b : E) : Set E :=
  (fun x=>x-b) '' {x∈K | ‖x-b‖=enclosingRadiusAt K b}

theorem min_norm_point_separates_convex
    (C : Set E) (hC : Convex ℝ C) (d : E) (hd : d∈C) (hmin : ∀ z∈C, ‖d‖≤‖z‖) :
    ∀ x∈C,‖d‖^2≤⟪d,x⟫_ℝ := by
  intro x hx
  have he (t : ℝ) (ht : 0<t) (ht₁ : t≤1) :
      0≤2*⟪d,x-d⟫_ℝ+t*‖x-d‖^2 := by
    have hmem : d+t • (x-d)∈C := by
      have hs := hC hd hx (a:=1-t) (b:=t) (sub_nonneg.mpr ht₁) ht.le (by ring)
      convert hs using 1
      module
    have hh := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hmin _ hmem)
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht,mul_pow] at hh
    apply nonneg_of_mul_nonneg_left _ ht
    nlinarith only [hh]
  have hl : Tendsto (fun t : ℝ=>2*⟪d,x-d⟫_ℝ+t*‖x-d‖^2) (𝓝[>] 0)
      (𝓝 (2*⟪d,x-d⟫_ℝ)) := by
    have hc : Continuous (fun t : ℝ=>2*⟪d,x-d⟫_ℝ+t*‖x-d‖^2) := by fun_prop
    have ht := hc.continuousAt (x:=0).continuousWithinAt (s:=Ioi (0:ℝ))
    change Tendsto _ _ _ at ht
    simpa using ht
  have hn : 0≤2*⟪d,x-d⟫_ℝ := le_of_tendsto_of_tendsto tendsto_const_nhds hl
    (by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with t ht ht₁
      exact he t ht ht₁.le)
  rw [inner_sub_right,real_inner_self_eq_norm_sq] at hn
  linarith only [hn]

theorem circumcenter_balanced_contacts (K : Set E)
    (hK : IsCompact K) (hN : K.Nonempty) (b : E)
    (hMin : ∀ c, enclosingRadiusAt K b≤enclosingRadiusAt K c) :
    (0:E)∈closure (convexHull ℝ (circContact K b)) := by
  classical
  let R := enclosingRadiusAt K b
  let S := circContact K b
  let C := closure (convexHull ℝ S)
  have hSN : S.Nonempty := by
    obtain ⟨x,hx,he⟩ := enclosingRadiusAt_achieved K hK hN b
    exact ⟨x-b,x,⟨hx,he.symm⟩,rfl⟩
  have hCS : C⊆closedBall (0:E) R := by
    apply closure_minimal _ isClosed_closedBall
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨x,hx,rfl⟩
    rw [mem_closedBall,dist_eq_norm,sub_zero]
    exact hx.2.le
  have hC : IsCompact C := (isCompact_closedBall (0:E) R).of_isClosed_subset isClosed_closure hCS
  by_contra hn
  obtain ⟨d,hd,hmin⟩ := hC.exists_isMinOn (hSN.mono ((subset_convexHull ℝ S).trans subset_closure)) continuous_norm.continuousOn
  have hdn : d≠0 := fun he=>hn (he ▸ hd)
  have hdp : 0<‖d‖ := norm_pos_iff.mpr hdn
  have hdsep (e : E) (he : e∈S) : ‖d‖^2≤⟪d,e⟫_ℝ :=
    min_norm_point_separates_convex C (convex_convexHull ℝ S).closure d hd hmin e (subset_closure (subset_convexHull ℝ S he))
  let t := fun n : ℕ=>(1:ℝ)/(n+1)
  have ht0 : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have htPos (n : ℕ) : 0<t n := by dsimp [t]; positivity
  have hx (n : ℕ) : ∃ x∈K,R≤‖x-(b+t n • d)‖ := by
    obtain ⟨x,hx,he⟩ := enclosingRadiusAt_achieved K hK hN (b+t n • d)
    exact ⟨x,hx,he ▸ hMin _⟩
  choose x hx hxR using hx
  obtain ⟨z,hz,φ,hφ,hzlim⟩ := hK.tendsto_subseq hx
  have hRbound (n : ℕ) : ‖x n-b‖≤R := enclosingRadiusAt_upper K hK hN b _ (hx n)
  have hr0 : 0≤R := (norm_nonneg _).trans (hRbound 0)
  have hp (n : ℕ) : ⟪d,x n-b⟫_ℝ≤t n*‖d‖^2/2 := by
    have hnorm := (sq_le_sq₀ hr0 (norm_nonneg _)).mpr (hxR n)
    have hnorm' := (sq_le_sq₀ (norm_nonneg _) hr0).mpr (hRbound n)
    have he : x n-(b+t n • d)=(x n-b)-(t n • d) := by abel
    rw [he,norm_sub_sq_real,real_inner_smul_right,real_inner_comm d (x n-b),norm_smul,
      Real.norm_eq_abs,abs_of_pos (htPos n),mul_pow] at hnorm
    exact (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      (by apply le_of_mul_le_mul_left _ (htPos n); nlinarith only [hnorm,hnorm'])
  have hta : Tendsto (fun n=>t (φ n)) atTop (𝓝 0) := ht0.comp hφ.tendsto_atTop
  have hzd : Tendsto (fun n=>⟪d,x (φ n)-b⟫_ℝ) atTop (𝓝 ⟪d,z-b⟫_ℝ) :=
    tendsto_const_nhds.inner (hzlim.sub tendsto_const_nhds)
  have hzd0 : ⟪d,z-b⟫_ℝ≤0 := le_of_tendsto_of_tendsto' hzd
    (by simpa using ((hta.mul_const (‖d‖^2)).div_const 2)) (fun n=>hp (φ n))
  have hbLim : Tendsto (fun n=>‖x (φ n)-(b+t (φ n) • d)‖) atTop (𝓝 ‖z-b‖) := by
    simpa using (hzlim.sub (tendsto_const_nhds.add (hta.smul tendsto_const_nhds))).norm
  have hzR : R≤‖z-b‖ := le_of_tendsto_of_tendsto' tendsto_const_nhds hbLim (fun n=>hxR (φ n))
  have hzS : z-b∈S := ⟨z,⟨hz,le_antisymm (enclosingRadiusAt_upper K hK hN b z hz) hzR⟩,rfl⟩
  nlinarith only [hdsep _ hzS,hzd0,sq_pos_of_pos hdp]

end
end Circumradius

#print axioms Circumradius.circumcenter_balanced_contacts

namespace Circumradius
open Set Filter Metric
open scoped Topology BigOperators
noncomputable section

theorem viscosity_line_strict_initial_increase
    (I : Set ℝ) (hI : IsOpen I) (hIC : Convex ℝ I) (κ q : ℝ) (hκ : 0<κ)
    (h₁ : Real.pi/2<κ*q) (h₂ : κ*q<Real.pi) (hSub : Icc (0:ℝ) q⊆I)
    (u : ℝ→ℝ) (hu : LowerSemicontinuousOn u I) (hp : ∀ x∈I,0<u x)
    (hv : ViscosityLineSupersolution I (κ^2) u) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), u 0<u t := by
  have hq : 0<q := pos_of_mul_pos_right (by linarith only [h₁,Real.pi_pos] : 0<κ*q) hκ.le
  have hκq : 0<κ*q := mul_pos hκ hq
  have hsinq : 0<Real.sin (κ*q) := Real.sin_pos_of_mem_Ioo ⟨hκq,h₂⟩
  have hcosq : Real.cos (κ*q)<0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt h₁ (by linarith only [h₂,Real.pi_pos])
  let A := u 0
  let B := (u q-u 0*Real.cos (κ*q))/Real.sin (κ*q)
  have hA : 0<A := hp _ (hSub ⟨le_rfl,hq.le⟩)
  have hB : 0<B := by
    dsimp only [B]
    exact div_pos (sub_pos.mpr ((mul_neg_of_pos_of_neg hA hcosq).trans (hp _ (hSub ⟨hq.le,le_rfl⟩)))) hsinq
  let w := fun t=>A*Real.cos (κ*t)+B*Real.sin (κ*t)
  have hw0 : w 0=u 0 := by simp [w,A]
  have hwq : w q=u q := by
    dsimp only [w,A,B]
    rw [div_mul_cancel₀ _ (ne_of_gt hsinq)]
    ring
  let ell := (κ+Real.pi/q)/2
  have hell : κ<ell := by dsimp [ell]; linarith only [(lt_div_iff₀ hq).mpr h₂]
  have hell0 : 0<ell := hκ.trans hell
  have hellq : ell*q<Real.pi := by
    dsimp only [ell]
    have he : Real.pi/q*q=Real.pi := div_mul_cancel₀ _ (ne_of_gt hq)
    nlinarith only [he,h₂]
  let σ := fun t=>Real.cos (ell*(t-q/2))
  have hσPos (t : ℝ) (ht : t∈Icc (0:ℝ) q) : 0<σ t := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · nlinarith only [mul_nonneg hell0.le ht.1,hellq]
    · nlinarith only [mul_le_mul_of_nonneg_left ht.2 hell0.le,hellq]
  have hwd (t : ℝ) : HasDerivAt w (-A*κ*Real.sin (κ*t)+B*κ*Real.cos (κ*t)) t := by
    have he := (hasDerivAt_id t).const_mul κ
    convert (((Real.hasDerivAt_cos (κ*t)).comp t he).const_mul A).add
      (((Real.hasDerivAt_sin (κ*t)).comp t he).const_mul B) using 1
    simp
    ring
  have hwODE (t : ℝ) (_ : t∈Icc (0:ℝ) q) : deriv (deriv w) t+κ^2*w t=0 := by
    rw [show deriv w=(fun t=>-A*κ*Real.sin (κ*t)+B*κ*Real.cos (κ*t)) from funext (fun t=>(hwd t).deriv)]
    have he := (hasDerivAt_id t).const_mul κ
    have hd : HasDerivAt (fun x=>-A*κ*Real.sin (κ*x)+B*κ*Real.cos (κ*x))
        ((-A*κ)*(Real.cos (κ*t)*κ)+(B*κ)*(-Real.sin (κ*t)*κ)) t := by
      simpa [Function.comp_def] using ((((Real.hasDerivAt_sin (κ*t)).comp t he).const_mul (-A*κ)).add
        (((Real.hasDerivAt_cos (κ*t)).comp t he).const_mul (B*κ)))
    rw [hd.deriv]
    dsimp [w]
    ring
  have hσd (t : ℝ) : HasDerivAt σ (-ell*Real.sin (ell*(t-q/2))) t := by
    have he := ((hasDerivAt_id t).sub_const (q/2)).const_mul ell
    convert (Real.hasDerivAt_cos (ell*(t-q/2))).comp t he using 1
    simp
    ring
  have hσODE (t : ℝ) (ht : t∈Icc (0:ℝ) q) : deriv (deriv σ) t+κ^2*σ t<0 := by
    rw [show deriv σ=(fun t=>-ell*Real.sin (ell*(t-q/2))) from funext (fun t=>(hσd t).deriv)]
    have he := ((hasDerivAt_id t).sub_const (q/2)).const_mul ell
    have hd : HasDerivAt (fun x=>-ell*Real.sin (ell*(x-q/2))) (-ell*(Real.cos (ell*(t-q/2))*ell)) t := by
      simpa [Function.comp_def] using (((Real.hasDerivAt_sin (ell*(t-q/2))).comp t he).const_mul (-ell))
    rw [hd.deriv]
    have hneg := mul_neg_of_neg_of_pos (sub_neg.mpr ((sq_lt_sq₀ hκ.le hell0.le).mpr hell)) (hσPos t ht)
    change _+κ^2*σ t<0
    dsimp only [σ] at *
    nlinarith only [hneg]
  have huw : ContinuousOn u (Icc 0 q) :=
    ((viscosity_line_concave I hIC _ (sq_nonneg κ) u hu hp hv).continuousOn hI).mono hSub
  have hwC : ContDiff ℝ 2 w := by unfold w; fun_prop
  have hσC : ContDiff ℝ 2 σ := by unfold σ; fun_prop
  have hc := viscosity_line_compare_harmonic I (κ^2) u w σ hv 0 q hq hSub huw hwC hσC
    hwODE hσODE hσPos hw0.le hwq.le
  have hwD : HasDerivAt w (B*κ) 0 := by simpa using hwd 0
  have hf := (hasDerivAt_iff_tendsto_slope_left_right.mp hwD).2
    (Ioi_mem_nhds (mul_pos hB hκ))
  filter_upwards [hf,Ioo_mem_nhdsGT hq] with t ht htq
  have hn : 0<slope w 0 t := ht
  rw [slope_def_field,sub_zero] at hn
  have hwlt : w 0<w t := sub_pos.mp ((div_pos_iff_of_pos_right htq.1).mp hn)
  exact (hw0 ▸ hwlt).trans_le (hc t ⟨htq.1.le,htq.2.le⟩)

end
end Circumradius

#print axioms Circumradius.viscosity_line_strict_initial_increase

namespace Circumradius
open Set Filter Metric
open scoped Topology BigOperators InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def LowerTestAtH (u φ : E→ℝ) (x : E) : Prop :=
  φ x=u x ∧ ∀ᶠ y in 𝓝 x,φ y≤u y

/-- In finite-dimensional real Hilbert spaces the directional inequalities over all unit
vectors express the largest-Hessian supersolution condition. -/
def LargestHessianViscositySuper (Ω : Set E) (μ : ℝ) (u : E→ℝ) : Prop :=
  ∀ x∈Ω,∀ φ : E→ℝ, ContDiffAt ℝ 2 φ x → LowerTestAtH u φ x →
    ∀ e : E,‖e‖=1 → deriv (deriv (fun t : ℝ=>φ (x+t • e))) 0+μ*u x≤0

def axisCoordinate (e p : E) (t₀ : ℝ) (y : E) : ℝ := t₀+⟪e,y-p⟫_ℝ

def axisResidual (e p : E) (y : E) : E := y-p-⟪e,y-p⟫_ℝ • e

theorem axisCoordinate_shift (e p y : E) (he : ‖e‖=1) (a t : ℝ) :
    axisCoordinate e p a (y+t • e)=axisCoordinate e p a y+t := by
  unfold axisCoordinate
  rw [show y+t • e-p=(y-p)+t • e by abel,inner_add_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,he]
  ring

theorem axisResidual_shift (e p y : E) (he : ‖e‖=1) (t : ℝ) :
    axisResidual e p (y+t • e)=axisResidual e p y := by
  unfold axisResidual
  rw [show y+t • e-p=(y-p)+t • e by abel,inner_add_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,he]
  simp only [one_pow,mul_one,add_smul]
  abel

theorem axisCoordinate_dist (e p y : E) (he : ‖e‖=1) (t₀ : ℝ) :
    |axisCoordinate e p t₀ y-t₀|≤‖y-p‖ := by
  rw [axisCoordinate,add_sub_cancel_left]
  simpa [he] using abs_real_inner_le_norm e (y-p)

theorem axisCoordinate_smooth (e p : E) (a : ℝ) : ContDiff ℝ 2 (axisCoordinate e p a) := by
  unfold axisCoordinate
  exact contDiff_const.add (contDiff_const.inner ℝ (contDiff_id.sub contDiff_const))

theorem axisResidual_smooth (e p : E) : ContDiff ℝ 2 (axisResidual e p) := by
  unfold axisResidual
  exact (contDiff_id.sub contDiff_const).sub
    ((contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)).smul contDiff_const)

theorem lower_lsc_limit_le_of_upper
    {X : Type*} [TopologicalSpace X] (U : Set X) (u : X→ℝ)
    {x : X} (hx : x∈U) (hu : LowerSemicontinuousOn u U)
    {ξ : ℕ→X} (hξ : Tendsto ξ atTop (𝓝 x)) (hξU : ∀ n,ξ n∈U)
    {F : ℕ→ℝ} {a : ℝ} (hF : Tendsto F atTop (𝓝 a)) (hB : ∀ n,u (ξ n)≤F n) :
    u x≤a := by
  by_contra! h
  let c := (a+u x)/2
  have hc : a<c ∧ c<u x := by dsimp [c]; constructor <;> linarith only [h]
  have hwithin : Tendsto ξ atTop (𝓝[U] x) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ξ hξ (Eventually.of_forall hξU)
  have hL := hwithin.eventually (hu x hx c hc.2)
  have hU := hF.eventually (Iio_mem_nhds hc.1)
  obtain ⟨n,hn⟩ := (hL.and hU).exists
  exact lt_irrefl _ (hn.1.trans_le ((hB n).trans hn.2.le))

theorem lower_lsc_limit_eq_of_upper
    {X : Type*} [TopologicalSpace X] (U : Set X) (u : X→ℝ)
    {x : X} (hx : x∈U) (hu : LowerSemicontinuousOn u U)
    {ξ : ℕ→X} (hξ : Tendsto ξ atTop (𝓝 x)) (hξU : ∀ n,ξ n∈U)
    {F : ℕ→ℝ} (hF : Tendsto F atTop (𝓝 (u x))) (hB : ∀ n,u (ξ n)≤F n) :
    Tendsto (fun n=>u (ξ n)) atTop (𝓝 (u x)) := by
  rw [tendsto_order]
  constructor
  · intro r hr
    have hw : Tendsto ξ atTop (𝓝[U] x) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ξ hξ (Eventually.of_forall hξU)
    exact hw.eventually (hu x hx r hr)
  · intro r hr
    filter_upwards [hF.eventually (Iio_mem_nhds hr)] with n hn
    exact (hB n).trans_lt hn

theorem axis_penalty_compact_contact
    (Ω : Set E) (u : E→ℝ) (hu : LowerSemicontinuousOn u Ω) (hpos : ∀ y∈Ω,0<u y)
    (e p : E) (he : ‖e‖=1) (t₀ δ : ℝ) (hδ : 0<δ) (hK : closedBall p δ⊆Ω)
    (φ : ℝ→ℝ) (hφ : ContinuousOn φ (Icc (t₀-δ) (t₀+δ)))
    (hTouch : φ t₀=u p)
    (hStrict : ∀ t∈Icc (t₀-δ) (t₀+δ), t≠t₀ → φ t<u (p+(t-t₀) • e)) :
    ∃ y : ℕ→E, ∃ m : ℕ→ℝ, (∀ n,0<m n) ∧
      Tendsto y atTop (𝓝 p) ∧ Tendsto (fun n=>u (y n)) atTop (𝓝 (u p)) ∧
      (∀ n,y n∈closedBall p δ) ∧
      ∀ n, ∀ z∈closedBall p δ,
        u (y n)-φ (axisCoordinate e p t₀ (y n))+m n*‖axisResidual e p (y n)‖^2 ≤
        u z-φ (axisCoordinate e p t₀ z)+m n*‖axisResidual e p z‖^2 := by
  classical
  let K := closedBall p δ
  let T := axisCoordinate e p t₀
  let Z := axisResidual e p
  have hp : p∈K := mem_closedBall_self hδ.le
  have hT : Continuous T := (axisCoordinate_smooth e p t₀).continuous
  have hZ : Continuous Z := (axisResidual_smooth e p).continuous
  have hmap : MapsTo T K (Icc (t₀-δ) (t₀+δ)) := by
    intro y hy
    have hn := (axisCoordinate_dist e p y he t₀).trans (by simpa [K,mem_closedBall,dist_eq_norm] using hy)
    obtain ⟨hlo,hhi⟩ := abs_le.mp hn
    exact ⟨by linarith only [hlo],by linarith only [hhi]⟩
  have hφT := hφ.comp hT.continuousOn hmap
  have hTp : T p=t₀ := by simp [T,axisCoordinate]
  have hZp : Z p=0 := by simp [Z,axisResidual]
  have hMin (n : ℕ) :
      ∃ y∈K, ∀ z∈K,
        u y-φ (T y)+(n+1)*‖Z y‖^2≤u z-φ (T z)+(n+1)*‖Z z‖^2 := by
    have hc : ContinuousOn (fun y=> -φ (T y)+(n+1)*‖Z y‖^2) K :=
      hφT.neg.add (continuous_const.mul (hZ.norm.pow 2)).continuousOn
    obtain ⟨x,hx,hmin⟩ := exists_compact_lower_min K (isCompact_closedBall p δ) ⟨p,hp⟩ _
      ((hu.mono hK).add hc.lowerSemicontinuousOn)
    exact ⟨x,hx,fun z hz=>by simpa only [sub_eq_add_neg,add_assoc] using hmin z hz⟩
  choose w hw hwMin using hMin
  let m₀ := fun n : ℕ=>(n:ℝ)+1
  have hm (n : ℕ) : 0<m₀ n := by dsimp [m₀]; positivity
  have hwCmp (n : ℕ) : u (w n)+m₀ n*‖Z (w n)‖^2≤φ (T (w n)) := by
    have hne := hwMin n p hp
    rw [hTp,hZp,hTouch,norm_zero] at hne
    dsimp only [m₀]
    nlinarith only [hne]
  obtain ⟨x,hx,hmax⟩ := (isCompact_closedBall p δ).exists_isMaxOn ⟨p,hp⟩ hφT
  let C := max (φ (T x)) 0
  have hC : 0≤C := le_max_right _ _
  have hzbound (n : ℕ) : ‖Z (w n)‖^2≤C*(1/((n:ℝ)+1)) := by
    rw [mul_one_div,le_div_iff₀ (by positivity)]
    have h₁ : φ (T (w n))≤φ (T x) := hmax (hw n)
    have hc := hwCmp n
    change u (w n)+((n:ℝ)+1)*‖Z (w n)‖^2≤φ (T (w n)) at hc
    nlinarith only [hc,(hpos _ (hK (hw n))).le,h₁,le_max_left (φ (T x)) 0]
  obtain ⟨xlim,hxl,φi,hφi,hlim⟩ := (isCompact_closedBall p δ).tendsto_subseq hw
  let y := w∘φi
  have hyK (n : ℕ) : y n∈K := hw _
  have hξ : Tendsto (fun n=>1/((φi n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφi.tendsto_atTop
  have hzlim : Tendsto (fun n=>‖Z (y n)‖^2) atTop (𝓝 (‖Z xlim‖^2)) :=
    ((hZ.continuousAt.tendsto.comp hlim).norm).pow _
  have hz0 := le_of_tendsto_of_tendsto' hzlim (by simpa using hξ.const_mul C) (fun n=>hzbound (φi n))
  have hZ0 : Z xlim=0 := norm_eq_zero.mp (by nlinarith only [hz0,norm_nonneg (Z xlim)])
  have hpEq : xlim=p+(T xlim-t₀) • e := by
    dsimp only [Z,axisResidual] at hZ0
    have hh := sub_eq_zero.mp hZ0
    unfold T axisCoordinate
    rw [add_sub_cancel_left,← hh]
    abel
  have hφlim : Tendsto (fun n=>φ (T (y n))) atTop (𝓝 (φ (T xlim))) :=
    (hφT xlim hxl).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within y hlim (Eventually.of_forall hyK))
  have hup (n : ℕ) : u (y n)≤φ (T (y n)) :=
    (le_add_of_nonneg_right (mul_nonneg (hm (φi n)).le (sq_nonneg _))).trans (hwCmp (φi n))
  have hxU := lower_lsc_limit_le_of_upper Ω u (hK hxl) hu hlim (fun n=>hK (hyK n)) hφlim hup
  have hT0 : T xlim=t₀ := by
    by_contra hn
    have hh := hStrict _ (hmap hxl) hn
    rw [← hpEq] at hh
    exact (not_lt_of_ge hxU) hh
  have hX : xlim=p := by rw [hpEq,hT0,sub_self,zero_smul,add_zero]
  rw [hX] at hlim hφlim
  have hyu : Tendsto (fun n=>u (y n)) atTop (𝓝 (u p)) :=
    lower_lsc_limit_eq_of_upper Ω u (hK hp) hu hlim (fun n=>hK (hyK n))
      (by simpa [hTp,hTouch] using hφlim) hup
  exact ⟨y,m₀∘φi,fun n=>hm _,hlim,hyu,hyK,fun n z hz=>hwMin (φi n) z hz⟩

end
end Circumradius

#print axioms Circumradius.axis_penalty_compact_contact

namespace Circumradius
open Set Filter Metric
open scoped Topology BigOperators InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 900000 in
theorem largest_hessian_viscosity_restrict_axis
    (Ω : Set E) (hΩ : IsOpen Ω) (μ : ℝ) (u : E→ℝ)
    (hu : LowerSemicontinuousOn u Ω) (hpos : ∀ x∈Ω,0<u x)
    (hSuper : LargestHessianViscositySuper Ω μ u)
    (x e : E) (he : ‖e‖=1) :
    ViscosityLineSupersolution ((fun t : ℝ=>x+t • e) ⁻¹' Ω) μ (fun t=>u (x+t • e)) := by
  intro t₀ ht₀ φ hφ hTest
  let p := x+t₀ • e
  change p∈Ω at ht₀
  let φs := fun t=>φ t-(t-t₀)^4
  have hφs : ContDiffAt ℝ 2 φs t₀ := hφ.sub (by fun_prop)
  obtain ⟨U,hU,hφU⟩ := hφs.contDiffOn (m:=2) le_rfl (by simp)
  have hφF : {t : ℝ | φ t≤u (x+t • e)}∈𝓝 t₀ := hTest.2
  obtain ⟨r,hr,hrSub⟩ := Metric.mem_nhds_iff.mp (inter_mem hU hφF)
  obtain ⟨s,hs,hsSub⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds ht₀)
  let δ := min r s/2
  have hδ : 0<δ := div_pos (lt_min hr hs) (by norm_num)
  have hδr : δ<r := by
    have hh := min_le_left r s
    dsimp [δ]
    linarith only [hh,hr]
  have hδs : δ<s := by
    have hh := min_le_right r s
    dsimp [δ]
    linarith only [hh,hs]
  have hK : closedBall p δ⊆Ω := (closedBall_subset_ball hδs).trans hsSub
  have hI : Icc (t₀-δ) (t₀+δ)⊆ball t₀ r := by
    intro t ht
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [ht.1,ht.2]
  have hC : ContDiffOn ℝ 2 φs (ball t₀ r) := hφU.mono (fun t ht=>(hrSub ht).1)
  have hEq : φs t₀=u p := by simpa [φs,p] using hTest.1
  have hStrict (t : ℝ) (ht : t∈Icc (t₀-δ) (t₀+δ)) (hne : t≠t₀) :
      φs t<u (p+(t-t₀) • e) := by
    have hi := (hrSub (hI ht)).2
    have heq : p+(t-t₀) • e=x+t • e := by dsimp [p]; module
    rw [heq]
    dsimp [φs]
    exact (sub_lt_self _ (by
      rw [show (t-t₀)^4=((t-t₀)^2)^2 by ring]
      exact sq_pos_of_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hne)))).trans_le hi
  obtain ⟨y,m,hm,hy,hyu,hyK,hyMin⟩ :=
    axis_penalty_compact_contact Ω u hu hpos e p he t₀ δ hδ hK φs
      (hC.continuousOn.mono hI) hEq hStrict
  let T := axisCoordinate e p t₀
  let Z := axisResidual e p
  have hT : Continuous T := (axisCoordinate_smooth e p _).continuous
  have hTp : T p=t₀ := by simp [T,axisCoordinate]
  have hTy : Tendsto (fun n=>T (y n)) atTop (𝓝 t₀) := by simpa [hTp] using hT.continuousAt.tendsto.comp hy
  have hTin (n : ℕ) : T (y n)∈ball t₀ r := by
    refine hI ?_
    have hw := (axisCoordinate_dist e p (y n) he t₀).trans
      (by simpa [mem_closedBall,dist_eq_norm] using hyK n)
    obtain ⟨hl,hh⟩ := abs_le.mp hw
    exact ⟨by linarith only [hl],by linarith only [hh]⟩
  have hEventually : ∀ᶠ n in atTop, y n∈ball p δ := hy.eventually (ball_mem_nhds _ hδ)
  have hD2 : ContinuousOn (deriv (deriv φs)) (ball t₀ r) := by
    exact ((hC.deriv_of_isOpen (m:=1) isOpen_ball (by norm_num)).deriv_of_isOpen (m:=0)
      isOpen_ball (by norm_num)).continuousOn
  have hDlim : Tendsto (fun n=>deriv (deriv φs) (T (y n))) atTop (𝓝 (deriv (deriv φs) t₀)) :=
    (hD2 t₀ (mem_ball_self hr)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hTy (Eventually.of_forall hTin))
  have hineq : ∀ᶠ n in atTop, deriv (deriv φs) (T (y n))+μ*u (y n)≤0 := by
    filter_upwards [hEventually] with n hn
    let G := fun z=>φs (T z)-m n*‖Z z‖^2
    let ψ := fun z=>G z+(u (y n)-G (y n))
    have hGC : ContDiffAt ℝ 2 G (y n) := by
      have htC : ContDiffAt ℝ 2 φs (T (y n)) := hC.contDiffAt (isOpen_ball.mem_nhds (hTin n))
      have hzC : ContDiff ℝ 2 (fun z=>‖Z z‖^2) :=
        (contDiff_norm_sq ℝ).comp (axisResidual_smooth e p)
      exact (htC.comp (y n) (axisCoordinate_smooth e p t₀).contDiffAt).sub
        ((contDiff_const.mul hzC).contDiffAt)
    have hψC : ContDiffAt ℝ 2 ψ (y n) := hGC.add contDiffAt_const
    have hTouchψ : LowerTestAtH u ψ (y n) := by
      refine ⟨by dsimp [ψ]; ring,?_⟩
      filter_upwards [mem_nhds_iff.mpr ⟨ball p δ,ball_subset_closedBall,isOpen_ball,hn⟩] with z hz
      have hcomp := hyMin n z hz
      dsimp only [ψ,G]
      linarith only [hcomp]
    have hineq := hSuper (y n) (hK (hyK n)) ψ hψC hTouchψ e he
    have hax : (fun t : ℝ=>ψ (y n+t • e))=
      (fun t=>φs (T (y n)+t)-(m n*‖Z (y n)‖^2)+(u (y n)-G (y n))) := by
      funext t
      dsimp only [ψ,G,T,Z]
      rw [axisCoordinate_shift e p (y n) he,axisResidual_shift e p (y n) he]
    rw [hax] at hineq
    have hDiff1 : ∀ t ∈ ball (0:ℝ) (r-dist (T (y n)) t₀),deriv
      (fun q=>φs (T (y n)+q)-(m n*‖Z (y n)‖^2)+(u (y n)-G (y n))) t =
      deriv φs (T (y n)+t) := by
      intro t ht
      have hP : T (y n)+t∈ball t₀ r := by
        rw [mem_ball] at ht ⊢
        have he := dist_triangle (T (y n)+t) (T (y n)) t₀
        have hd : dist (T (y n)+t) (T (y n))=dist t 0 := by simp [Real.dist_eq]
        rw [hd] at he
        linarith only [he,ht]
      have hd := ((hC.contDiffAt (isOpen_ball.mem_nhds hP)).differentiableAt (by norm_num)).hasDerivAt
      simpa using (((hd.comp t ((hasDerivAt_id t).const_add (T (y n)))).sub_const
        (m n*‖Z (y n)‖^2)).add_const (u (y n)-G (y n))).deriv
    have hw0 : (0:ℝ)∈ball 0 (r-dist (T (y n)) t₀) := mem_ball_self (sub_pos.mpr (hTin n))
    have hdEq : (deriv (fun q=>φs (T (y n)+q)-(m n*‖Z (y n)‖^2)+(u (y n)-G (y n)))) =ᶠ[𝓝 0]
        (fun t=>deriv φs (T (y n)+t)) := by
      filter_upwards [isOpen_ball.mem_nhds hw0] with t ht
      exact hDiff1 t ht
    rw [hdEq.deriv_eq] at hineq
    have hdC := (hC.deriv_of_isOpen (m:=1) isOpen_ball (by norm_num)).contDiffAt
      (isOpen_ball.mem_nhds (hTin n))
    have hdA := (hdC.differentiableAt (by norm_num)).hasDerivAt
    have hdAn : deriv (fun t=>deriv φs (T (y n)+t)) 0=deriv (deriv φs) (T (y n)) := by
      simpa using (hdA.comp_of_eq 0 ((hasDerivAt_id (0:ℝ)).const_add (T (y n))) (by simp)).deriv
    rwa [hdAn] at hineq
  have hf := hDlim.add (tendsto_const_nhds.mul hyu : Tendsto (fun n=>μ*u (y n)) atTop (𝓝 (μ*u p)))
  have hFin := le_of_tendsto hf hineq
  have hDφ : deriv (deriv φs) t₀=deriv (deriv φ) t₀ := by
    have hh : ∀ t∈ball t₀ r, deriv φs t=deriv φ t-4*(t-t₀)^3 := by
      intro t ht
      have hP : ContDiffAt ℝ 2 φ t := by
        convert (hC.contDiffAt (isOpen_ball.mem_nhds ht)).add
          (show ContDiffAt ℝ 2 (fun t=>(t-t₀)^4) t by fun_prop) using 1
        ext q; dsimp [φs]; ring
      have hd := (hP.differentiableAt (by norm_num)).hasDerivAt
      have hd4 := ((hasDerivAt_id t).sub_const t₀).pow 4
      simpa [φs] using (hd.sub hd4).deriv
    have heq : deriv φs =ᶠ[𝓝 t₀] (fun t=>deriv φ t-4*(t-t₀)^3) := by
      filter_upwards [ball_mem_nhds t₀ hr] with t ht
      exact hh t ht
    rw [heq.deriv_eq]
    have hφC : ContDiffOn ℝ 2 φ (ball t₀ r) := by
      convert hC.add (show ContDiffOn ℝ 2 (fun t=>(t-t₀)^4) (ball t₀ r) by fun_prop) using 1
      ext q
      dsimp [φs]
      ring
    have hd := (((hφC.deriv_of_isOpen (m:=1) isOpen_ball (by norm_num)).contDiffAt
      (ball_mem_nhds t₀ hr)).differentiableAt (by norm_num))
    simpa using (hd.hasDerivAt.sub (((hasDerivAt_id t₀).sub_const t₀).pow 3 |>.const_mul 4)).deriv
  exact hDφ ▸ hFin

end
end Circumradius
#print axioms Circumradius.largest_hessian_viscosity_restrict_axis

namespace Circumradius
open Set Filter Metric
open scoped Topology BigOperators
noncomputable section
theorem viscosity_line_uniform_strict_initial_increase
    (κ q A : ℝ) (hκ : 0<κ) (hA : 0<A)
    (h₁ : Real.pi/2<κ*q) (h₂ : κ*q<Real.pi) :
    ∃ w : ℝ→ℝ, (∀ᶠ t in 𝓝[>] (0:ℝ),A<w t) ∧
      ∀ (I : Set ℝ) (hI : IsOpen I) (hIC : Convex ℝ I) (hSub : Icc (0:ℝ) q⊆I)
        (u : ℝ→ℝ) (hu : LowerSemicontinuousOn u I) (hp : ∀ x∈I,0<u x)
        (hv : ViscosityLineSupersolution I (κ^2) u) (h0 : u 0=A),
        ∀ t∈Icc (0:ℝ) q,w t≤u t := by
  have hq : 0<q := pos_of_mul_pos_right (by linarith only [h₁,Real.pi_pos] : 0<κ*q) hκ.le
  have hκq : 0<κ*q := mul_pos hκ hq
  have hsinq : 0<Real.sin (κ*q) := Real.sin_pos_of_mem_Ioo ⟨hκq,h₂⟩
  have hcosq : Real.cos (κ*q)<0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt h₁ (by linarith only [h₂,Real.pi_pos])
  let B := (-A*Real.cos (κ*q))/Real.sin (κ*q)
  have hB : 0<B := div_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos hA) hcosq) hsinq
  let w := fun t=>A*Real.cos (κ*t)+B*Real.sin (κ*t)
  have hw0 : w 0=A := by simp [w]
  have hwq : w q=0 := by
    dsimp only [w,B]
    rw [div_mul_cancel₀ _ (ne_of_gt hsinq)]
    ring
  let ell := (κ+Real.pi/q)/2
  have hell : κ<ell := by dsimp [ell]; linarith only [(lt_div_iff₀ hq).mpr h₂]
  have hell0 : 0<ell := hκ.trans hell
  have hellq : ell*q<Real.pi := by
    dsimp only [ell]
    have he : Real.pi/q*q=Real.pi := div_mul_cancel₀ _ (ne_of_gt hq)
    nlinarith only [he,h₂]
  let σ := fun t=>Real.cos (ell*(t-q/2))
  have hσPos (t : ℝ) (ht : t∈Icc (0:ℝ) q) : 0<σ t := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · nlinarith only [mul_nonneg hell0.le ht.1,hellq]
    · nlinarith only [mul_le_mul_of_nonneg_left ht.2 hell0.le,hellq]
  have hwd (t : ℝ) : HasDerivAt w (-A*κ*Real.sin (κ*t)+B*κ*Real.cos (κ*t)) t := by
    have he := (hasDerivAt_id t).const_mul κ
    convert (((Real.hasDerivAt_cos (κ*t)).comp t he).const_mul A).add
      (((Real.hasDerivAt_sin (κ*t)).comp t he).const_mul B) using 1
    simp
    ring
  have hwODE (t : ℝ) (_ : t∈Icc (0:ℝ) q) : deriv (deriv w) t+κ^2*w t=0 := by
    rw [show deriv w=(fun t=>-A*κ*Real.sin (κ*t)+B*κ*Real.cos (κ*t)) from funext (fun t=>(hwd t).deriv)]
    have he := (hasDerivAt_id t).const_mul κ
    have hd : HasDerivAt (fun x=>-A*κ*Real.sin (κ*x)+B*κ*Real.cos (κ*x))
        ((-A*κ)*(Real.cos (κ*t)*κ)+(B*κ)*(-Real.sin (κ*t)*κ)) t := by
      simpa [Function.comp_def] using ((((Real.hasDerivAt_sin (κ*t)).comp t he).const_mul (-A*κ)).add
        (((Real.hasDerivAt_cos (κ*t)).comp t he).const_mul (B*κ)))
    rw [hd.deriv]
    dsimp [w]
    ring
  have hσd (t : ℝ) : HasDerivAt σ (-ell*Real.sin (ell*(t-q/2))) t := by
    have he := ((hasDerivAt_id t).sub_const (q/2)).const_mul ell
    convert (Real.hasDerivAt_cos (ell*(t-q/2))).comp t he using 1
    simp
    ring
  have hσODE (t : ℝ) (ht : t∈Icc (0:ℝ) q) : deriv (deriv σ) t+κ^2*σ t<0 := by
    rw [show deriv σ=(fun t=>-ell*Real.sin (ell*(t-q/2))) from funext (fun t=>(hσd t).deriv)]
    have he := ((hasDerivAt_id t).sub_const (q/2)).const_mul ell
    have hd : HasDerivAt (fun x=>-ell*Real.sin (ell*(x-q/2))) (-ell*(Real.cos (ell*(t-q/2))*ell)) t := by
      simpa [Function.comp_def] using (((Real.hasDerivAt_sin (ell*(t-q/2))).comp t he).const_mul (-ell))
    rw [hd.deriv]
    have hneg := mul_neg_of_neg_of_pos (sub_neg.mpr ((sq_lt_sq₀ hκ.le hell0.le).mpr hell)) (hσPos t ht)
    change _+κ^2*σ t<0
    dsimp only [σ] at *
    nlinarith only [hneg]
  have hwC : ContDiff ℝ 2 w := by unfold w; fun_prop
  have hσC : ContDiff ℝ 2 σ := by unfold σ; fun_prop
  have hwD : HasDerivAt w (B*κ) 0 := by simpa using hwd 0
  have hf := (hasDerivAt_iff_tendsto_slope_left_right.mp hwD).2
    (Ioi_mem_nhds (mul_pos hB hκ))
  refine ⟨w,?_,?_⟩
  · filter_upwards [hf,Ioo_mem_nhdsGT hq] with t ht htq
    have hn : 0<slope w 0 t := ht
    rw [slope_def_field,sub_zero] at hn
    rw [← hw0]
    exact sub_pos.mp ((div_pos_iff_of_pos_right htq.1).mp hn)
  · intro I hI hIC hSub u hu hp hv h0
    have huw : ContinuousOn u (Icc 0 q) :=
      ((viscosity_line_concave I hIC _ (sq_nonneg κ) u hu hp hv).continuousOn hI).mono hSub
    exact viscosity_line_compare_harmonic I (κ^2) u w σ hv 0 q hq hSub huw hwC hσC
      hwODE hσODE hσPos (by rw [hw0,h0]) (hwq.trans_le (hp q (hSub ⟨hq.le,le_rfl⟩)).le)

end
end Circumradius

namespace Circumradius
open Set Filter Metric
open scoped Topology BigOperators InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def axisPreimage (Ω : Set E) (x e : E) : Set ℝ := (fun t : ℝ=>x+t • e) ⁻¹' Ω

theorem axisPreimage_convex (Ω : Set E) (hΩ : Convex ℝ Ω) (x e : E) :
    Convex ℝ (axisPreimage Ω x e) := by
  intro y hy z hz a b ha hb hab
  change x+y • e∈Ω at hy
  change x+z • e∈Ω at hz
  change x+(a*y+b*z) • e∈Ω
  have hxy := hΩ hy hz ha hb hab
  convert hxy using 1
  rw [smul_add,smul_add,← add_assoc,add_right_comm (a • x),← add_smul,hab,one_smul]
  module

theorem axisPreimage_open (Ω : Set E) (hΩ : IsOpen Ω) (x e : E) :
    IsOpen (axisPreimage Ω x e) := hΩ.preimage (by fun_prop)

theorem axisPreimage_lowerSemicontinuous (Ω : Set E) (u : E→ℝ)
    (hu : LowerSemicontinuousOn u Ω) (x e : E) :
    LowerSemicontinuousOn (fun t : ℝ=>u (x+t • e)) (axisPreimage Ω x e) := by
  intro t ht r hr
  let g := fun t : ℝ=>x+t • e
  have hg : Continuous g := by unfold g; fun_prop
  have hT : Tendsto g (𝓝[axisPreimage Ω x e] t) (𝓝[Ω] (g t)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within g
      (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) self_mem_nhdsWithin
  exact hT.eventually (hu _ ht r hr)

theorem largest_hessian_super_concave
    (Ω : Set E) (hΩ : IsOpen Ω) (hConv : Convex ℝ Ω) (μ : ℝ) (hμ : 0≤μ)
    (u : E→ℝ) (hu : LowerSemicontinuousOn u Ω) (hpos : ∀ y∈Ω,0<u y)
    (hv : LargestHessianViscositySuper Ω μ u) :
    ConcaveOn ℝ Ω u := by
  rw [concaveOn_iff_pairwise_pos]
  refine ⟨hConv,?_⟩
  intro x hx y hy hne a b ha hb hab
  let L := ‖y-x‖
  have hL : 0<L := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  let e := L⁻¹ • (y-x)
  have he : ‖e‖=1 := by
    dsimp only [e]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hL.le)]
    change L⁻¹*L=1
    exact inv_mul_cancel₀ (ne_of_gt hL)
  have hxe : x+L • e=y := by
    dsimp only [e]
    rw [smul_smul,mul_inv_cancel₀ (ne_of_gt hL),one_smul,add_sub_cancel]
  let I := axisPreimage Ω x e
  let v := fun t : ℝ=>u (x+t • e)
  have hI : Convex ℝ I := axisPreimage_convex Ω hConv x e
  have hvline := largest_hessian_viscosity_restrict_axis Ω hΩ μ u hu hpos hv x e he
  have hvConc : ConcaveOn ℝ I v := viscosity_line_concave I hI μ hμ v
    (axisPreimage_lowerSemicontinuous Ω u hu x e) (fun t ht=>hpos _ ht) hvline
  have h0 : (0:ℝ)∈I := by simpa [I,axisPreimage] using hx
  have h1 : L∈I := by change x+L • e∈Ω; rwa [hxe]
  have hh := hvConc.2 h0 h1 ha.le hb.le hab
  have heq : x+(b*L) • e=a • x+b • y := by
    rw [← hxe,smul_add,← add_assoc,← add_smul,hab,one_smul,mul_smul]
  simpa [v,hxe,heq] using hh

theorem enclosingRadiusAt_homothety (K : Set E) (hK : IsCompact K) (hN : K.Nonempty)
    (z c : E) (a : ℝ) (ha : 0<a) :
    enclosingRadiusAt ((fun x=>z+a • (x-z)) '' K) (z+a • (c-z)) =
      a*enclosingRadiusAt K c := by
  let H := fun x:E=>z+a • (x-z)
  have hH : Continuous H := by unfold H; fun_prop
  have hd (x : E) : ‖H x-H c‖=a*‖x-c‖ := by
    rw [show H x-H c=a • (x-c) by unfold H; module,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
  obtain ⟨x,hx,hxR⟩ := enclosingRadiusAt_achieved K hK hN c
  obtain ⟨d,hdK,hdR⟩ := enclosingRadiusAt_achieved (H '' K) (hK.image hH) (hN.image H) (H c)
  change enclosingRadiusAt (H '' K) (H c)=_
  refine le_antisymm ?_ ?_
  · obtain ⟨v,hv,rfl⟩ := hdK
    rw [hdR,hd v]
    exact mul_le_mul_of_nonneg_left (enclosingRadiusAt_upper K hK hN c v hv) ha.le
  · rw [hxR,← hd x]
    exact enclosingRadiusAt_upper (H '' K) (hK.image hH) (hN.image H) (H c) _ ⟨x,hx,rfl⟩

theorem circumcenter_homothety (K : Set E) (hK : IsCompact K) (hN : K.Nonempty)
    (z b : E) (a : ℝ) (ha : 0<a)
    (hMin : ∀ c,enclosingRadiusAt K b≤enclosingRadiusAt K c) :
    ∀ d, enclosingRadiusAt ((fun x=>z+a • (x-z)) '' K) (z+a • (b-z)) ≤
      enclosingRadiusAt ((fun x=>z+a • (x-z)) '' K) d := by
  intro d
  let c := z+a⁻¹ • (d-z)
  have hc : z+a • (c-z)=d := by
    dsimp only [c]
    rw [add_sub_cancel_left,smul_smul,mul_inv_cancel₀ (ne_of_gt ha),one_smul,add_sub_cancel]
  rw [← hc,enclosingRadiusAt_homothety K hK hN z b a ha,enclosingRadiusAt_homothety K hK hN z c a ha]
  exact mul_le_mul_of_nonneg_left (hMin c) ha.le

theorem circumcenter_in_body (K : Set E) (hK : IsCompact K) (hN : K.Nonempty) (hC : Convex ℝ K)
    (b : E) (hMin : ∀ d,enclosingRadiusAt K b≤enclosingRadiusAt K d) : b∈K := by
  let S := circContact K b
  have hs : S⊆(fun y : E=>b+y) ⁻¹' K := by
    rintro _ ⟨x,hx,rfl⟩
    simpa using hx.1
  have hc : Convex ℝ ((fun y : E=>b+y) ⁻¹' K) := by
    intro x hx y hy a d ha hd hab
    change b+x∈K at hx
    change b+y∈K at hy
    change b+(a • x+d • y)∈K
    have hh := hC hx hy ha hd hab
    convert hh using 1
    calc
      b+(a • x+d • y)=(a+d) • b+(a • x+d • y) := by rw [hab,one_smul]
      _=_ := by module
  have hclosed : IsClosed ((fun y : E=>b+y) ⁻¹' K) := hK.isClosed.preimage (by fun_prop)
  have he := circumcenter_balanced_contacts K hK hN b hMin
  have hh := closure_minimal (convexHull_min hs hc) hclosed he
  simpa using hh

theorem supersolution_circumradius_upper_on_inner_body
    (Ω K : Set E) (hΩ : IsOpen Ω) (hConv : Convex ℝ Ω) (hK : IsCompact K)
    (hKN : K.Nonempty) (hKC : Convex ℝ K) (hInside : K⊆Ω)
    (b : E) (hMin : ∀ d,enclosingRadiusAt K b≤enclosingRadiusAt K d)
    (κ : ℝ) (hκ : 0<κ)
    (u : E→ℝ) (hu : LowerSemicontinuousOn u Ω) (hpos : ∀ x∈Ω,0<u x)
    (hv : LargestHessianViscositySuper Ω (κ^2) u) :
    κ*enclosingRadiusAt K b≤Real.pi/2 := by
  by_contra! hR
  let r := enclosingRadiusAt K b
  let S := circContact K b
  have hr : 0<r := pos_of_mul_pos_right (by linarith only [hR,Real.pi_pos]) hκ.le
  have hbK := circumcenter_in_body K hK hKN hKC b hMin
  have hbΩ := hInside hbK
  have huC := largest_hessian_super_concave Ω hΩ hConv _ (sq_nonneg κ) u hu hpos hv
  have hucont := huC.continuousOn hΩ
  have hRlo : Real.pi/(2*κ)<r := (div_lt_iff₀ (by positivity : 0<2*κ)).mpr (by nlinarith only [hR])
  have hPlo : Real.pi/(2*κ)<Real.pi/κ := by
    rw [mul_comm (2:ℝ),← div_div]
    have hp0 : 0<Real.pi/κ := div_pos Real.pi_pos hκ
    linarith only [hp0]
  obtain ⟨q,hqL,hqU⟩ := exists_between (lt_min hRlo hPlo)
  have hq : 0<q := (by positivity : 0<Real.pi/(2*κ)).trans hqL
  have hqr : q<r := hqU.trans_le (min_le_left _ _)
  have hqπ : κ*q<Real.pi := by
    have hh := (lt_div_iff₀ hκ).mp (hqU.trans_le (min_le_right _ _))
    linarith only [hh]
  have hqhalf : Real.pi/2<κ*q := by
    have hh := (div_lt_iff₀ (show 0<2*κ by positivity)).mp hqL
    nlinarith only [hh]
  obtain ⟨w,hw,H⟩ := viscosity_line_uniform_strict_initial_increase κ q (u b) hκ (hpos _ hbΩ)
    hqhalf hqπ
  obtain ⟨t,ht,htq⟩ := (hw.and (Ioo_mem_nhdsGT hq)).exists
  let F := fun z : E=>b+(t/r) • z
  let Q := {z : E | F z∈K ∧ w t≤u (F z)}
  have hF : Continuous F := by unfold F; fun_prop
  have hQS : S⊆Q := by
    rintro z ⟨x,hx,rfl⟩
    have hxn : ‖x-b‖=r := hx.2
    let e := r⁻¹ • (x-b)
    have he : ‖e‖=1 := by
      dsimp [e]
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hr.le),hxn,inv_mul_cancel₀ (ne_of_gt hr)]
    have hL (p : ℝ) (hp : p∈Icc (0:ℝ) r) : b+p • e∈K := by
      have hpr : p/r∈Icc (0:ℝ) 1 :=
        ⟨div_nonneg hp.1 hr.le,(div_le_iff₀ hr).mpr (by simpa using hp.2)⟩
      have hfx := hKC.lineMap_mem hbK hx.1 hpr
      rw [AffineMap.lineMap_apply_module] at hfx
      convert hfx using 1
      dsimp [e]
      rw [smul_smul,← div_eq_mul_inv]
      module
    have hIi : Icc (0:ℝ) q⊆axisPreimage Ω b e :=
      fun p hp=>hInside (hL p ⟨hp.1,hp.2.trans hqr.le⟩)
    have hV := largest_hessian_viscosity_restrict_axis Ω hΩ _ u hu hpos hv b e he
    have hh := H _ (axisPreimage_open Ω hΩ b e) (axisPreimage_convex Ω hConv b e) hIi
      (fun p=>u (b+p • e)) (axisPreimage_lowerSemicontinuous Ω u hu b e)
      (fun p hp=>hpos _ hp) hV (by simp) t ⟨htq.1.le,htq.2.le⟩
    change F (x-b)∈K ∧ _
    have hFt : F (x-b)=b+t • e := by simp [F,e,smul_smul,div_eq_mul_inv]
    rw [hFt]
    exact ⟨hL t ⟨htq.1.le,htq.2.le.trans hqr.le⟩,hh⟩
  have hQConv : Convex ℝ Q := by
    intro x hx y hy a d ha hd had
    have hEq : F (a • x+d • y)=a • F x+d • F y := by
      dsimp [F]
      calc
        b+(t/r) • (a • x+d • y)=(a+d) • b+(t/r) • (a • x+d • y) := by rw [had,one_smul]
        _=_ := by module
    refine ⟨by rw [hEq]; exact hKC hx.1 hy.1 ha hd had,?_⟩
    rw [hEq]
    exact (by nlinarith only
      [mul_le_mul_of_nonneg_left hx.2 ha,mul_le_mul_of_nonneg_left hy.2 hd,congrArg (fun p=>p*w t) had] :
        w t≤a*u (F x)+d*u (F y)).trans (huC.2 (hInside hx.1) (hInside hy.1) ha hd had)
  have hQclosed : IsClosed Q := by
    have hpre : IsClosed (F ⁻¹' K) := hK.isClosed.preimage hF
    have huF : ContinuousOn (u ∘ F) (F ⁻¹' K) := hucont.comp hF.continuousOn (fun x hx=>hInside hx)
    exact hpre.isClosed_le continuousOn_const huF
  have hQ0 := closure_minimal (convexHull_min hQS hQConv) hQclosed
    (circumcenter_balanced_contacts K hK hKN b hMin)
  have hh : w t≤u b := by simpa [F] using hQ0.2
  exact (not_lt_of_ge hh) ht

end
end Circumradius
#print axioms Circumradius.supersolution_circumradius_upper_on_inner_body

namespace Circumradius
open Set Filter Metric
open scoped Topology BigOperators InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem homothetic_inner_closure (Ω : Set E) (hΩ : IsOpen Ω) (hC : Convex ℝ Ω)
    (z : E) (hz : z∈Ω) (a : ℝ) (ha : 0<a) (ha₁ : a<1) :
    (fun x=>z+a • (x-z)) '' closure Ω⊆Ω := by
  rintro _ ⟨x,hx,rfl⟩
  have hp := hC.combo_interior_closure_mem_interior (by simpa [hΩ.interior_eq] using hz) hx
    (a:=1-a) (b:=a) (sub_pos.mpr ha₁) ha.le (by ring)
  apply interior_subset
  convert hp using 1
  module

theorem circumradius_upper_bound_for_actual_viscosity_supersolution [Nontrivial E]
    (Ω : Set E) (hΩ : IsOpen Ω) (hConv : Convex ℝ Ω)
    (hK : IsCompact (closure Ω)) (hN : Ω.Nonempty) (b : E)
    (hb : ∀ d,enclosingRadiusAt (closure Ω) b≤enclosingRadiusAt (closure Ω) d)
    (μ : ℝ) (u : E→ℝ) (hu : LowerSemicontinuousOn u Ω)
    (hp : ∀ x∈Ω,0<u x) (hSuper : LargestHessianViscositySuper Ω μ u) :
    μ≤(Real.pi/(2*enclosingRadiusAt (closure Ω) b))^2 := by
  by_contra! hbad
  let R := enclosingRadiusAt (closure Ω) b
  have hμ : 0<μ := (sq_nonneg _).trans_lt hbad
  let κ := Real.sqrt μ
  have hκ : 0<κ := Real.sqrt_pos.2 hμ
  have hκ2 : κ^2=μ := Real.sq_sqrt hμ.le
  obtain ⟨z,hz⟩ := hN
  have hN : (closure Ω).Nonempty := ⟨z,subset_closure hz⟩
  have hzR := enclosingRadiusAt_upper (closure Ω) hK hN b z (subset_closure hz)
  have hR0 : 0≤R := (norm_nonneg _).trans hzR
  have hR : 0<R := by
    by_contra! hr
    have hzero : R=0 := le_antisymm hr hR0
    have h0 : ∀ x∈Ω,x=b := by
      intro x hx
      have he := enclosingRadiusAt_upper (closure Ω) hK hN b x (subset_closure hx)
      rw [show enclosingRadiusAt (closure Ω) b=0 from hzero] at he
      exact sub_eq_zero.mp (norm_eq_zero.mp ((le_antisymm he (norm_nonneg _))))
    haveI : Subsingleton E := by
      refine ⟨fun x y=>?_⟩
      by_contra hne
      obtain ⟨r,hr,hrSub⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hz)
      have hxy : 0<‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      let α := r/(2*‖x-y‖)
      have hα : 0<α := by dsimp [α]; positivity
      have hxΩ : z+α • (x-y)∈Ω := by
        apply hrSub
        rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hα]
        have hv : α*‖x-y‖=r/2 := by
          dsimp [α]
          field_simp [ne_of_gt hxy]
        rw [hv]
        linarith only [hr]
      have he : z+α • (x-y)=z := (h0 _ hxΩ).trans (h0 _ hz).symm
      have he' : α • (x-y)=0 := by
        have he' := congrArg (fun v=>v-z) he
        simpa using he'
      exact hne (sub_eq_zero.mp ((smul_eq_zero.mp he').resolve_left (ne_of_gt hα)))
    obtain ⟨x,y,hxy⟩ := exists_pair_ne E
    exact hxy (Subsingleton.elim x y)
  have hq : Real.pi/(2*R)<κ := by
    apply (sq_lt_sq₀ (by positivity) hκ.le).mp
    rwa [hκ2]
  have hcap : Real.pi/2<κ*R := by
    have he := (div_lt_iff₀ (show 0<2*R by positivity)).mp hq
    nlinarith only [he]
  let θ := Real.pi/(2*(κ*R))
  have hθ : 0<θ := by dsimp [θ]; positivity
  have hθ1 : θ<1 := (div_lt_iff₀ (show 0<2*(κ*R) by positivity)).mpr (by nlinarith only [hcap])
  let a := (θ+1)/2
  have ha : 0<a := by dsimp [a]; positivity
  have ha₁ : a<1 := by dsimp [a]; linarith only [hθ1]
  have hθa : θ<a := by dsimp [a]; linarith only [hθ1]
  have hbig : Real.pi/2<κ*(a*R) := by
    have he := (div_lt_iff₀ (show 0<2*(κ*R) by positivity)).mp hθa
    nlinarith only [he]
  let F := fun x : E=>z+a • (x-z)
  have hF : Continuous F := by unfold F; fun_prop
  let K := F '' closure Ω
  let b' := F b
  have hKC : Convex ℝ K := by
    intro x hx y hy α β hα hβ hsum
    obtain ⟨x,hx,rfl⟩ := hx
    obtain ⟨y,hy,rfl⟩ := hy
    refine ⟨α • x+β • y,hConv.closure hx hy hα hβ hsum,?_⟩
    calc
      F (α • x+β • y)=(α+β) • z+a • (α • x+β • y-(α+β) • z) := by
        dsimp [F]; rw [hsum,one_smul]
      _=_ := by dsimp [F]; module
  have hMin := circumcenter_homothety (closure Ω) hK hN z b a ha hb
  have hUp := supersolution_circumradius_upper_on_inner_body Ω K hΩ hConv (hK.image hF)
    (hN.image F) hKC (homothetic_inner_closure Ω hΩ hConv z hz a ha ha₁) b' hMin κ hκ
    u hu hp (hκ2.symm ▸ hSuper)
  change κ*enclosingRadiusAt ((fun x=>z+a • (x-z)) '' closure Ω) (z+a • (b-z))≤Real.pi/2 at hUp
  rw [enclosingRadiusAt_homothety _ hK hN z b a ha] at hUp
  exact (not_lt_of_ge hUp) hbig

end
end Circumradius
#print axioms Circumradius.circumradius_upper_bound_for_actual_viscosity_supersolution

namespace Circumradius
open Set Filter Metric
open scoped Topology BigOperators InnerProductSpace
noncomputable section

theorem local_min_second_derivative_nonnegative {g : ℝ→ℝ} {x : ℝ}
    (hmin : IsLocalMin g x) (hC : ContDiffAt ℝ 2 g x) :
    0≤deriv (deriv g) x := by
  by_contra! hneg
  obtain ⟨s,hs,hcs⟩ := hC.contDiffOn (m:=2) le_rfl (by simp)
  obtain ⟨r,hr,hrsub⟩ := Metric.mem_nhds_iff.mp hs
  have hc0 : ContDiffOn ℝ 2 g (ball x r) := hcs.mono hrsub
  have hc1 := hc0.deriv_of_isOpen (m:=1) isOpen_ball (by norm_num)
  have hc2 := hc1.deriv_of_isOpen (m:=0) isOpen_ball (by norm_num)
  have hd2 : ContinuousAt (deriv (deriv g)) x :=
    hc2.continuousOn.continuousAt (ball_mem_nhds x hr)
  have hne : {y | deriv (deriv g) y<0}∈𝓝 x := hd2 (Iio_mem_nhds hneg)
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ball_mem_nhds x hr) (inter_mem hne hmin))
  let y := x+δ/2
  have hxy : x<y := by dsimp [y]; linarith only [hδ]
  let D := Icc x y
  have hD : D⊆ball x δ := by
    intro z hz
    have hzx : x≤z := hz.1
    have hzy : z≤y := hz.2
    rw [mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hzx)]
    dsimp [y] at hzy
    linarith only [hzy,hδ]
  have hDam : D⊆ball x r := fun z hz=>(hsub (hD hz)).1
  have hanti₁ : StrictAntiOn (deriv g) D :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) (hc1.continuousOn.mono hDam)
      (fun z hz=>(hsub (hD (interior_subset hz))).2.1)
  have hanti : StrictAntiOn g D := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (hc0.continuousOn.mono hDam)
    intro z hz
    have hz' : z∈Ioo x y := by simpa [D,interior_Icc] using hz
    have hh := hanti₁ (show x∈D from ⟨le_rfl,hxy.le⟩) (interior_subset hz) hz'.1
    rwa [hmin.deriv_eq_zero] at hh
  have hy : y∈D := ⟨hxy.le,le_rfl⟩
  have hh := hanti (show x∈D from ⟨le_rfl,hxy.le⟩) hy hxy
  exact (not_lt_of_ge (hsub (hD hy)).2.2) hh

theorem lower_test_second_derivative_le {u φ : ℝ→ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 2 u t) (hφ : ContDiffAt ℝ 2 φ t) (h : LowerTestAt u φ t) :
    deriv (deriv φ) t≤deriv (deriv u) t := by
  let V := fun x=>u x-φ x
  have hV : IsLocalMin V t := by
    have hv : V t=0 := by simp [V,h.1]
    filter_upwards [h.2] with x hx
    change V t≤V x
    rw [hv]
    exact sub_nonneg.mpr hx
  have hd := local_min_second_derivative_nonnegative hV (hu.sub hφ)
  obtain ⟨U,hU,hUu⟩ := hu.contDiffOn (m:=2) le_rfl (by simp)
  obtain ⟨W,hW,hWφ⟩ := hφ.contDiffOn (m:=2) le_rfl (by simp)
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hU hW)
  have huc : ContDiffOn ℝ 2 u (ball t r) := hUu.mono (fun x hx=>(hsub hx).1)
  have hφc : ContDiffOn ℝ 2 φ (ball t r) := hWφ.mono (fun x hx=>(hsub hx).2)
  have he : deriv V=ᶠ[𝓝 t] (fun x=>deriv u x-deriv φ x) := by
    filter_upwards [ball_mem_nhds t hr] with x hx
    have hu' := ((huc.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by norm_num)).hasDerivAt
    have hφ' := ((hφc.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by norm_num)).hasDerivAt
    exact (hu'.sub hφ').deriv
  have hdu := (((huc.deriv_of_isOpen (m:=1) isOpen_ball (by norm_num)).contDiffAt
    (ball_mem_nhds t hr)).differentiableAt (by norm_num)).hasDerivAt
  have hdφ := (((hφc.deriv_of_isOpen (m:=1) isOpen_ball (by norm_num)).contDiffAt
    (ball_mem_nhds t hr)).differentiableAt (by norm_num)).hasDerivAt
  have hD : HasDerivAt (fun x=>deriv u x-deriv φ x)
      (deriv (deriv u) t-deriv (deriv φ) t) t := hdu.sub hdφ
  rw [he.deriv_eq,hD.deriv] at hd
  linarith only [hd]

theorem trig_t_mul_cos_le_sin (t : ℝ) (ht : t∈Icc (0:ℝ) (Real.pi/2)) :
    t*Real.cos t≤Real.sin t := by
  let f := fun s : ℝ=>Real.sin s-s*Real.cos s
  have hdf (s : ℝ) : HasDerivAt f (s*Real.sin s) s := by
    convert (Real.hasDerivAt_sin s).sub ((hasDerivAt_id s).mul (Real.hasDerivAt_cos s)) using 1
    simp <;> ring
  have hc : Continuous f := by unfold f; fun_prop
  have hm : MonotoneOn f (Icc 0 (Real.pi/2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc.continuousOn
      (fun s hs=>(hdf s).differentiableAt.differentiableWithinAt) (fun s hs=>by
      rw [(hdf s).deriv]
      have hs' : s∈Icc (0:ℝ) (Real.pi/2) := interior_subset hs
      exact mul_nonneg hs'.1 (Real.sin_nonneg_of_nonneg_of_le_pi hs'.1
        (hs'.2.trans (by linarith [Real.pi_pos]))))
  have h := hm ⟨le_rfl,by positivity⟩ ht ht.1
  dsimp [f] at h
  simpa using sub_nonneg.mp (by simpa using h : 0≤Real.sin t-t*Real.cos t)

end
end Circumradius

namespace Circumradius
open Set Filter Metric
open scoped Topology BigOperators InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def radialCosine (k : ℝ) (b : E) (x : E) : ℝ := Real.cos (k*‖x-b‖)

theorem norm_axis_hasDerivAt (v e : E) (t : ℝ) (hnt : v+t • e≠0) :
    HasDerivAt (fun s : ℝ=>‖v+s • e‖) (⟪v+t • e,e⟫_ℝ/‖v+t • e‖) t := by
  have hF : HasDerivAt (fun s : ℝ=>v+s • e) e t := by
    simpa using ((hasDerivAt_id t).smul_const e).const_add v
  have hSq := hF.norm_sq
  have hR : 0<‖v+t • e‖ := norm_pos_iff.mpr hnt
  have hS := (Real.hasDerivAt_sqrt (ne_of_gt (sq_pos_of_pos hR))).comp t hSq
  convert hS using 1
  · funext s
    simp [Function.comp_def,Real.sqrt_sq (norm_nonneg _)]
  · rw [Real.sqrt_sq hR.le]
    field_simp [ne_of_gt hR]
    <;> ring

theorem norm_axis_inner (v e : E) (he : ‖e‖=1) (t : ℝ) :
    ⟪v+t • e,e⟫_ℝ=⟪v,e⟫_ℝ+t := by
  rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,he]
  ring

theorem radial_cosine_axis_upper_second
    (k : ℝ) (hk : 0<k) (v e : E) (he : ‖e‖=1) (hRange : k*‖v‖≤Real.pi/2) :
    let g := fun t : ℝ=>Real.cos (k*‖v+t • e‖)
    ContDiffAt ℝ 2 g 0 ∧ deriv (deriv g) 0 +k^2*g 0≤0 := by
  dsimp only
  by_cases hva : v=0
  · subst v
    have heq : (fun t : ℝ=>Real.cos (k*‖(0:E)+t • e‖))=fun t=>Real.cos (k*t) := by
      funext t
      rw [zero_add,norm_smul,Real.norm_eq_abs,he,mul_one,
        show k*|t|=|k*t| by rw [abs_mul,abs_of_pos hk],Real.cos_abs]
    rw [heq]
    refine ⟨by fun_prop,?_⟩
    have hd (t : ℝ) : HasDerivAt (fun s=>Real.cos (k*s)) (-k*Real.sin (k*t)) t := by
      have hh := (Real.hasDerivAt_cos (k*t)).comp t ((hasDerivAt_id t).const_mul k)
      convert hh using 1
      simp
      ring
    rw [show deriv (fun t : ℝ=>Real.cos (k*t))=(fun t=>-k*Real.sin (k*t)) from funext (fun t=>(hd t).deriv)]
    have hs : HasDerivAt (fun t : ℝ=>-k*Real.sin (k*t)) (-k^2) 0 := by
      have hh := ((Real.hasDerivAt_sin (k*0)).comp 0 ((hasDerivAt_id (0:ℝ)).const_mul k)).const_mul (-k)
      convert hh using 1
      simp
      ring
    rw [hs.deriv]
    simp
  · let R := fun t : ℝ=>‖v+t • e‖
    let r := ‖v‖
    let A := ⟪v,e⟫_ℝ
    have hr : 0<r := norm_pos_iff.mpr hva
    have hA : |A|≤r := by simpa [A,r,he] using abs_real_inner_le_norm v e
    have hR0 : R 0=r := by simp [R,r]
    have hCont : Continuous R := by unfold R; fun_prop
    have hRPos : ∀ᶠ t in 𝓝 (0:ℝ),0<R t :=
      hCont.continuousAt (Ioi_mem_nhds (by simpa [hR0] using hr))
    have hV0 : v+(0:ℝ) • e≠0 := by simpa using hva
    have hRC : ContDiffAt ℝ 2 R 0 := by
      unfold R
      have hvC : ContDiffAt ℝ 2 (fun t : ℝ=>v+t • e) 0 := by fun_prop
      exact (contDiffAt_norm ℝ (n:=2) hV0).comp 0 hvC
    have hC : ContDiffAt ℝ 2 (fun t : ℝ=>Real.cos (k*R t)) 0 := by fun_prop
    refine ⟨hC,?_⟩
    have hd : (deriv (fun t : ℝ=>Real.cos (k*R t))) =ᶠ[𝓝 0]
        fun t=> (-k*Real.sin (k*R t))*((A+t)/R t) := by
      filter_upwards [hRPos] with t ht
      have hne : v+t • e≠0 := norm_ne_zero_iff.mp (ne_of_gt ht)
      have hdR := norm_axis_hasDerivAt v e t hne
      rw [norm_axis_inner v e he] at hdR
      have h := (Real.hasDerivAt_cos (k*R t)).comp t (hdR.const_mul k)
      convert h.deriv using 1
      ring
    change deriv (deriv (fun t : ℝ=>Real.cos (k*R t))) 0+k^2*Real.cos (k*R 0)≤0
    rw [hd.deriv_eq]
    have hDr : HasDerivAt R (A/r) 0 := by
      have h := norm_axis_hasDerivAt v e 0 hV0
      simpa [R,A,r] using h
    have hDkr : HasDerivAt (fun t=>k*R t) (k*(A/r)) 0 := hDr.const_mul k
    have hS : HasDerivAt (fun t=>-k*Real.sin (k*R t)) (-k*(Real.cos (k*r)*(k*(A/r)))) 0 := by
      simpa [Function.comp_def,hR0] using (((Real.hasDerivAt_sin (k*R 0)).comp 0 hDkr).const_mul (-k))
    have hQ : HasDerivAt (fun t=>(A+t)/R t) ((r-A*(A/r))/r^2) 0 := by
      have h := (((hasDerivAt_id (0:ℝ)).const_add A).div hDr (by simpa [hR0] using ne_of_gt hr))
      simpa [hR0] using h
    have hP : HasDerivAt (fun t=>-k*Real.sin (k*R t)*((A+t)/R t))
        ((-k*(Real.cos (k*r)*(k*(A/r))))*((A+0)/R 0)+
          (-k*Real.sin (k*R 0))*((r-A*(A/r))/r^2)) 0 := hS.mul hQ
    rw [hP.deriv,hR0,add_zero]
    have hcoef : 0≤1-(A/r)^2 := by
      have h1 : |A/r|≤1 := by rwa [abs_div,abs_of_pos hr,div_le_one₀ hr]
      have h2 := (sq_le_sq₀ (abs_nonneg (A/r)) zero_le_one).mpr h1
      simpa [sq_abs] using sub_nonneg.mpr h2
    have htr := trig_t_mul_cos_le_sin (k*r) ⟨mul_nonneg hk.le hr.le,hRange⟩
    have htr' : k^2*Real.cos (k*r)≤k/r*Real.sin (k*r) := by
      calc
        _ = (k/r)*(k*r*Real.cos (k*r)) := by field_simp [ne_of_gt hr] <;> ring
        _ ≤ _ := mul_le_mul_of_nonneg_left htr (div_nonneg hk.le hr.le)
    have hineq := mul_le_mul_of_nonneg_right htr' hcoef
    have hEq :
        -k*(Real.cos (k*r)*(k*(A/r)))*(A/r)+
            (-k*Real.sin (k*r))*((r-A*(A/r))/r^2)+k^2*Real.cos (k*r) =
          (k^2*Real.cos (k*r)-k/r*Real.sin (k*r))*(1-(A/r)^2) := by
      field_simp [ne_of_gt hr] <;> ring
    rw [hEq]
    nlinarith only [hineq]

theorem radial_cosine_actual_viscosity_supersolution
    (Ω : Set E) (R : ℝ) (hR : 0<R) (b : E) (hIn : ∀ x∈Ω,‖x-b‖<R) :
    let k := Real.pi/(2*R)
    LowerSemicontinuousOn (radialCosine k b) Ω ∧
    (∀ x∈Ω,0<radialCosine k b x) ∧
    LargestHessianViscositySuper Ω (k^2) (radialCosine k b) := by
  dsimp only
  let k := Real.pi/(2*R)
  have hk : 0<k := by dsimp [k]; positivity
  have hkr : k*R=Real.pi/2 := by dsimp [k]; field_simp [ne_of_gt hR]
  have hin (x : E) (hx : x∈Ω) : k*‖x-b‖<Real.pi/2 := by
    rw [← hkr]
    exact mul_lt_mul_of_pos_left (hIn x hx) hk
  have hc : Continuous (radialCosine k b) := by unfold radialCosine; fun_prop
  refine ⟨hc.lowerSemicontinuous.lowerSemicontinuousOn Ω,?_,?_⟩
  · intro x hx
    apply Real.cos_pos_of_mem_Ioo
    exact ⟨(by linarith only [Real.pi_pos] : -(Real.pi/2)<0).trans_le (by positivity),hin x hx⟩
  · intro x hx φ hφ hTouch e he
    let g := fun t : ℝ=>radialCosine k b (x+t • e)
    let ψ := fun t : ℝ=>φ (x+t • e)
    have hgEq : g=(fun t : ℝ=>Real.cos (k*‖(x-b)+t • e‖)) := by
      funext t
      unfold g radialCosine
      congr 2
      abel
    obtain ⟨hgC,hgD⟩ := radial_cosine_axis_upper_second k hk (x-b) e he (hin x hx).le
    rw [← hgEq] at hgC hgD
    have hψC : ContDiffAt ℝ 2 ψ 0 := by
      have hφ' : ContDiffAt ℝ 2 φ (x+(0:ℝ) • e) := by simpa using hφ
      exact hφ'.comp 0 (by fun_prop)
    have htest : LowerTestAt g ψ 0 := by
      refine ⟨by simpa [ψ,g] using hTouch.1,?_⟩
      have hcon : Tendsto (fun t : ℝ=>x+t • e) (𝓝 0) (𝓝 x) := by
        have hc : Continuous (fun t : ℝ=>x+t • e) := by fun_prop
        simpa using hc.continuousAt (x:=(0:ℝ)).tendsto
      exact hcon.eventually hTouch.2
    have he' := lower_test_second_derivative_le hgC hψC htest
    have hg0 : g 0=radialCosine k b x := by simp [g]
    change deriv (deriv ψ) 0+k^2*radialCosine k b x≤0
    rw [hg0] at hgD
    linarith only [he',hgD]

end
end Circumradius

#print axioms Circumradius.radial_cosine_actual_viscosity_supersolution

namespace Circumradius
open Set Filter Metric
open scoped Topology BigOperators InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]

theorem positive_circumradius (Ω : Set E) (hΩ : IsOpen Ω)
    (hK : IsCompact (closure Ω)) (hN : Ω.Nonempty) (b : E) :
    0<enclosingRadiusAt (closure Ω) b := by
  obtain ⟨x,hx⟩ := hN
  have hN : (closure Ω).Nonempty := ⟨x,subset_closure hx⟩
  by_cases hxb : x=b
  · let x := b
    have hb : b∈Ω := hxb ▸ hx
    obtain ⟨r,hr,hSub⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hb)
    obtain ⟨v,hv⟩ := exists_ne (0:E)
    let d := r/(2*‖v‖)
    have hnv := norm_pos_iff.mpr hv
    have hd : 0<d := div_pos hr (by positivity)
    have hDis : ‖(b+d • v)-b‖=r/2 := by
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hd]
      dsimp [d]
      field_simp [ne_of_gt hnv]
    have he : b+d • v∈Ω := hSub (by
      rw [mem_ball,dist_eq_norm,hDis]
      linarith only [hr])
    have hbound := enclosingRadiusAt_upper (closure Ω) hK hN b _ (subset_closure he)
    rw [hDis] at hbound
    linarith only [hbound,hr]
  · exact (norm_pos_iff.mpr (sub_ne_zero.mpr hxb)).trans_le
      (enclosingRadiusAt_upper (closure Ω) hK hN b _ (subset_closure hx))

theorem open_body_strict_circumradius
    (Ω : Set E) (hΩ : IsOpen Ω) (hK : IsCompact (closure Ω)) (hN : Ω.Nonempty) (b : E) :
    ∀ x∈Ω, ‖x-b‖<enclosingRadiusAt (closure Ω) b := by
  intro x hx
  let R := enclosingRadiusAt (closure Ω) b
  have hR : 0<R := positive_circumradius Ω hΩ hK hN b
  have hNC : (closure Ω).Nonempty := hN.mono subset_closure
  have hr := enclosingRadiusAt_upper (closure Ω) hK hNC b x (subset_closure hx)
  change ‖x-b‖≤R at hr
  by_contra! hbad
  have heq : ‖x-b‖=R := le_antisymm hr hbad
  obtain ⟨δ,hδ,H⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hx)
  let a := δ/(2*R)
  have ha : 0<a := by dsimp [a]; positivity
  have hd : ‖(x+a • (x-b))-x‖=δ/2 := by
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ha,heq]
    dsimp [a]
    field_simp [ne_of_gt hR]
  have hy : x+a • (x-b)∈Ω := H (by
    rw [mem_ball,dist_eq_norm,hd]
    linarith only [hδ])
  have hBound := enclosingRadiusAt_upper (closure Ω) hK hNC b _ (subset_closure hy)
  rw [show x+a • (x-b)-b=(1+a) • (x-b) by module,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by positivity),heq] at hBound
  change (1+a)*R≤R at hBound
  nlinarith only [hBound,mul_pos ha hR]

def admissibleLargestHessianParameters (Ω : Set E) : Set ℝ :=
  {μ | ∃ u : E→ℝ, LowerSemicontinuousOn u Ω ∧ (∀ x∈Ω,0<u x) ∧
    LargestHessianViscositySuper Ω μ u}

/-- The exact generalized positive-supersolution principal eigenvalue, without
a boundary condition. Unbounded ambient domain and the zero-dimensional case
are outside this statement. -/
theorem largest_hessian_principal_eigenvalue_eq_circumradius
    (Ω : Set E) (hΩ : IsOpen Ω) (hConv : Convex ℝ Ω) (hB : Bornology.IsBounded Ω)
    (hN : Ω.Nonempty) :
    ∃ b : E, (∀ c : E,enclosingRadiusAt (closure Ω) b≤enclosingRadiusAt (closure Ω) c) ∧
      sSup (admissibleLargestHessianParameters Ω) =
        (Real.pi/(2*enclosingRadiusAt (closure Ω) b))^2 := by
  have hK : IsCompact (closure Ω) := hB.isCompact_closure
  obtain ⟨b,hMin⟩ := exists_circumcenter (closure Ω) hK (hN.mono subset_closure)
  let R := enclosingRadiusAt (closure Ω) b
  let k := Real.pi/(2*R)
  have hR : 0<R := positive_circumradius Ω hΩ hK hN b
  have hInside : ∀ x∈Ω,‖x-b‖<R := open_body_strict_circumradius Ω hΩ hK hN b
  have hk : k^2∈admissibleLargestHessianParameters Ω :=
    ⟨radialCosine k b,radial_cosine_actual_viscosity_supersolution Ω R hR b hInside⟩
  have hUp : ∀ μ∈admissibleLargestHessianParameters Ω, μ≤k^2 := by
    rintro μ ⟨u,hu,hp,hSuper⟩
    exact circumradius_upper_bound_for_actual_viscosity_supersolution Ω hΩ hConv hK hN b hMin μ u hu hp hSuper
  refine ⟨b,hMin,le_antisymm (csSup_le ⟨k^2,hk⟩ hUp) ?_⟩
  exact le_csSup ⟨k^2,hUp⟩ hk

end
end Circumradius

#print axioms Circumradius.largest_hessian_principal_eigenvalue_eq_circumradius

namespace Circumradius
open Set Filter Metric
open scoped Topology BigOperators InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]

def actualSecondFrechetRayleigh (φ : E→ℝ) (x e : E) : ℝ :=
  fderiv ℝ (fderiv ℝ φ) x e e

theorem actual_rayleigh_matches_directional_derivative
    (φ : E→ℝ) (x e : E) (hφ : ContDiffAt ℝ 2 φ x) :
    deriv (deriv (fun t : ℝ=>φ (x+t • e))) 0=actualSecondFrechetRayleigh φ x e := by
  obtain ⟨U,hU,hC⟩ := hφ.contDiffOn (m:=2) le_rfl (by simp)
  obtain ⟨r,hr,hrSub⟩ := Metric.mem_nhds_iff.mp hU
  let γ := fun t : ℝ=>x+t • e
  have hγ0 : γ 0=x := by simp [γ]
  have hγd (t : ℝ) : HasDerivAt γ e t := by simpa [γ] using ((hasDerivAt_id t).smul_const e).const_add x
  have hγ : Continuous γ := by dsimp [γ]; fun_prop
  have hγU : γ ⁻¹' ball x r∈𝓝 0 := hγ.continuousAt (by simpa [hγ0] using ball_mem_nhds x hr)
  have heq : deriv (fun t : ℝ=>φ (γ t)) =ᶠ[𝓝 0] (fun t=>fderiv ℝ φ (γ t) e) := by
    filter_upwards [hγU] with t ht
    have hf := ((hC.mono hrSub).contDiffAt (isOpen_ball.mem_nhds ht)).differentiableAt (by norm_num)
    exact (hf.hasFDerivAt.comp_hasDerivAt t (hγd t)).deriv
  change deriv (deriv (fun t : ℝ=>φ (γ t))) 0=_
  rw [heq.deriv_eq]
  have hDf : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have hd : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) x) (γ 0) := by
    simpa [hγ0] using hDf.hasFDerivAt
  let L := ContinuousLinearMap.apply ℝ ℝ e
  have hc := L.hasFDerivAt.comp_hasDerivAt 0 (hd.comp_hasDerivAt 0 (hγd 0))
  exact hc.deriv

def largestHessianRayleighValue (φ : E→ℝ) (x : E) : ℝ :=
  sSup ((actualSecondFrechetRayleigh φ x) '' sphere (0:E) 1)

theorem largest_hessian_variational_value_attained (φ : E→ℝ) (x : E) :
    ∃ e : E, ‖e‖=1 ∧
      largestHessianRayleighValue φ x=actualSecondFrechetRayleigh φ x e := by
  let S := sphere (0:E) 1
  have hS : IsCompact S := isCompact_sphere _ _
  have hN : S.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  have hf : Continuous (actualSecondFrechetRayleigh φ x) := by
    unfold actualSecondFrechetRayleigh
    exact ((fderiv ℝ (fderiv ℝ φ) x).continuous).clm_apply continuous_id
  obtain ⟨e,he,hmax⟩ := hS.exists_isMaxOn hN hf.continuousOn
  refine ⟨e,by simpa [S,mem_sphere,dist_eq_norm] using he,?_⟩
  have hb := (hS.image hf).bddAbove
  exact le_antisymm (csSup_le (hN.image _) (by
    rintro _ ⟨v,hv,rfl⟩; exact hmax hv)) (le_csSup hb ⟨e,he,rfl⟩)

theorem largest_hessian_condition_rayleigh_equivalent (Ω : Set E) (μ : ℝ) (u : E→ℝ) :
    LargestHessianViscositySuper Ω μ u ↔
      ∀ x∈Ω,∀ φ : E→ℝ, ContDiffAt ℝ 2 φ x → LowerTestAtH u φ x →
        -largestHessianRayleighValue φ x≥μ*u x := by
  constructor
  · intro H x hx φ hc ht
    obtain ⟨e,he,hmax⟩ := largest_hessian_variational_value_attained φ x
    have h := H x hx φ hc ht e he
    rw [actual_rayleigh_matches_directional_derivative φ x e hc] at h
    rw [hmax]
    linarith only [h]
  · intro H x hx φ hc ht e he
    have h := H x hx φ hc ht
    rw [actual_rayleigh_matches_directional_derivative φ x e hc]
    have hf : Continuous (actualSecondFrechetRayleigh φ x) := by
      unfold actualSecondFrechetRayleigh
      exact ((fderiv ℝ (fderiv ℝ φ) x).continuous).clm_apply continuous_id
    have hb := ((isCompact_sphere (0:E) 1).image hf).bddAbove
    have hB : actualSecondFrechetRayleigh φ x e≤largestHessianRayleighValue φ x :=
      le_csSup hb ⟨e,by simpa [mem_sphere,dist_eq_norm] using he,rfl⟩
    linarith only [h,hB]

end
end Circumradius

#print axioms Circumradius.largest_hessian_condition_rayleigh_equivalent
