import ASEPGenericFiniteMonotoneThreshold
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
theorem asepFiniteInteriorKnotRadius (S:Finset ℝ)(hS:∀a∈S,0<a∧a<1):
    ∃R:ℝ,0<R∧(∀a∈S,R≤a∧a≤1-R)∧(∀a∈S,∀b∈S,a≠b→R≤|a-b|):=by
  let T:Finset ℝ:=insert 1 (S∪S.image (fun a=>1-a)∪((S.product S).filter fun p=>p.1≠p.2).image (fun p=>|p.1-p.2|))
  have hT:T.Nonempty:=⟨1,Finset.mem_insert_self _ _⟩
  have hpos:∀a∈T,0<a:=by
    intro a ha
    simp only [T,Finset.mem_insert,Finset.mem_union,Finset.mem_image,Finset.mem_filter,Finset.mem_product] at ha
    rcases ha with rfl|((ha|⟨b,hb,rfl⟩)|⟨⟨u,v⟩,⟨hUV,hne⟩,rfl⟩)
    · norm_num
    · exact (hS a ha).1
    · linarith [(hS b hb).2]
    · exact abs_pos.mpr (sub_ne_zero.mpr hne)
  let R:=T.min' hT
  have hr:0<R:=hpos R (Finset.min'_mem _ _)
  have hmin(a:ℝ)(ha:a∈T):R≤a:=Finset.min'_le T a ha
  refine ⟨R,hr,?_,?_⟩
  · intro a ha
    have H:R≤1-a:=hmin _ (by simp [T,Finset.mem_image_of_mem _ ha])
    exact ⟨hmin _ (by simp [T,ha]),by linarith⟩
  · intro a ha b hb hne
    exact hmin _ (by
      apply Finset.mem_insert_of_mem
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨(a,b),by simp [ha,hb,hne],rfl⟩)
def asepDyadicCeilReal (n:ℕ)(a:ℝ):ℝ:=(⌈(2:ℝ)^n*a⌉₊:ℝ)/(2:ℝ)^n
theorem asepDyadicCeilShift (n:ℕ)(a:ℝ)(ha:0≤a):
    0≤asepDyadicCeilReal n a-a ∧ asepDyadicCeilReal n a-a≤((2:ℝ)^n)⁻¹:=by
  have H:(0:ℝ)≤(2:ℝ)^n*a:=mul_nonneg (by positivity) ha
  have h:=Nat.le_ceil ((2:ℝ)^n*a)
  have h':=(Nat.ceil_lt_add_one H).le
  unfold asepDyadicCeilReal
  constructor
  · apply sub_nonneg.mpr
    exact (le_div_iff₀ (by positivity)).2 (by linarith)
  · rw [sub_le_iff_le_add,inv_eq_one_div,show 1/(2:ℝ)^n+a=(a*(2:ℝ)^n+1)/(2:ℝ)^n by field_simp;ring]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
theorem asepDyadicCeilFloorCharacter (n:ℕ)(a:ℝ)(t:ASEPBrownianInterval):
    a≤(asepDyadicFloorNode n t).val↔asepDyadicCeilReal n a≤t.val:=by
  have H:(0:ℝ)<(2:ℝ)^n:=by positivity
  change a≤(asepDyadicFloorIndex n t:ℝ)/(2:ℝ)^n↔(⌈(2:ℝ)^n*a⌉₊:ℝ)/(2:ℝ)^n≤t.val
  rw [le_div_iff₀ H,div_le_iff₀ H]
  unfold asepDyadicFloorIndex
  rw [mul_comm a,←Nat.ceil_le,mul_comm t.val]
  constructor
  · intro h
    exact (by exact_mod_cast h : (⌈(2:ℝ)^n*a⌉₊:ℝ)≤(⌊(2:ℝ)^n*t.val⌋₊:ℝ)).trans (Nat.floor_le (mul_nonneg H.le t.property.1))
  · exact Nat.le_floor
theorem asepDyadicCeilEndpoints (n:ℕ):asepDyadicCeilReal n 0=0∧asepDyadicCeilReal n 1=1:=by
  constructor
  · simp [asepDyadicCeilReal]
  · unfold asepDyadicCeilReal
    rw [mul_one,show (2:ℝ)^n=((2^n:ℕ):ℝ) by push_cast;norm_num, Nat.ceil_natCast]
    exact div_self (by positivity)
theorem asepFiniteInteriorDyadicWarp (S:Finset ℝ)(hS:∀a∈S,0<a∧a<1):
    ∀ᶠn:ℕ in atTop,∃l:ASEPJ1TimeChange,(∀t:ASEPBrownianInterval,|(l t:ℝ)-(t:ℝ)|≤(S.card:ℝ)*((2:ℝ)^n)⁻¹)∧
      (∀a:ASEPBrownianInterval,a.val∈S→(l a:ℝ)=asepDyadicCeilReal n a.val):=by
  obtain ⟨R,hR,hinter,hsep⟩:=asepFiniteInteriorKnotRadius S hS
  have H:Tendsto (fun n:ℕ=>((2:ℝ)^n)⁻¹) atTop (𝓝 0):=by simp_rw [←inv_pow];exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have H':Tendsto (fun n:ℕ=>(S.card:ℝ)*((2:ℝ)^n)⁻¹/R) atTop (𝓝 0):=by simpa using ((H.const_mul (S.card:ℝ)).div_const R)
  filter_upwards [H'.eventually (gt_mem_nhds (by norm_num: (0:ℝ)<1))] with n hn
  let δ:=fun a:ℝ=>asepDyadicCeilReal n a-a
  have hd(a:ℝ)(ha:a∈S):|δ a|≤((2:ℝ)^n)⁻¹:=by
    rw [abs_of_nonneg (asepDyadicCeilShift n a (hS a ha).1.le).1]
    exact (asepDyadicCeilShift n a (hS a ha).1.le).2
  obtain ⟨l,hl,hl'⟩:=asepJ1KnotWarpIso S δ R (((2:ℝ)^n)⁻¹) hR (by positivity) hd hn hinter hsep
  exact ⟨l,hl,fun a ha=>by rw [hl' a ha];unfold δ;ring⟩
#print axioms asepFiniteInteriorKnotRadius
#print axioms asepDyadicCeilShift
#print axioms asepDyadicCeilFloorCharacter
#print axioms asepDyadicCeilEndpoints
#print axioms asepFiniteInteriorDyadicWarp
end
end ASEPTwoPin
