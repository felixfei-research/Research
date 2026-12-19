import WannierSparseCut
open Set Filter
open scoped Topology BigOperators
noncomputable section
namespace WannierSparseCut

def cubePoint (b : Site) {L : ℕ} (v : Fin 3 → Fin L) : Site :=
  fun i => b i + (v i).val

lemma cubePoint_inj (b : Site) (L : ℕ) : Function.Injective (cubePoint (L:=L) b) := by
  intro x y h
  funext i
  apply Fin.ext
  have he := congrFun h i
  dsimp [cubePoint] at he
  omega

lemma range_cubePoint (b : Site) (L : ℕ) :
    Set.range (cubePoint (L:=L) b) = cube b L := by
  ext x
  constructor
  · rintro ⟨v,rfl⟩ i
    dsimp [cubePoint]
    have hi := (v i).isLt
    omega
  · intro hx
    let v : Fin 3 → Fin L := fun i =>
      ⟨(x i - b i).toNat,by
        have hh := hx i
        omega⟩
    refine ⟨v,?_⟩
    funext i
    dsimp [v,cubePoint]
    have hh := hx i
    omega

def cubeMean (b : Site) (L : ℕ) (f : Site → ℝ) : ℝ :=
  (∑ v : Fin 3 → Fin L, f (cubePoint b v)) / (L:ℝ)^3

lemma cubeMean_const (b : Site) {L : ℕ} (hL : 0<L) (a : ℝ) :
    cubeMean b L (fun _ => a) = a := by
  unfold cubeMean
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
  have hn : (L:ℝ)^3 ≠ 0 := by positivity
  field_simp

lemma cubeMean_add (b : Site) (L : ℕ) (f g : Site → ℝ) :
    cubeMean b L (fun x => f x+g x) = cubeMean b L f + cubeMean b L g := by
  simp [cubeMean,Finset.sum_add_distrib,add_div]

lemma cubeMean_smul (b : Site) (L : ℕ) (c : ℝ) (f : Site → ℝ) :
    cubeMean b L (fun x => c*f x) = c*cubeMean b L f := by
  unfold cubeMean; rw [← Finset.mul_sum,mul_div_assoc]

lemma cubeMean_mono (b : Site) (L : ℕ) {f g : Site → ℝ} (h : ∀ x, f x ≤ g x) :
    cubeMean b L f ≤ cubeMean b L g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun _ _ => h _)) (by positivity)


def fiberPoint (b : Site) {L : ℕ} (j : Fin 3) (v : Fin 2 → Fin L) (k : ℕ) : Site :=
  fun i => b i + Fin.insertNth (α := fun _ => ℤ) j (k:ℤ) (fun a => ((v a).val:ℤ)) i

lemma sum_cube_fiber (b : Site) (L : ℕ) (j : Fin 3) (f : Site → ℝ) :
    (∑ v : Fin 3 → Fin L, f (cubePoint b v)) =
      ∑ w : (Fin 2 → Fin L), ∑ k : Fin L, f (fiberPoint b j w k.val) := by
  classical
  let e := Fin.insertNthEquiv (fun _ : Fin 3 => Fin L) j
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl),Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w hw
  apply Finset.sum_congr rfl
  intro k hk
  congr 1
  funext i
  refine Fin.succAboveCases j ?_ (fun i => ?_) i
  · simp [e,cubePoint,fiberPoint,Fin.insertNthEquiv]
  · simp [e,cubePoint,fiberPoint,Fin.insertNthEquiv]

lemma step_fiberPoint (b : Site) {L : ℕ} (j : Fin 3) (v : Fin 2 → Fin L) (k : ℕ) :
    step j (fiberPoint b j v k) = fiberPoint b j v (k+1) := by
  funext i
  refine Fin.succAboveCases j ?_ (fun i => ?_) i
  · simp [step,fiberPoint,add_assoc]
  · simp [step,fiberPoint,Fin.succAbove_ne]

lemma cubeMean_step_error (b : Site) (L : ℕ) (hL : 0<L) (j : Fin 3)
    (f : Site → ℝ) (M : ℝ) (hf : ∀ x, |f x| ≤ M) :
    |cubeMean b L f-cubeMean b L (f ∘ step j)| ≤ 2*M/(L:ℝ) := by
  have hp : 0 ≤ (L:ℝ)^3 := pow_nonneg (Nat.cast_nonneg L) 3
  rw [cubeMean,cubeMean,← sub_div,abs_div,abs_of_nonneg hp]
  rw [sum_cube_fiber b L j f,sum_cube_fiber b L j (f ∘ step j),← Finset.sum_sub_distrib]
  have hh (w : Fin 2 → Fin L) :
      ∑ k : Fin L, f (fiberPoint b j w k.val) - ∑ k : Fin L, (f ∘ step j) (fiberPoint b j w k.val)
        = f (fiberPoint b j w 0) - f (fiberPoint b j w L) := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [Function.comp_apply, step_fiberPoint]
    rw [Fin.sum_univ_eq_sum_range (fun k => f (fiberPoint b j w k) - f (fiberPoint b j w (k+1))) L]
    exact Finset.sum_range_sub' _ L
  simp_rw [hh]
  have hb : |∑ w : (Fin 2 → Fin L), (f (fiberPoint b j w 0) - f (fiberPoint b j w L))| ≤ (L:ℝ)^2*(2*M) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _w : (Fin 2 → Fin L), 2*M :=
        Finset.sum_le_sum (fun w _ => (abs_sub _ _).trans (by linarith [hf (fiberPoint b j w 0),hf (fiberPoint b j w L)]))
      _ = _ := by simp [nsmul_eq_mul]
  refine (div_le_div_of_nonneg_right hb hp).trans_eq ?_
  have hL' : (L:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hL
  field_simp


lemma cubeMean_bounded (b : Site) (L : ℕ) (f : Site → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hf : ∀ x, |f x| ≤ M) : |cubeMean b L f| ≤ M := by
  by_cases hL : L = 0
  · simp [hL,cubeMean,hM]
  · apply abs_le.2
    have hL' : 0 < L := Nat.pos_of_ne_zero hL
    exact ⟨cubeMean_const b hL' (-M) ▸ cubeMean_mono b L (fun x => (abs_le.1 (hf x)).1),
      cubeMean_const b hL' M ▸ cubeMean_mono b L (fun x => (abs_le.1 (hf x)).2)⟩

lemma ultra_lim_bdd (u : Ultrafilter ℕ) (f : ℕ → ℝ) (M : ℝ)
    (hM : ∀ n, |f n| ≤ M) :
    Tendsto f (u : Filter ℕ) (𝓝 (limUnder (u : Filter ℕ) f)) := by
  have hC : Icc (-M) M ∈ u.map f := by
    change f ⁻¹' Icc (-M) M ∈ u
    exact Filter.univ_mem' (fun n => abs_le.1 (hM n))
  obtain ⟨x,hx,ht⟩ := isCompact_Icc.ultrafilter_le_nhds' (u.map f) hC
  have ht' : Tendsto f (u : Filter ℕ) (𝓝 x) := ht
  rwa [ht'.limUnder_eq]

def IsLatticeMean (M : (Site → ℝ) → ℝ) : Prop :=
  M (fun _ => 1) = 1 ∧
  (∀ f g : Site → ℝ, BddAbove (range (fun x => |f x|)) →
    BddAbove (range (fun x => |g x|)) → M (fun x => f x+g x)=M f+M g) ∧
  (∀ (a : ℝ) (f : Site → ℝ), BddAbove (range (fun x => |f x|)) →
    M (fun x => a*f x)=a*M f) ∧
  (∀ f : Site → ℝ, BddAbove (range (fun x => |f x|)) → (∀ x, 0 ≤ f x) → 0 ≤ M f) ∧
  (∀ f : Site → ℝ, BddAbove (range (fun x => |f x|)) → ∀ j, M (f ∘ step j)=M f)

def cubeUltraMean (u : Ultrafilter ℕ) (b : ℕ → Site) (L : ℕ → ℕ)
    (f : Site → ℝ) : ℝ := limUnder (u : Filter ℕ) (fun n => cubeMean (b n) (L n) f)

lemma cubeUltra_tendsto (u : Ultrafilter ℕ) (b : ℕ → Site) (L : ℕ → ℕ) (f : Site → ℝ)
    (hf : BddAbove (range (fun x => |f x|))) :
    Tendsto (fun n => cubeMean (b n) (L n) f) (u : Filter ℕ) (𝓝 (cubeUltraMean u b L f)) := by
  obtain ⟨M,hM⟩ := hf
  have H (x : Site) := hM (show |f x|∈range (fun x => |f x|) from ⟨x,rfl⟩)
  exact ultra_lim_bdd u _ M (fun n => cubeMean_bounded _ _ f M ((abs_nonneg _).trans (H 0)) H)

lemma cubeUltra_is_mean (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop)
    (b : ℕ → Site) (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) :
    IsLatticeMean (cubeUltraMean u b L) := by
  have hL' : Tendsto L (u : Filter ℕ) atTop := hL.mono_left hu
  have hpos : ∀ᶠ n in (u : Filter ℕ), 0 < L n := hL'.eventually (eventually_gt_atTop 0)
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact ((tendsto_const_nhds (x := (1:ℝ))).congr' (hpos.mono
      (fun n hn => (cubeMean_const (b n) hn 1).symm))).limUnder_eq
  · intro f g hf hg
    exact (((cubeUltra_tendsto u b L f hf).add (cubeUltra_tendsto u b L g hg)).congr'
      (Eventually.of_forall fun n => (cubeMean_add (b n) (L n) f g).symm)).limUnder_eq
  · intro a f hf
    exact (((cubeUltra_tendsto u b L f hf).const_mul a).congr'
      (Eventually.of_forall fun n => (cubeMean_smul (b n) (L n) a f).symm)).limUnder_eq
  · intro f hf hn
    apply ge_of_tendsto (cubeUltra_tendsto u b L f hf)
    exact hpos.mono fun n hp => cubeMean_const (b n) hp 0 ▸ cubeMean_mono (b n) (L n) hn
  · intro f hf j
    obtain ⟨M,hM⟩ := hf
    have H (x : Site) := hM (show |f x|∈range (fun x => |f x|) from ⟨x,rfl⟩)
    have hbf : BddAbove (range (fun x => |(f ∘ step j) x|)) := ⟨M,by
      rintro _ ⟨x,rfl⟩; exact H _⟩
    have ht₁ := cubeUltra_tendsto u b L f ⟨M,hM⟩
    have ht₂ := cubeUltra_tendsto u b L (f ∘ step j) hbf
    have hRate : Tendsto (fun n => 2*M / (L n : ℝ)) (u : Filter ℕ) (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop).comp hL')
    have hh := le_of_tendsto_of_tendsto (ht₁.sub ht₂).abs hRate
      (hpos.mono fun n hn => cubeMean_step_error (b n) (L n) hn j f M H)
    have heq := abs_eq_zero.mp (le_antisymm hh (abs_nonneg _))
    linarith


open Classical in
noncomputable def latticeIndicator (S : Set Site) (x : Site) : ℝ :=
  if x ∈ S then 1 else 0

lemma latticeIndicator_bdd (S : Set Site) : BddAbove (range (fun x => |latticeIndicator S x|)) := by
  classical
  refine ⟨1,?_⟩
  rintro _ ⟨x,rfl⟩
  change |latticeIndicator S x| ≤ 1
  unfold latticeIndicator
  split <;> norm_num

lemma cubeMean_indicator (b : Site) (L : ℕ) (S : Set Site) :
    cubeMean b L (latticeIndicator S) = ((S ∩ cube b L).ncard : ℝ) / (L:ℝ)^3 := by
  classical
  let T : Finset (Fin 3 → Fin L) := Finset.univ.filter (fun v => cubePoint b v ∈ S)
  have hImg : cubePoint b '' (T : Set (Fin 3 → Fin L)) = S ∩ cube b L := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨(Finset.mem_filter.1 hv).2,range_cubePoint b L ▸ ⟨v,rfl⟩⟩
    · intro hx
      have hC : x ∈ Set.range (cubePoint (L:=L) b) := (range_cubePoint b L).symm ▸ hx.2
      obtain ⟨v,rfl⟩ := hC
      exact ⟨v,Finset.mem_filter.2 ⟨Finset.mem_univ _,hx.1⟩,rfl⟩
  have hcard : (S ∩ cube b L).ncard = T.card := by
    rw [← hImg,Set.ncard_image_of_injective _ (cubePoint_inj b L),Set.ncard_coe_finset]
  unfold cubeMean latticeIndicator
  rw [hcard]
  congr 1
  simp [T]

theorem nonsparse_has_positive_invariant_mean {S : Set Site} (hS : ¬ Sparse S) :
    ∃ M : (Site → ℝ) → ℝ, IsLatticeMean M ∧ 0 < M (latticeIndicator S) := by
  classical
  have hl : ∃ η > (0:ℝ), ∀ n : ℕ, ∃ L ≥ n+1, ∃ b,
      η*(L:ℝ)^3 < ((S ∩ cube b L).ncard:ℝ) := by
    unfold Sparse at hS
    push_neg at hS
    obtain ⟨η,hη,hh⟩ := hS
    refine ⟨η,hη,fun n => ?_⟩
    by_contra! hc
    exact hh (eventually_atTop.2 ⟨n+1,hc⟩)
  obtain ⟨η,hη,hh⟩ := hl
  choose L hL b hbad using hh
  have ht : Tendsto L atTop atTop :=
    tendsto_atTop.2 (fun n => eventually_atTop.2 ⟨n,fun k hk => hk.trans (Nat.le_succ k |>.trans (hL k))⟩)
  obtain ⟨u,hu⟩ := Filter.exists_ultrafilter_le (atTop : Filter ℕ)
  refine ⟨cubeUltraMean u b L,cubeUltra_is_mean u hu b L ht,hη.trans_le ?_⟩
  apply ge_of_tendsto (cubeUltra_tendsto u b L _ (latticeIndicator_bdd S))
  exact Eventually.of_forall fun n => by
    rw [cubeMean_indicator]
    exact ((le_div_iff₀ (pow_pos (by exact_mod_cast (Nat.zero_lt_succ n |>.trans_le (hL n))) _)).2 (hbad n).le)


lemma bounded_translate {f : Site → ℝ} (h : BddAbove (range (fun x => |f x|)))
    (a : Site) : BddAbove (range (fun x => |f (x+a)|)) :=
  h.mono (by rintro _ ⟨x,rfl⟩; exact ⟨x+a,rfl⟩)

lemma bounded_add {f g : Site → ℝ} (hF : BddAbove (range (fun x => |f x|)))
    (hG : BddAbove (range (fun x => |g x|))) :
    BddAbove (range (fun x => |f x+g x|)) := by
  obtain ⟨a,ha⟩ := hF
  obtain ⟨b,hb⟩ := hG
  exact ⟨a+b,by rintro _ ⟨x,rfl⟩; exact (abs_add_le _ _).trans (add_le_add (ha ⟨x,rfl⟩) (hb ⟨x,rfl⟩))⟩

lemma bounded_smul {f : Site → ℝ} (a : ℝ) (hF : BddAbove (range (fun x => |f x|))) :
    BddAbove (range (fun x => |a*f x|)) := by
  obtain ⟨b,hb⟩ := hF
  refine ⟨|a| * b,?_⟩
  rintro _ ⟨x,rfl⟩
  change |a * f x| ≤ |a| * b
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hb ⟨x,rfl⟩) (abs_nonneg _)

lemma mean_mono {M : (Site → ℝ) → ℝ} (hM : IsLatticeMean M)
    {f g : Site → ℝ} (hF : BddAbove (range (fun x => |f x|)))
    (hG : BddAbove (range (fun x => |g x|))) (h : ∀ x, f x ≤ g x) : M f ≤ M g := by
  have hN := bounded_smul (-1) hF
  have he := hM.2.2.1 (-1) f hF
  have ha := hM.2.1 g (fun x => (-1)*f x) hG hN
  have hp := hM.2.2.2.1 _ (bounded_add hG hN) (fun x => by linarith [h x])
  rw [ha,he] at hp
  linarith

lemma mean_const {M : (Site → ℝ) → ℝ} (hM : IsLatticeMean M) (a : ℝ) :
    M (fun _ => a) = a := by
  have he := hM.2.2.1 a (fun _ => 1) ⟨1,by rintro _ ⟨x,rfl⟩; norm_num⟩
  simpa [hM.1] using he

def axis (j : Fin 3) (k : ℕ) : Site := fun i => if i = j then k else 0

lemma mean_axis {M : (Site → ℝ) → ℝ} (hM : IsLatticeMean M)
    (f : Site → ℝ) (hF : BddAbove (range (fun x => |f x|))) (j : Fin 3) (k : ℕ) :
    M (fun x => f (x+axis j k)) = M f := by
  induction k with
  | zero => simp [show axis j 0 = 0 by ext i; simp [axis]]
  | succ k ih =>
    have he : (fun x => f (x+axis j (k+1))) =
        (fun x => f (x+axis j k)) ∘ step j := by
      funext x
      congr 1
      ext i
      by_cases hi : i=j <;> (simp [step,axis,hi] <;> omega)
    rw [he,hM.2.2.2.2 (fun x => f (x+axis j k)) (bounded_translate hF _) j,ih]

lemma mean_cube_translate {M : (Site → ℝ) → ℝ} (hM : IsLatticeMean M)
    (f : Site → ℝ) (hF : BddAbove (range (fun x => |f x|)))
    {L : ℕ} (v : Fin 3 → Fin L) :
    M (fun x => f (cubePoint x v)) = M f := by
  have he : (fun x => f (cubePoint x v)) =
      (fun x => f (((x+axis 2 (v 2).val)+axis 1 (v 1).val)+axis 0 (v 0).val)) := by
    funext x
    congr 1
    ext i
    fin_cases i <;> simp [cubePoint,axis]
  rw [he,mean_axis hM (fun x => f ((x+axis 1 (v 1).val)+axis 0 (v 0).val))
    (bounded_translate (bounded_translate hF _) _) 2 _,
    mean_axis hM (fun x => f (x+axis 0 (v 0).val)) (bounded_translate hF _) 1 _,
    mean_axis hM f hF 0 _]

lemma mean_sum {M : (Site → ℝ) → ℝ} (hM : IsLatticeMean M)
    {ι : Type*} (s : Finset ι) (f : ι → Site → ℝ)
    (hF : ∀ i, BddAbove (range (fun x => |f i x|))) :
    BddAbove (range (fun x => |∑ i ∈ s, f i x|)) ∧
      M (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, M (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mean_const hM]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact ⟨bounded_add (hF i) ih.1,
      (hM.2.1 _ _ (hF i) ih.1).trans (congrArg (M (f i) + ·) ih.2)⟩

theorem sparse_annihilates_mean {S : Set Site} (hS : Sparse S)
    {M : (Site → ℝ) → ℝ} (hM : IsLatticeMean M) :
    M (latticeIndicator S) = 0 := by
  let f := latticeIndicator S
  have hf := latticeIndicator_bdd S
  have hL : 0 ≤ M f := hM.2.2.2.1 f hf (by intro x; unfold f latticeIndicator; split <;> norm_num)
  apply le_antisymm _ hL
  by_contra! he
  let η := M f / 2
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨L,hp,hB⟩ := ((eventually_gt_atTop (0:ℕ)).and (hS η hη)).exists
  have hp' : 0 < (L:ℝ)^3 := pow_pos (by exact_mod_cast hp) _
  let F (v : Fin 3 → Fin L) (x : Site) := f (cubePoint x v)
  have hF (v : Fin 3 → Fin L) : BddAbove (range (fun x => |F v x|)) :=
    hf.mono (by rintro _ ⟨x,rfl⟩; exact ⟨cubePoint x v,rfl⟩)
  obtain ⟨hbf,hfM⟩ := mean_sum hM Finset.univ F hF
  have havg : (fun b => cubeMean b L f) =
      (fun b => ((L:ℝ)^3)⁻¹ * ∑ v : Fin 3 → Fin L, F v b) := by
    funext b
    simp [cubeMean,F,div_eq_mul_inv,mul_comm]
  have hb : M (fun b => cubeMean b L f) = M f := by
    rw [havg,hM.2.2.1 _ _ hbf,hfM]
    simp_rw [F,mean_cube_translate hM f hf]
    simp [nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hp'.ne']
  have hh : M (fun b => cubeMean b L f) ≤ M (fun _ => η) :=
    mean_mono hM (by simp_rw [congrFun havg]; exact bounded_smul _ hbf) ⟨|η|,by rintro _ ⟨_,rfl⟩; rfl⟩ (fun b => by
      dsimp [f]
      rw [cubeMean_indicator]
      exact (div_le_iff₀ hp').2 (hB b))
  rw [hb,mean_const hM] at hh
  dsimp [η] at hh
  linarith

theorem sparse_iff_every_invariant_mean_null (S : Set Site) :
    Sparse S ↔ ∀ M : (Site → ℝ) → ℝ, IsLatticeMean M → M (latticeIndicator S)=0 := by
  refine ⟨fun hs M hm => sparse_annihilates_mean hs hm,?_⟩
  intro ha
  by_contra hh
  obtain ⟨M,hm,hp⟩ := nonsparse_has_positive_invariant_mean hh
  exact hp.ne' (ha M hm)


set_option linter.unusedSectionVars false
open MeasureTheory CompactlySupportedContinuousMap
local notation "X" => StoneCech Site
local notation "ι" => (stoneCechUnit : Site → StoneCech Site)
scoped notation "LatticeCC" => CompactlySupportedContinuousMap (StoneCech Site) ℝ

lemma cc_bdd (F : LatticeCC) : BddAbove (range (fun x : Site => |F (ι x)|)) := by
  have hc : IsCompact (range (fun x : X => |F x|)) := isCompact_range F.continuous.abs
  exact hc.bddAbove.mono (by rintro _ ⟨x,rfl⟩; exact ⟨ι x,rfl⟩)

noncomputable def latticePositiveFunctional (M : (Site → ℝ) → ℝ) (hm : IsLatticeMean M) :
    LatticeCC →ₚ[ℝ] ℝ where
  toFun F := M (fun x => F (ι x))
  map_add' F G := hm.2.1 _ _ (cc_bdd F) (cc_bdd G)
  map_smul' _a F := hm.2.2.1 _ _ (cc_bdd F)
  monotone' := fun F G h => mean_mono hm (cc_bdd F) (cc_bdd G) (fun x => h (ι x))

noncomputable def shiftCC (j : Fin 3) (F : LatticeCC) : LatticeCC :=
  (⟨fun x => F (stoneStep j x),F.continuous.comp (continuous_stoneStep j)⟩ :
    ContinuousMap X ℝ).liftCompactlySupported

lemma positiveFunctional_shift (M : (Site → ℝ) → ℝ) (hm : IsLatticeMean M)
    (j : Fin 3) (F : LatticeCC) :
    latticePositiveFunctional M hm (shiftCC j F) = latticePositiveFunctional M hm F := by
  change M (fun x => F (stoneStep j (ι x))) = M (fun x => F (ι x))
  simp_rw [stoneStep_unit]
  exact hm.2.2.2.2 _ (cc_bdd F) j

noncomputable def oneCC : LatticeCC := (1 : ContinuousMap X ℝ).liftCompactlySupported

noncomputable def clopenCC (A : Set X) (hA : IsClopen A) : LatticeCC :=
  (⟨A.indicator (fun _ => 1),hA.continuous_indicator continuous_const⟩ :
    ContinuousMap X ℝ).liftCompactlySupported

lemma ccIndicator_restrict (A : Set X) (hA : IsClopen A) :
    (fun x : Site => clopenCC A hA (ι x)) = latticeIndicator (ι ⁻¹' A) := by
  classical
  funext x
  change A.indicator (fun _ => (1:ℝ)) (ι x) = latticeIndicator _ x
  by_cases h : ι x ∈ A <;> simp [latticeIndicator,h]

theorem stoneCechSite_totallyDisconnected : TotallyDisconnectedSpace X := by
  let f : X → Ultrafilter Site :=
    stoneCechExtend (g := (pure : Site → Ultrafilter Site)) continuous_of_discreteTopology
  let g : Ultrafilter Site → X := Ultrafilter.extend ι
  have hf : Continuous f := continuous_stoneCechExtend _
  have hg : Continuous g := continuous_ultrafilter_extend _
  have hLeft : Function.LeftInverse g f := by
    intro x
    have hh : g ∘ f = id :=
      Continuous.ext_on denseRange_stoneCechUnit (hg.comp hf) continuous_id (by
        rintro _ ⟨x,rfl⟩
        change g (f (ι x)) = ι x
        rw [show f (ι x) = pure x from stoneCechExtend_stoneCechUnit _ _]
        exact ultrafilter_extend_pure _ _)
    exact congrFun hh x
  letI : TotallySeparatedSpace X := totallySeparatedSpace_iff_exists_isClopen.2 (by
    intro x y hxy
    have hne : f x ≠ f y := fun he => hxy (hLeft.injective he)
    have hs : ∃ S : Set Site, S ∈ f x ∧ S ∉ f y := by
      by_contra! H
      apply hne
      apply Ultrafilter.ext
      intro S
      refine ⟨H S,fun hy => ?_⟩
      by_contra hx
      exact (Ultrafilter.compl_mem_iff_notMem.1 (H Sᶜ (Ultrafilter.compl_mem_iff_notMem.2 hx))) hy
    obtain ⟨S,hx,hy⟩ := hs
    exact ⟨f ⁻¹' {u : Ultrafilter Site | S ∈ u},
      ⟨(ultrafilter_isClosed_basic S).preimage hf,(ultrafilter_isOpen_basic S).preimage hf⟩,hx,hy⟩)
  infer_instance

variable [MeasurableSpace X] [BorelSpace X]

def InvariantByTests (ν : Measure X) : Prop :=
  IsProbabilityMeasure ν ∧ ∀ (j : Fin 3) (F : LatticeCC),
    ∫ x, shiftCC j F x ∂ν = ∫ x, F x ∂ν

noncomputable def latticeRiesz (M : (Site → ℝ) → ℝ) (hm : IsLatticeMean M) : Measure X :=
  RealRMK.rieszMeasure (latticePositiveFunctional M hm)

lemma latticeRiesz_prob (M : (Site → ℝ) → ℝ) (hm : IsLatticeMean M) :
    IsProbabilityMeasure (latticeRiesz M hm) := by
  have h := RealRMK.integral_rieszMeasure (latticePositiveFunctional M hm) oneCC
  change (∫ _ : X, (1:ℝ) ∂latticeRiesz M hm) = M (fun _ => 1) at h
  rw [hm.1,integral_const,smul_eq_mul,mul_one] at h
  exact ⟨by exact (ENNReal.toReal_eq_one_iff _).1 h⟩

lemma latticeRiesz_invariant (M : (Site → ℝ) → ℝ) (hm : IsLatticeMean M) :
    InvariantByTests (latticeRiesz M hm) := by
  refine ⟨latticeRiesz_prob M hm,?_⟩
  intro j F
  simp only [latticeRiesz,RealRMK.integral_rieszMeasure]
  exact positiveFunctional_shift M hm j F

lemma latticeRiesz_clopen (M : (Site → ℝ) → ℝ) (hm : IsLatticeMean M)
    (A : Set X) (hA : IsClopen A) :
    (latticeRiesz M hm).real A = M (latticeIndicator (ι ⁻¹' A)) := by
  have h := RealRMK.integral_rieszMeasure (latticePositiveFunctional M hm) (clopenCC A hA)
  change (∫ x, A.indicator (fun _ => (1:ℝ)) x ∂latticeRiesz M hm) =
    M (fun x => clopenCC A hA (ι x)) at h
  rw [ccIndicator_restrict,integral_indicator hA.2.measurableSet,setIntegral_const,smul_eq_mul,mul_one] at h
  exact h


omit [MeasurableSpace X] [BorelSpace X] in
lemma boundedReal_extends (f : Site → ℝ) (hf : BddAbove (range (fun x => |f x|))) :
    ∃ F : LatticeCC, ∀ x, F (ι x) = f x := by
  obtain ⟨M,hM⟩ := hf
  let g : Site → Icc (-M) M := fun x => ⟨f x,abs_le.1 (hM ⟨x,rfl⟩)⟩
  letI : CompactSpace (Icc (-M) M) := isCompact_iff_compactSpace.1 isCompact_Icc
  have hg : Continuous g := continuous_of_discreteTopology
  let G := stoneCechExtend hg
  refine ⟨(⟨fun x => (G x).1,continuous_subtype_val.comp (continuous_stoneCechExtend hg)⟩ :
    ContinuousMap X ℝ).liftCompactlySupported,fun x => ?_⟩
  change (G (ι x)).1 = f x
  rw [show G (ι x) = g x from stoneCechExtend_stoneCechUnit hg x]

noncomputable def boundedExt (f : Site → ℝ) : LatticeCC := by
  classical
  exact if hf : BddAbove (range (fun x => |f x|)) then (boundedReal_extends f hf).choose else 0

lemma boundedExt_agrees (f : Site → ℝ) (hf : BddAbove (range (fun x => |f x|))) (x : Site) :
    boundedExt f (ι x) = f x := by
  unfold boundedExt
  rw [dif_pos hf]
  exact (boundedReal_extends f hf).choose_spec x

omit [MeasurableSpace X] [BorelSpace X] in
lemma cc_eq_of_unit {F G : LatticeCC} (h : ∀ x : Site, F (ι x) = G (ι x)) : F = G := by
  ext x
  exact congrFun (Continuous.ext_on denseRange_stoneCechUnit F.continuous G.continuous
    (by rintro _ ⟨x,rfl⟩; exact h x)) x

noncomputable def measureLatticeMean (ν : Measure X) (f : Site → ℝ) : ℝ :=
  ∫ x, boundedExt f x ∂ν

lemma measureMean_clopen (ν : Measure X) (A : Set X) (hA : IsClopen A) :
    measureLatticeMean ν (latticeIndicator (ι ⁻¹' A)) = ν.real A := by
  have he : boundedExt (latticeIndicator (ι ⁻¹' A)) = clopenCC A hA := by
    apply cc_eq_of_unit
    intro x
    rw [boundedExt_agrees _ (latticeIndicator_bdd _)]
    exact (congrFun (ccIndicator_restrict A hA) x).symm
  unfold measureLatticeMean
  rw [he]
  change (∫ x, A.indicator (fun _ => (1:ℝ)) x ∂ν) = _
  rw [integral_indicator hA.2.measurableSet,setIntegral_const,smul_eq_mul,mul_one]

lemma measureLattice_is_mean {ν : Measure X} (hν : InvariantByTests ν) :
    IsLatticeMean (measureLatticeMean ν) := by
  letI : IsProbabilityMeasure ν := hν.1
  have iF (F : LatticeCC) : Integrable F ν := F.continuous.integrable_of_hasCompactSupport F.hasCompactSupport
  refine ⟨?_,?_,?_,?_,?_⟩
  · have he : boundedExt (fun _ => 1) = oneCC := by
      apply cc_eq_of_unit
      intro x
      exact boundedExt_agrees _ ⟨1,by rintro _ ⟨y,rfl⟩; norm_num⟩ x
    unfold measureLatticeMean
    rw [he]
    change (∫ _ : X, (1:ℝ) ∂ν) = 1
    simp
  · intro f g hf hg
    have he : boundedExt (fun x => f x+g x) = boundedExt f + boundedExt g := by
      apply cc_eq_of_unit
      intro x
      change _ = boundedExt f (ι x) + boundedExt g (ι x)
      rw [boundedExt_agrees _ (bounded_add hf hg),boundedExt_agrees _ hf,boundedExt_agrees _ hg]
    unfold measureLatticeMean
    rw [he]
    exact integral_add (iF _) (iF _)
  · intro a f hf
    have he : boundedExt (fun x => a*f x) = a • boundedExt f := by
      apply cc_eq_of_unit
      intro x
      change _ = a * boundedExt f (ι x)
      rw [boundedExt_agrees _ (bounded_smul a hf),boundedExt_agrees _ hf]
    unfold measureLatticeMean
    rw [he]
    exact integral_const_mul _ _
  · intro f hf hp
    apply integral_nonneg
    have hs : IsClosed {x : X | 0 ≤ boundedExt f x} :=
      isClosed_le continuous_const (boundedExt f).continuous
    have hh : range ι ⊆ {x : X | 0 ≤ boundedExt f x} := by
      rintro _ ⟨x,rfl⟩
      change 0 ≤ boundedExt f (ι x)
      rw [boundedExt_agrees _ hf]
      exact hp x
    have hu : (univ : Set X) ⊆ {x : X | 0 ≤ boundedExt f x} := by
      rw [← denseRange_stoneCechUnit.closure_range]
      exact closure_minimal hh hs
    exact fun x => hu (mem_univ x)
  · intro f hf j
    have hft : BddAbove (range (fun x => |(f ∘ step j) x|)) := hf.mono (by
      rintro _ ⟨x,rfl⟩; exact ⟨step j x,rfl⟩)
    have he : boundedExt (f ∘ step j) = shiftCC j (boundedExt f) := by
      apply cc_eq_of_unit
      intro x
      change boundedExt (f ∘ step j) (ι x) = boundedExt f (stoneStep j (ι x))
      rw [stoneStep_unit,boundedExt_agrees _ hf,boundedExt_agrees _ hft]
      rfl
    unfold measureLatticeMean
    rw [he]
    exact hν.2 j (boundedExt f)

theorem sparse_iff_invariant_probability_null (A : Set X) (hA : IsClopen A) :
    Sparse (ι ⁻¹' A) ↔ ∀ ν : Measure X, InvariantByTests ν → ν A = 0 := by
  constructor
  · intro hs ν hν
    letI : IsProbabilityMeasure ν := hν.1
    have hh := sparse_annihilates_mean hs (measureLattice_is_mean hν)
    rw [measureMean_clopen ν A hA] at hh
    exact ( (ENNReal.toReal_eq_zero_iff _).mp hh).resolve_right (measure_ne_top _ _)
  · intro hs
    apply (sparse_iff_every_invariant_mean_null _).2
    intro M hm
    rw [← latticeRiesz_clopen M hm A hA,measureReal_def,hs _ (latticeRiesz_invariant M hm)]
    rfl


lemma compact_disjoint_support_iff_null (ν : Measure X) (A : Set X)
    (hA : IsClopen A) : Disjoint A ν.support ↔ ν A = 0 := by
  constructor
  · intro hDis
    have hOpen (x : A) : ∃ U : Set X, IsOpen U ∧ x.1 ∈ U ∧ ν U = 0 := by
      have hn : x.1 ∉ ν.support := fun hs => Set.disjoint_left.1 hDis x.2 hs
      obtain ⟨T,hT,hνT⟩ := Measure.notMem_support_iff_exists.1 hn
      obtain ⟨U,hUT,ho,hx⟩ := mem_nhds_iff.1 hT
      exact ⟨U,ho,hx,le_antisymm ((measure_mono hUT).trans hνT.le) bot_le⟩
    choose U hU hxU hνU using hOpen
    obtain ⟨s,hs⟩ := hA.1.isCompact.elim_finite_subcover U hU
      (fun x hx => mem_iUnion.2 ⟨⟨x,hx⟩,hxU ⟨x,hx⟩⟩)
    have h0 : ν (⋃ i : s, U i.1) = 0 := measure_iUnion_null (fun i => hνU i.1)
    exact le_antisymm ((measure_mono (show A ⊆ ⋃ i : s, U i.1 from by
      intro x hx
      obtain ⟨i,hi⟩ := mem_iUnion.1 (hs hx)
      obtain ⟨his,hix⟩ := mem_iUnion.1 hi
      exact mem_iUnion.2 ⟨⟨i,his⟩,hix⟩)).trans h0.le) bot_le
  · intro h0
    exact Set.disjoint_left.2 (fun x hx h => (ne_of_gt ((Measure.mem_support_iff_forall x).1 h A
      (hA.2.mem_nhds hx))) h0)

def invariantUnion : Set X := {x | ∃ ν : Measure X, InvariantByTests ν ∧ x ∈ ν.support}

def invariantSupport : Set X := closure invariantUnion

theorem clopen_sparse_iff_disjoint_invariant_support (A : Set X) (hA : IsClopen A) :
    Sparse (ι ⁻¹' A) ↔ Disjoint A invariantSupport := by
  rw [sparse_iff_invariant_probability_null A hA]
  constructor
  · intro hs
    have hsub : invariantUnion ⊆ Aᶜ := by
      rintro x ⟨ν,hν,hx⟩ hxA
      exact Set.disjoint_left.1 ((compact_disjoint_support_iff_null ν A hA).2 (hs ν hν)) hxA hx
    exact Set.disjoint_left.2 (fun x hxA hx =>
      closure_minimal hsub hA.2.isClosed_compl hx hxA)
  · intro hd ν hν
    apply (compact_disjoint_support_iff_null ν A hA).1
    exact Set.disjoint_left.2 (fun x hxA hx =>
      Set.disjoint_left.1 hd hxA (subset_closure ⟨ν,hν,hx⟩))


lemma compact_clopen_between [TotallyDisconnectedSpace X] {K U : Set X}
    (hK : IsCompact K) (hU : IsOpen U) (h : K ⊆ U) :
    ∃ C : Set X, IsClopen C ∧ K ⊆ C ∧ C ⊆ U := by
  classical
  have hh (x : K) : ∃ V : Set X, IsClopen V ∧ x.1 ∈ V ∧ V ⊆ U :=
    compact_exists_isClopen_in_isOpen hU (h x.2)
  choose V hV hxV hVU using hh
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover V (fun x => (hV x).2)
    (fun x hx => mem_iUnion.2 ⟨⟨x,hx⟩,hxV ⟨x,hx⟩⟩)
  refine ⟨⋃ i ∈ s,V i,isClopen_biUnion_finset (fun i _ => hV i),hs,?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.1 hx
  obtain ⟨_,hxi⟩ := mem_iUnion.1 hi
  exact hVU i hxi

lemma regular_eq_of_clopen [TotallyDisconnectedSpace X] (ν ν' : Measure X)
    [ν.Regular] [ν'.Regular]
    (h : ∀ A : Set X, IsClopen A → ν A = ν' A) : ν = ν' := by
  have hO (U : Set X) (ho : IsOpen U) : ν U = ν' U := by
    have hh (a b : Measure X) [a.Regular] (he : ∀ A : Set X, IsClopen A → a A = b A) : a U ≤ b U := by
      rw [ho.measure_eq_iSup_isCompact a]
      refine iSup_le (fun K => iSup_le (fun hKU => iSup_le (fun hK => ?_)))
      obtain ⟨A,hA,hKA,hAU⟩ := compact_clopen_between hK ho hKU
      calc
        a K ≤ a A := measure_mono hKA
        _ = b A := he A hA
        _ ≤ b U := measure_mono hAU
    exact le_antisymm (hh ν ν' h) (hh ν' ν fun A hA => (h A hA).symm)
  ext s hs
  rw [s.measure_eq_iInf_isOpen ν,s.measure_eq_iInf_isOpen ν']
  exact iInf_congr (fun U => iInf_congr (fun _ => iInf_congr (fun h => hO U h)))

noncomputable def stoneBack (j : Fin 3) : X → X :=
  stoneCechExtend (g := stoneCechUnit ∘ back j) continuous_of_discreteTopology

lemma continuous_stoneBack (j : Fin 3) : Continuous (stoneBack j) :=
  by unfold stoneBack; exact continuous_stoneCechExtend _

lemma stoneBack_unit (j : Fin 3) (x : Site) :
    stoneBack j (ι x) = ι (back j x) :=
  by unfold stoneBack; exact stoneCechExtend_stoneCechUnit _ _

noncomputable def stoneShiftHomeo (j : Fin 3) : X ≃ₜ X where
  toFun := stoneStep j
  invFun := stoneBack j
  left_inv := by
    have hh : stoneBack j ∘ stoneStep j = id :=
      Continuous.ext_on denseRange_stoneCechUnit
        ((continuous_stoneBack j).comp (continuous_stoneStep j)) continuous_id (by
          rintro _ ⟨x,rfl⟩
          simp [stoneStep_unit,stoneBack_unit,back_step])
    exact congrFun hh
  right_inv := by
    have hh : stoneStep j ∘ stoneBack j = id :=
      Continuous.ext_on denseRange_stoneCechUnit
        ((continuous_stoneStep j).comp (continuous_stoneBack j)) continuous_id (by
          rintro _ ⟨x,rfl⟩
          simp [stoneStep_unit,stoneBack_unit,step_back])
    exact congrFun hh
  continuous_toFun := continuous_stoneStep j
  continuous_invFun := continuous_stoneBack j

lemma invariant_tests_iff_map [TotallyDisconnectedSpace X] (ν : Measure X)
    [ν.Regular] :
    InvariantByTests ν ↔ IsProbabilityMeasure ν ∧ ∀ j, Measure.map (stoneStep j) ν = ν := by
  constructor
  · rintro ⟨hp,ht⟩
    refine ⟨hp,fun j => ?_⟩
    letI : (Measure.map (stoneStep j) ν).Regular := Measure.Regular.map (stoneShiftHomeo j)
    letI : IsProbabilityMeasure ν := hp
    apply regular_eq_of_clopen
    intro A hA
    have hs := ht j (clopenCC A hA)
    have hh : (fun x => shiftCC j (clopenCC A hA) x) =
        (stoneStep j ⁻¹' A).indicator (fun _ => (1:ℝ)) := by
      classical
      funext x
      change A.indicator (fun _ => (1:ℝ)) (stoneStep j x) = _
      by_cases hx : stoneStep j x ∈ A <;> simp [hx]
    rw [hh,integral_indicator (hA.2.preimage (continuous_stoneStep j)).measurableSet,
      setIntegral_const,smul_eq_mul,mul_one] at hs
    change ν.real (stoneStep j ⁻¹' A) = ∫ x, A.indicator (fun _ => (1:ℝ)) x ∂ν at hs
    rw [integral_indicator hA.2.measurableSet,setIntegral_const,smul_eq_mul,mul_one] at hs
    rw [Measure.map_apply (continuous_stoneStep j).measurable hA.2.measurableSet]
    exact (ENNReal.toReal_eq_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 hs
  · rintro ⟨hp,hm⟩
    refine ⟨hp,fun j F => ?_⟩
    change (∫ x, F (stoneStep j x) ∂ν) = _
    calc
      _ = ∫ x, F x ∂Measure.map (stoneStep j) ν :=
        (integral_map (continuous_stoneStep j).measurable.aemeasurable F.continuous.aestronglyMeasurable).symm
      _ = _ := by rw [hm j]


def invariantRegularUnion : Set X := {x | ∃ ν : Measure X,
  ν.Regular ∧ IsProbabilityMeasure ν ∧ (∀ j, Measure.map (stoneStep j) ν = ν) ∧ x ∈ ν.support}

def invariantRegularSupport : Set X := closure invariantRegularUnion

theorem stoneCech_clopen_sparse_iff_disjoint_support
    (A : Set X) (hA : IsClopen A) :
    Sparse (ι ⁻¹' A) ↔ Disjoint A invariantRegularSupport := by
  letI := stoneCechSite_totallyDisconnected
  constructor
  · intro hs
    have hsub : invariantRegularUnion ⊆ Aᶜ := by
      rintro x ⟨ν,hR,hP,hI,hx⟩ hxA
      letI := hR
      have hh := (sparse_iff_invariant_probability_null A hA).1 hs ν
        ((invariant_tests_iff_map ν).2 ⟨hP,hI⟩)
      exact Set.disjoint_left.1 ((compact_disjoint_support_iff_null ν A hA).2 hh) hxA hx
    exact Set.disjoint_left.2 (fun x hxA hx =>
      closure_minimal hsub hA.2.isClosed_compl hx hxA)
  · intro hd
    apply (sparse_iff_every_invariant_mean_null _).2
    intro M hm
    let ν := latticeRiesz M hm
    letI : ν.Regular := by unfold ν latticeRiesz RealRMK.rieszMeasure; infer_instance
    have hh := (invariant_tests_iff_map ν).1 (latticeRiesz_invariant M hm)
    have hn : ν A = 0 := (compact_disjoint_support_iff_null ν A hA).1
      (Set.disjoint_left.2 (fun x hxA hx => Set.disjoint_left.1 hd hxA
        (subset_closure ⟨ν,inferInstance,hh.1,hh.2,hx⟩)))
    rw [← latticeRiesz_clopen M hm A hA]
    change ν.real A = 0
    simp [measureReal_def,hn]

lemma stone_step_invariant_support (j : Fin 3) :
    MapsTo (stoneStep j) invariantRegularSupport invariantRegularSupport := by
  intro x hx
  have hh := image_closure_subset_closure_image (continuous_stoneStep j)
    (show stoneStep j x ∈ Set.image (stoneStep j) (closure invariantRegularUnion) from ⟨x,hx,rfl⟩)
  apply closure_mono _ hh
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨ν,hR,hP,hI,hx⟩ := hx
  refine ⟨ν,hR,hP,hI,(Measure.mem_support_iff_forall _).2 ?_⟩
  intro U hU
  obtain ⟨V,hVU,hVo,hxV⟩ := mem_nhds_iff.1 hU
  have hN : stoneStep j ⁻¹' V ∈ 𝓝 x :=
    (hVo.preimage (continuous_stoneStep j)).mem_nhds hxV
  have hpos := (Measure.mem_support_iff_forall x).1 hx _ hN
  have hEq : ν V = ν (stoneStep j ⁻¹' V) := by
    rw [← Measure.map_apply (continuous_stoneStep j).measurable hVo.measurableSet,hI j]
  exact (hEq.symm ▸ hpos).trans_le (measure_mono hVU)

theorem actual_invariant_support_H13_cut
    (h : Site → ℤ) (g : Fin 3 → X → ℤ)
    (hg : ∀ j, Continuous (g j))
    (hgrad : ∀ j x, g j (ι x) = h (step j x) - h x) :
    (∃ r : invariantRegularSupport → ℤ, Continuous r ∧
      ∀ (j : Fin 3) (y : invariantRegularSupport),
        g j y = r ⟨stoneStep j y,stone_step_invariant_support j y.property⟩ - r y) ↔
    (∃ S : Set Site, Sparse S ∧ ∃ C : ℤ, 0 ≤ C ∧ OscBound S h C) := by
  letI := stoneCechSite_totallyDisconnected
  exact stoneCech_H13_iff_sparse_cut invariantRegularSupport isClosed_closure
    (fun j _ hy => stone_step_invariant_support j hy)
    stoneCech_clopen_sparse_iff_disjoint_support h g hg hgrad

lemma stoneCech_lattice_closure_clopen (S : Set Site) :
    IsClopen (closure (Set.image ι S)) ∧ ι ⁻¹' closure (Set.image ι S) = S := by
  classical
  let f (x : Site) : ℤ := if x ∈ S then 1 else 0
  have hF : (range f).Finite := absBound_finite_range f
    (M := 1) (fun x => by unfold f; split <;> norm_num)
  obtain ⟨F,hF,he⟩ := finiteInt_extends_stoneCech f hF
  let A := F ⁻¹' ({1} : Set ℤ)
  have hA : IsClopen A := (isClopen_discrete _).preimage hF
  have hPre : ι ⁻¹' A = S := by
    ext x
    have hx := congrFun he x
    change F (ι x) = f x at hx
    change F (ι x) ∈ ({1}:Set ℤ) ↔ _
    rw [hx]
    by_cases hs : x∈S <;> simp [f,hs]
  have him : Set.image ι S = A ∩ range ι := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨show y ∈ ι ⁻¹' A by rw [hPre]; exact hy,⟨y,rfl⟩⟩
    · rintro ⟨hx,y,rfl⟩
      exact ⟨y,show y∈S by rw [← hPre]; exact hx,rfl⟩
  have hcl : closure (Set.image ι S) = A := by
    rw [him]
    apply (closure_minimal inter_subset_left hA.1).antisymm
    intro x hx
    exact hA.2.inter_closure ⟨hx,denseRange_stoneCechUnit x⟩
  rw [hcl]
  exact ⟨hA,hPre⟩

/-- The original arbitrary-subset statement from §6.5, in terms of the
actual clopen closure of the lattice subset and the actual invariant support. -/
theorem stoneCech_lattice_sparse_iff (S : Set Site) :
    Sparse S ↔ Disjoint (closure (Set.image ι S)) invariantRegularSupport := by
  obtain ⟨hCl,hPre⟩ := stoneCech_lattice_closure_clopen S
  simpa [hPre] using stoneCech_clopen_sparse_iff_disjoint_support _ hCl

end WannierSparseCut

#print axioms WannierSparseCut.nonsparse_has_positive_invariant_mean
#print axioms WannierSparseCut.sparse_iff_every_invariant_mean_null
#print axioms WannierSparseCut.stoneCech_clopen_sparse_iff_disjoint_support

#print axioms WannierSparseCut.actual_invariant_support_H13_cut

#print axioms WannierSparseCut.stoneCech_lattice_sparse_iff
