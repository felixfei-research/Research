import OseenActualPointwiseHessian
open MeasureTheory Set Filter
noncomputable section
namespace OseenStability
def supportK (v:V→V) : Set V := ⋃ i:Fin 3,tsupport (fun x=>v x i)
def variationDifference (k:V) (v:V→V) (p:ℝ×V) :=
  variationDensity k v p.1 p.2-variationDensity k v 0 p.2

theorem supportK_compact (v:V→V) (h:compactCore v) : IsCompact (supportK v) :=
  isCompact_iUnion (fun i=>h.2.1 i)
theorem supportK_avoidOrigin (v:V→V) (h:compactCore v) : (0:V)∉supportK v := by
  simp only [supportK,mem_iUnion,not_exists]
  intro i
  exact notMem_tsupport_iff_eventuallyEq.mpr (h.2.2 i)
theorem outsideK_zero (v:V→V) (x:V) (hx:x∉supportK v) :
    v x=0 ∧ jet v x=0 := by
  have hz (i:Fin 3) : (fun y=>v y i)=ᶠ[nhds x] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (by
      intro hh
      exact hx (mem_iUnion.mpr ⟨i,hh⟩))
  constructor
  · funext i;exact (hz i).eq_of_nhds
  · funext i j;unfold jet pd;rw [(hz i).fderiv_eq];simp

theorem variationDifference_zero (k:V) (v:V→V) (p:ℝ×V) (h:p.2∉supportK v) :
    variationDifference k v p=0 := by
  obtain ⟨hv,hj⟩:=outsideK_zero v p.2 h
  unfold variationDifference variationDensity actualVariation actualVariationJet
  rw [hv,hj]
  have hu(t:ℝ):normalized (radial p.2) 0 t=radial p.2 := by
    funext i;simp [normalized,normalizer,dot]
  have he(t:ℝ):normalizedJ (radial p.2) 0 (jet radial p.2) 0 t=jet radial p.2 := by
    funext i j;simp [normalizedJ,normalizer,dot,matVec,trans]
  rw [hu,hu,he,he]
  ring

theorem radial_smoothAt (x:V) (hx:x≠0) (i:Fin 3) : ContDiffAt ℝ 2 (fun y=>radial y i) x := by
  have hr : ContDiffAt ℝ 2 radius x := r2_contDiff.contDiffAt.sqrt (r2_pos x hx).ne'
  have hi : ContDiff ℝ 2 (fun y:V=>y i) := by fun_prop
  exact hi.contDiffAt.div hr (radius_pos x hx).ne'

theorem radialJet_smoothAt (x:V) (hx:x≠0) (i j:Fin 3) :
    ContDiffAt ℝ 2 (fun y=>jet radial y i j) x := by
  have hr : ContDiffAt ℝ 2 radius x := r2_contDiff.contDiffAt.sqrt (r2_pos x hx).ne'
  have hi:=radial_smoothAt x hx i
  have hj:=radial_smoothAt x hx j
  have hp : ContDiffAt ℝ 2 (fun y=>proj (radial y) i j/radius y) x :=
    (contDiffAt_const.sub (hi.mul hj)).div hr (radius_pos x hx).ne'
  apply hp.congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  change pd (fun z=>radial z i) j y=_
  exact pd_radial y hy i j

theorem normalizer_joint_smoothAt (v:V→V) (hs:∀ i,ContDiff ℝ 3 (fun y=>v y i)) (p:ℝ×V) :
    ContDiffAt ℝ 2 (fun q:ℝ×V=>normalizer (dot (v q.2) (v q.2)) q.1) p := by
  have hv (i:Fin 3) : ContDiff ℝ 2 (fun q:ℝ×V=>v q.2 i):=
    ((hs i).of_le (by norm_num)).comp contDiff_snd
  have hdot : ContDiff ℝ 2 (fun q:ℝ×V=>dot (v q.2) (v q.2)) := by
    unfold dot
    exact (((hv 0).mul (hv 0)).add ((hv 1).mul (hv 1))).add ((hv 2).mul (hv 2))
  have ht : ContDiff ℝ 2 (fun q:ℝ×V=>q.1^2):=contDiff_fst.pow 2
  have hd : ContDiff ℝ 2 (fun q:ℝ×V=>1+dot (v q.2) (v q.2)*q.1^2):=
    contDiff_const.add (hdot.mul ht)
  have hp:=normDenom_pos (dot (v p.2) (v p.2)) p.1 (dot_self_nonneg _)
  unfold normalizer
  exact (hd.contDiffAt.sqrt hp.ne').inv (Real.sqrt_pos.2 hp).ne'

theorem variation_components_smoothAt (v:V→V) (hs:∀ i,ContDiff ℝ 3 (fun y=>v y i)) (p:ℝ×V) (hx:p.2≠0) (i:Fin 3) :
    ContDiffAt ℝ 2 (fun q:ℝ×V=>actualVariation v q.1 q.2 i) p := by
  have he : ContDiffAt ℝ 2 (fun q:ℝ×V=>radial q.2 i) p :=
    (radial_smoothAt p.2 hx i).comp p contDiff_snd.contDiffAt
  have hv : ContDiffAt ℝ 2 (fun q:ℝ×V=>v q.2 i) p :=
    (((hs i).of_le (by norm_num)).comp contDiff_snd).contDiffAt
  exact (normalizer_joint_smoothAt v hs p).mul (he.add (contDiff_fst.contDiffAt.mul hv))

theorem jet_v_smooth (v:V→V) (hs:∀ i,ContDiff ℝ 3 (fun y=>v y i)) (i j:Fin 3) :
    ContDiff ℝ 2 (fun y=>jet v y i j) :=
  ((hs i).fderiv_right (m:=2) (by norm_num)).clm_apply contDiff_const

theorem variation_jet_smoothAt (v:V→V) (hs:∀ i,ContDiff ℝ 3 (fun y=>v y i)) (p:ℝ×V) (hx:p.2≠0) (i j:Fin 3) :
    ContDiffAt ℝ 2 (fun q:ℝ×V=>actualVariationJet v q.1 q.2 i j) p := by
  have he(i:Fin 3):ContDiffAt ℝ 2 (fun q:ℝ×V=>radial q.2 i) p :=
    (radial_smoothAt p.2 hx i).comp p contDiff_snd.contDiffAt
  have hv(i:Fin 3):ContDiffAt ℝ 2 (fun q:ℝ×V=>v q.2 i) p :=
    (((hs i).of_le (by norm_num)).comp contDiff_snd).contDiffAt
  have hE:ContDiffAt ℝ 2 (fun q:ℝ×V=>jet radial q.2 i j) p :=
    (radialJet_smoothAt p.2 hx i j).comp p contDiff_snd.contDiffAt
  have hJ(i j:Fin 3):ContDiffAt ℝ 2 (fun q:ℝ×V=>jet v q.2 i j) p :=
    ((jet_v_smooth v hs i j).comp contDiff_snd).contDiffAt
  have hm : ContDiffAt ℝ 2 (fun q:ℝ×V=>matVec (trans (jet v q.2)) (v q.2) j) p := by
    unfold matVec trans dot
    exact (((hJ 0 j).mul (hv 0)).add ((hJ 1 j).mul (hv 1))).add ((hJ 2 j).mul (hv 2))
  have ht : ContDiffAt ℝ 2 (fun q:ℝ×V=>q.1) p :=contDiff_fst.contDiffAt
  have hn:=normalizer_joint_smoothAt v hs p
  exact (hn.mul (hE.add (ht.mul (hJ i j)))).sub ((((ht.pow 2).mul (hn.pow 3)).mul ((he i).add (ht.mul (hv i)))).mul hm)

theorem actual_variation_density_smoothAt (k:V) (v:V→V) (hs:∀ i,ContDiff ℝ 3 (fun y=>v y i)) (p:ℝ×V) (hx:p.2≠0) :
    ContDiffAt ℝ 2 (fun q:ℝ×V=>variationDensity k v q.1 q.2) p := by
  have hU(i:Fin 3):ContDiffAt ℝ 2 (fun q:ℝ×V=>actualVariation v q.1 q.2 i) p :=
    variation_components_smoothAt v hs p hx i
  have hJ(i j:Fin 3):ContDiffAt ℝ 2 (fun q:ℝ×V=>actualVariationJet v q.1 q.2 i j) p :=
    variation_jet_smoothAt v hs p hx i j
  have hC(i:Fin 3):ContDiffAt ℝ 2 (fun q:ℝ×V=>curl (actualVariationJet v q.1 q.2) i) p := by
    fin_cases i
    · exact (hJ 2 1).sub (hJ 1 2)
    · exact (hJ 0 2).sub (hJ 2 0)
    · exact (hJ 1 0).sub (hJ 0 1)
  have hB(i:Fin 3):ContDiffAt ℝ 2 (fun q:ℝ×V=>cross (actualVariation v q.1 q.2) (curl (actualVariationJet v q.1 q.2)) i) p := by
    fin_cases i
    · exact ((hU 1).mul (hC 2)).sub ((hU 2).mul (hC 1))
    · exact ((hU 2).mul (hC 0)).sub ((hU 0).mul (hC 2))
    · exact ((hU 0).mul (hC 1)).sub ((hU 1).mul (hC 0))
  unfold variationDensity frankDensity dot tr
  exact ((contDiffAt_const.mul ((((hJ 0 0).add (hJ 1 1)).add (hJ 2 2)).pow 2)).add
    (contDiffAt_const.mul ((((hU 0).mul (hC 0)).add ((hU 1).mul (hC 1))).add ((hU 2).mul (hC 2)) |>.pow 2))).add
    (contDiffAt_const.mul ((((hB 0).mul (hB 0)).add ((hB 1).mul (hB 1))).add ((hB 2).mul (hB 2))))

theorem actual_variation_difference_smooth (k:V) (v:V→V) (h:compactCore v)
    (hs:∀ i,ContDiff ℝ 3 (fun y=>v y i)) : ContDiff ℝ 2 (variationDifference k v) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hx:p.2=0
  · have hn:p.2∉supportK v:=hx ▸ supportK_avoidOrigin v h
    have he:∀ᶠ q:ℝ×V in nhds p,q.2∉supportK v :=
      (continuous_snd.continuousAt.eventually ((supportK_compact v h).isClosed.isOpen_compl.mem_nhds hn))
    apply (contDiff_const (c:=(0:ℝ))).contDiffAt.congr_of_eventuallyEq
    filter_upwards [he] with q hq;exact variationDifference_zero k v q hq
  · have h1:=actual_variation_density_smoothAt k v hs p hx
    have h2:=actual_variation_density_smoothAt k v hs (0,p.2) hx
    have h2':ContDiffAt ℝ 2 (fun q:ℝ×V=>variationDensity k v 0 q.2) p :=
      h2.comp p (contDiff_const.prodMk contDiff_snd).contDiffAt
    exact h1.sub h2'

#print axioms actual_variation_difference_smooth
end OseenStability
