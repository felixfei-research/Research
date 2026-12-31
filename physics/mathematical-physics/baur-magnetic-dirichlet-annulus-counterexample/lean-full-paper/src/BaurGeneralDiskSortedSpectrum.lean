import BaurDiskRegularHigherModes

/-! General sorted disk eigenvalue theorem from explicit classical
regular radial spectral realization and the signed-sector physical
spectrum. Strict angular ordering, the threshold and higher radial
gap are derived in preceding native modules; the sorting itself is
a finite cardinality argument valid for every n with beta≥n. -/
set_option maxHeartbeats 8000000
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology
namespace BaurAnnulus

/-- Standard regular sector spectral data. All eigenvalues are
positive and ordered radially, with the first normalized positive
eigenfunction. Other actual regular radial eigenfunctions are C²
and orthogonal in the weighted space. -/
structure ActualRegularDiskRadialSpectrum (beta:ℝ) where
  nu:ℕ→ℕ→ℝ
  pos:∀ m k,0<nu m k
  radial_order:∀ m,Monotone (nu m)
  first:∀ m,ActualPositiveRadialEigen m beta (nu m 0)
  first_smooth:∀ m,ContDiff ℝ 2 (first m).v
  other:∀ m k,ActualRegularRadialEigen m beta (nu m k)
  other_smooth:∀ m k,ContDiff ℝ 2 (other m k).v
  norm_pos:∀ m k,0<actualGeneralDiskN m beta (other m k).v
  orth_first:∀ m k,k≠0→actualGeneralDiskCrossN m beta (first m).v (other m k).v=0

def actualGeneralDiskSectorEnergy (B beta:ℝ) (D:ActualRegularDiskRadialSpectrum beta) (j:ℤ×ℕ):ℝ:=
  B+2*B*D.nu j.1.natAbs j.2+(if j.1<0 then 2*B*(j.1.natAbs:ℝ) else 0)

/-- The actual separated spectrum of the disk, counting signed angular
labels and radial levels with multiplicity. Compact spectral
realization supplies an ordering of the complete list, not the value
of its nth element. The magnetic sign convention is H_{-m}=H_m+2Bm. -/
structure ActualGeneralDiskSpectrum (B beta:ℝ) extends ActualRegularDiskRadialSpectrum beta where
  order_index:ℕ ≃ (ℤ×ℕ)
  ordered:Monotone (fun j=>actualGeneralDiskSectorEnergy B beta toActualRegularDiskRadialSpectrum (order_index j))

def actualGeneralSortedDiskValue (B beta:ℝ) (D:ActualGeneralDiskSpectrum B beta) (j:ℕ):ℝ:=
  actualGeneralDiskSectorEnergy B beta D.toActualRegularDiskRadialSpectrum (D.order_index j)

theorem actual_disk_sector_first_strict_mono (beta:ℝ) (hb:0<beta) (D:ActualRegularDiskRadialSpectrum beta):
    StrictMono (fun m=>D.nu m 0):=
  actual_positive_sectors_strict_mono beta hb _ D.first

theorem actual_disk_sector_first_le_one (beta:ℝ) (D:ActualRegularDiskRadialSpectrum beta)
    (m:ℕ) (hb:actualDiskNode m≤beta):D.nu m 0≤1:=
  actual_positive_first_le_one m beta (D.nu m 0) (D.first m) hb

theorem actual_disk_sector_higher_gt_one (beta:ℝ) (D:ActualRegularDiskRadialSpectrum beta)
    (m k:ℕ) (hb:actualDiskNode m≤beta) (hk:k≠0):1<D.nu m k:=
  actual_general_disk_higher_gt_one m beta (D.nu m 0) (D.nu m k) hb (D.first m) (D.other m k)
    (D.first_smooth m) (D.other_smooth m k) (D.norm_pos m k) (D.orth_first m k hk)

theorem actual_disk_sector_energy_nonnegative_label (B beta:ℝ) (D:ActualRegularDiskRadialSpectrum beta) (m k:ℕ):
    actualGeneralDiskSectorEnergy B beta D ((m:ℤ),k)=B+2*B*D.nu m k:=by
  simp [actualGeneralDiskSectorEnergy]

theorem actual_disk_sector_target_le_threeB (B:ℝ) (hB:0<B) (beta:ℝ)
    (D:ActualRegularDiskRadialSpectrum beta) (n:ℕ) (hn:0<n) (hb:(n:ℝ)≤beta):
    B+2*B*D.nu (n-1) 0≤3*B:=by
  have hnEq:n-1+1=n:=Nat.sub_add_cancel hn
  have hnode:actualDiskNode (n-1)≤beta:=by
    unfold actualDiskNode
    have hcast:((n-1:ℕ):ℝ)+1=(n:ℝ):=by exact_mod_cast hnEq
    linarith
  have h:=mul_le_mul_of_nonneg_left (actual_disk_sector_first_le_one beta D (n-1) hnode) (show 0≤2*B by positivity)
  linarith

theorem actual_disk_sector_first_bounded (B:ℝ) (hB:0<B) (beta:ℝ) (hb0:0<beta)
    (D:ActualRegularDiskRadialSpectrum beta) (n:ℕ) (m:Fin n):
    actualGeneralDiskSectorEnergy B beta D ((m.val:ℤ),0)≤B+2*B*D.nu (n-1) 0:=by
  rw [actual_disk_sector_energy_nonnegative_label]
  have hm:m.val≤n-1:=by have h:=m.isLt;omega
  have h: D.nu m.val 0≤D.nu (n-1) 0:=(actual_disk_sector_first_strict_mono beta hb0 D).monotone hm
  linarith [mul_le_mul_of_nonneg_left h (show 0≤2*B by positivity)]

/-- Every sector level outside the first n nonnegative first radial
labels is strictly above the target. Excited radial levels and
negative labels are handled separately, so multiplicities are not
discarded or silently ordered by an asymptotic approximation. -/
theorem actual_disk_sector_outside_strict (B:ℝ) (hB:0<B) (beta:ℝ)
    (D:ActualRegularDiskRadialSpectrum beta) (n:ℕ) (hn:0<n) (hb:(n:ℝ)≤beta)
    (j:ℤ×ℕ) (hj:¬∃ m:Fin n,j=((m.val:ℤ),0)):
    B+2*B*D.nu (n-1) 0<actualGeneralDiskSectorEnergy B beta D j:=by
  have hb0:0<beta:=lt_of_lt_of_le (by exact_mod_cast hn) hb
  obtain ⟨m,k⟩:=j
  cases m with
  | ofNat m =>
    rw [show Int.ofNat m=(m:ℤ) from rfl,actual_disk_sector_energy_nonnegative_label]
    by_cases hm:m<n
    · have hk:k≠0:=by intro h; apply hj; exact ⟨⟨m,hm⟩,by simp [h]⟩
      have hnode:actualDiskNode m≤beta:=by
        unfold actualDiskNode
        have hh:m+1≤n:=by omega
        have hcast:((m:ℝ)+1)≤(n:ℝ):=by exact_mod_cast hh
        linarith
      have hHigher:=actual_disk_sector_higher_gt_one beta D m k hnode hk
      have hTarget:=actual_disk_sector_target_le_threeB B hB beta D n hn hb
      have h:=mul_lt_mul_of_pos_left hHigher (show 0<2*B by positivity)
      linarith
    · have hm':n-1<m:=by omega
      have hFirst: D.nu (n-1) 0<D.nu m 0:=actual_disk_sector_first_strict_mono beta hb0 D hm'
      have hRad:=D.radial_order m (Nat.zero_le k)
      have h:=mul_lt_mul_of_pos_left (hFirst.trans_le hRad) (show 0<2*B by positivity)
      linarith
  | negSucc m =>
    simp only [actualGeneralDiskSectorEnergy,Int.negSucc_lt_zero,if_true,Int.natAbs_negSucc]
    have hTarget:=actual_disk_sector_target_le_threeB B hB beta D n hn hb
    have hp:=D.pos (m+1) k
    have hShift:2*B≤2*B*((m+1:ℕ):ℝ):=by
      have hh:(1:ℝ)≤((m+1:ℕ):ℝ):=by exact_mod_cast (by omega:1≤m+1)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hh (show 0≤2*B by positivity)
    have hP:0<2*B*D.nu (m+1) k:=by positivity
    linarith

theorem actual_disk_sector_below_target_label (B:ℝ) (hB:0<B) (beta:ℝ)
    (D:ActualRegularDiskRadialSpectrum beta) (n:ℕ) (hn:0<n) (hb:(n:ℝ)≤beta)
    (j:ℤ×ℕ) (h:actualGeneralDiskSectorEnergy B beta D j < B+2*B*D.nu (n-1) 0):
    ∃ m:Fin (n-1),j=((m.val:ℤ),0):=by
  have hgood:∃ m:Fin n,j=((m.val:ℤ),0):=by
    by_contra hn'
    exact (not_lt_of_ge h.le) (actual_disk_sector_outside_strict B hB beta D n hn hb j hn')
  obtain ⟨m,hm⟩:=hgood
  have hval:m.val<n-1:=by
    by_contra! hh
    have he:m.val=n-1:=by have h:=m.isLt;omega
    rw [hm,actual_disk_sector_energy_nonnegative_label,he] at h
    exact (lt_irrefl _) h
  exact ⟨⟨m.val,hval⟩,hm⟩

/-- The actual sorted disk nth value at beta≥n, in zero-based
spectral enumeration. Counting the first n distinct labels is
internal, with the separated spectral realization an explicit
external input. -/
theorem actual_general_sorted_disk_value (B:ℝ) (hB:0<B) (beta:ℝ)
    (D:ActualGeneralDiskSpectrum B beta) (n:ℕ) (hn:0<n) (hb:(n:ℝ)≤beta):
    actualGeneralSortedDiskValue B beta D (n-1)=B+2*B*D.nu (n-1) 0:=by
  let target:=B+2*B*D.nu (n-1) 0
  have hb0:0<beta:=lt_of_lt_of_le (by exact_mod_cast hn) hb
  apply le_antisymm
  · by_contra! hh
    have hmap(i:Fin n):D.order_index.symm ((i.val:ℤ),0)<n-1:=by
      by_contra! h
      have hm:=D.ordered h
      change actualGeneralSortedDiskValue B beta D (n-1)≤actualGeneralDiskSectorEnergy B beta
        D.toActualRegularDiskRadialSpectrum (D.order_index (D.order_index.symm ((i.val:ℤ),0))) at hm
      rw [D.order_index.apply_symm_apply] at hm
      have hBound:=actual_disk_sector_first_bounded B hB beta hb0 D.toActualRegularDiskRadialSpectrum n i
      exact (not_lt_of_ge (hm.trans hBound)) hh
    let f(i:Fin n):Fin (n-1):=⟨D.order_index.symm ((i.val:ℤ),0),hmap i⟩
    have hi:Function.Injective f:=by
      intro i j h
      have hh:D.order_index.symm ((i.val:ℤ),0)=D.order_index.symm ((j.val:ℤ),0):=congrArg Fin.val h
      have h':((i.val:ℤ),0)=((j.val:ℤ),0):=D.order_index.symm.injective hh
      apply Fin.ext
      have hInt:(i.val:ℤ)=(j.val:ℤ):=congrArg Prod.fst h'
      exact_mod_cast hInt
    have hh:=Fintype.card_le_of_injective f hi
    simp only [Fintype.card_fin] at hh
    omega
  · by_contra! hh
    have hmap(i:Fin n):∃ j:Fin (n-1),D.order_index i.val=((j.val:ℤ),0):=by
      have hi:i.val≤n-1:=by have h:=i.isLt;omega
      have hm:=D.ordered hi
      change actualGeneralDiskSectorEnergy B beta D.toActualRegularDiskRadialSpectrum (D.order_index i.val)≤
        actualGeneralSortedDiskValue B beta D (n-1) at hm
      exact actual_disk_sector_below_target_label B hB beta D.toActualRegularDiskRadialSpectrum n hn hb _
        (hm.trans_lt hh)
    choose f hf using hmap
    have hi:Function.Injective f:=by
      intro i j h
      apply Fin.ext
      apply D.order_index.injective
      rw [hf i,hf j,h]
    have hh:=Fintype.card_le_of_injective f hi
    simp only [Fintype.card_fin] at hh
    omega

/-- General manuscript comparison relative to the explicit ordinary
analytic radial spectral/ODE realization and the annular form spectrum.
The sorted disk equality is a theorem, not an assumed comparison;
both domains have exact area one. -/
theorem actual_general_baur_counterexample_relative_spectra (n:ℕ) (hn:3≤n) (B:ℝ)
    (hB:0<B) (hfield:(2*Real.pi)*(n:ℝ)≤B)
    (A:ActualGeneralRadialBranchFamily n (B/(2*Real.pi)))
    (D:ActualGeneralDiskSpectrum B (B/(2*Real.pi)))
    (hMatch:∀ m,D.nu m 0=A.nu m (B/(2*Real.pi))):
    ∀ᶠ α in 𝓝[>] (0:ℝ),∀ S:ActualGenericAnnularSpectralForm B (actualRadius B α) (actualRadius B (B/(2*Real.pi)+α)),
      (volume:Measure ℂ).real (actualAnnulus (actualRadius B α) (actualRadius B (B/(2*Real.pi)+α)))=1∧
      (volume:Measure ℂ).real (actualGeneralDiskDomain B (B/(2*Real.pi)))=1∧
      S.lam (n-1)<actualGeneralSortedDiskValue B (B/(2*Real.pi)) D (n-1):=by
  have hb:(n:ℝ)≤B/(2*Real.pi):=(le_div_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hfield)
  have hSort:=actual_general_sorted_disk_value B hB _ D n (by omega) hb
  rw [hMatch] at hSort
  exact actual_general_baur_counterexample_relative_sorted_disk n hn B hB hfield A _ hSort

#print axioms BaurAnnulus.actual_disk_sector_first_strict_mono
#print axioms BaurAnnulus.actual_disk_sector_first_le_one
#print axioms BaurAnnulus.actual_disk_sector_higher_gt_one
#print axioms BaurAnnulus.actual_disk_sector_energy_nonnegative_label
#print axioms BaurAnnulus.actual_disk_sector_target_le_threeB
#print axioms BaurAnnulus.actual_disk_sector_first_bounded
#print axioms BaurAnnulus.actual_disk_sector_outside_strict
#print axioms BaurAnnulus.actual_disk_sector_below_target_label
#print axioms BaurAnnulus.actual_general_sorted_disk_value
#print axioms BaurAnnulus.actual_general_baur_counterexample_relative_spectra
end BaurAnnulus
