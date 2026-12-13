import ChaplyginBlowup.ProfileGeometryTotalJetReadout
import ChaplyginBlowup.SoundProfileSpatialProductMixedWeight

/-! Recover the scalar longitudinal coefficient from the same measured
acoustic profile by the dual of its phase vector. -/

noncomputable section

open Set Finset MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

set_option maxHeartbeats 4200000 in
theorem profile_phaseDual_totalJetBound {T a r : ℝ} (hT : 0 < T) (b : SpaceTime → Space)
    (N : ℕ) (Hb Hi : ℕ → ℝ) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hHb : ∀ j, 0 ≤ Hb j) (hHi : ∀ j, 0 ≤ Hi j) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let inv (z : SpaceTime) := (⟪b z,b z⟫:ℝ)⁻¹
    let D (z : SpaceTime) := inv z • toDual ℝ Space (b z)
    ContDiffOn ℝ ∞ b S → (∀ z ∈ S, b z ≠ 0) →
    ProfileTotalJetBound T b N 0 a r Hb → ProfileTotalJetBound T inv N 0 a r Hi →
    ContDiffOn ℝ ∞ D S ∧ (∀ z ∈ S, D z (b z) = 1) ∧
    ProfileTotalJetBound T D N 0 a r (fun k => ∑ j ∈ range (k+1), 3*(Hi j*Hb (k-j))) := by
  intro S inv D hb hNz hB hI
  have hInner (z : SpaceTime) (hz : z ∈ S) : (⟪b z,b z⟫:ℝ) ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (hNz z hz))
  have hi : ContDiffOn ℝ ∞ inv S := (hb.inner ℝ hb).inv hInner
  let L := (toDual ℝ Space).toContinuousLinearEquiv.toContinuousLinearMap
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun x => by
    rw [one_mul]
    exact ((toDual ℝ Space).norm_map x).le
  let B : ℝ →L[ℝ] Space →L[ℝ] Space := lsmul ℝ ℝ
  have hCap : ‖B‖ ≤ 1 := B.opNorm_le_bound zero_le_one fun x => by
    rw [one_mul]
    exact (B x).opNorm_le_bound (norm_nonneg _) fun y => by
      change ‖x • y‖ ≤ ‖x‖*‖y‖
      rw [norm_smul]
  have hEq : D = L ∘ fun z => inv z • b z := by
    funext z
    exact (L.map_smul (inv z) (b z)).symm
  refine ⟨?_,?_,?_⟩
  · rw [hEq]
    exact L.contDiff.comp_contDiffOn (hi.smul hb)
  · intro z hz
    change (⟪b z,b z⟫:ℝ)⁻¹ * ((toDual ℝ Space (b z)) (b z)) = 1
    rw [show (toDual ℝ Space (b z)) (b z) = ⟪b z,b z⟫ from rfl, inv_mul_cancel₀ (hInner z hz)]
  · let C (k : ℕ) := ∑ j ∈ range (k+1), 3*(Hi j*Hb (k-j))
    have hC (k : ℕ) : 0 ≤ C k := sum_nonneg (fun j _ => mul_nonneg (by norm_num) (mul_nonneg (hHi j) (hHb _)))
    have hProd : ProfileTotalJetBound T (fun z => inv z • b z) N 0 a r C :=
      ProfileTotalJetBound.bilinear hT B hCap ha hr hHi hHb hi hb hI hB
    rw [hEq]
    exact (hProd.map hT L (hi.smul hb)).mono_budget hr (fun j _ => mul_le_of_le_one_left (hC j) hL)

set_option maxHeartbeats 5200000 in
theorem profile_longitudinalScalar_mixedWord_le_of_dual {T a r : ℝ} (hT : 0 < T)
    {ν : Measure (Space × ℝ)} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (b : SpaceTime → Space) (L : SpaceTime → Space →L[ℝ] ℝ)
    (U : SoundProfile) (ell σ : SpaceTime × ℝ → ℝ) (t : Icc (0:ℝ) T) (m k : ℕ) (q : ℝ)
    (C H : ℕ → ℝ) (ha : 0 ≤ a) (hr : 0 ≤ r) (hC : ∀ j, 0 ≤ C j) (hH : ∀ j, 0 ≤ H j) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let Λ := Icc (0:ℝ) T ×ˢ (univ : Set (Space × ℝ))
    let d := transverseLabelAngleAxis
    let ell' (z : ℝ × (Space × ℝ)) := ell ((z.1,z.2.1),z.2.2)
    ContDiffOn ℝ ∞ L S → ContDiffOn ℝ ∞ U Ω →
    (∀ z ∈ S, L z (b z) = 1) → (U = fun z => (ell z • b z.1,σ z)) →
    ProfileTotalJetBound T L k 0 a r C →
    (∀ j ≤ k, ∀ l ≤ m, let u := profileSlabTimeWordJet d q (profileSoundFibre U) j t l
      MemLp u p ν ∧ lpNorm u p ν ≤ H j*weight (l+j) a (2*r)) →
    let u := profileSlabTimeWordJet d q ell' k t m
    ContDiffOn ℝ ∞ ell' Λ ∧ MemLp u p ν ∧
      lpNorm u p ν ≤ (∑ j ∈ range (k+1), 3*C j*H (k-j))*weight (m+k) a (2*r) := by
  intro S Ω Λ d ell' hL hU hDual hPol hCL hP u
  let V := WithLp.sndL 2 ℝ ℝ Space
  let B := (compL ℝ AcousticFibre Space ℝ).flip V
  let label (z : ℝ × (Space × ℝ)) : SpaceTime := (z.1,z.2.1)
  let F := L ∘ label
  let Z := profileSoundFibre U
  let P (z : ℝ × (Space × ℝ)) := B (F z) (Z z)
  have hN : ‖V‖ ≤ 1 := V.opNorm_le_bound zero_le_one fun x => by
    change ‖x.snd‖ ≤ 1*‖x‖
    simpa only [one_mul] using WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) x
  have hB : ‖B‖ ≤ 1 := B.opNorm_le_bound zero_le_one fun D => by
    change ‖D.comp V‖ ≤ 1*‖D‖
    rw [one_mul]
    exact (D.opNorm_comp_le V).trans (mul_le_of_le_one_right (norm_nonneg _) hN)
  have hF : ContDiffOn ℝ ∞ F Λ := hL.comp
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn (fun _ hz => ⟨hz.1,mem_univ _⟩)
  have hZ : ContDiffOn ℝ ∞ Z Λ := profileSoundFibre_contDiffOn hU
  have hRead : EqOn ell' P Λ := by
    intro z hz
    have h := congrFun hPol ((z.1,z.2.1),z.2.2)
    change ell ((z.1,z.2.1),z.2.2) = L (z.1,z.2.1) (U ((z.1,z.2.1),z.2.2)).fst
    change U ((z.1,z.2.1),z.2.2) = (ell ((z.1,z.2.1),z.2.2) • b (z.1,z.2.1), σ ((z.1,z.2.1),z.2.2)) at h
    rw [h,map_smul,hDual _ ⟨hz.1,mem_univ _⟩,smul_eq_mul,mul_one]
  have hPdiff : ContDiffOn ℝ ∞ P Λ := (B.contDiff.comp_contDiffOn hF).clm_apply hZ
  have hSlice : profileSlabTimeSlice T ell' k t = profileSlabTimeSlice T P k t := by
    funext x
    exact iteratedDerivWithin_congr (fun s hs => hRead (show (s,x) ∈ Λ from ⟨hs,mem_univ _⟩)) t.property
  have hJet : u = profileSlabTimeWordJet d q P k t m := by
    funext x
    change q • orderedWordJet d (profileSlabTimeSlice T ell' k t) x m =
      q • orderedWordJet d (profileSlabTimeSlice T P k t) x m
    rw [hSlice]
  have hCoeff := hCL.labelAngleLift hT hr hC hL
  have h := memLp_and_lpNorm_profileSlabTimeWordJet_bilinear_le_totalWeight hT hp d B F Z t m k 0 0 q ha
    (by positivity : 0 ≤ 2*r) C H hF hZ (fun j _ => hC j) (fun j _ => hH j)
    (fun j hj l _ x => hCoeff t j hj x l)
    (fun j hj l hl => by simpa only [Nat.add_zero] using hP j hj l hl)
  rw [hJet]
  refine ⟨hPdiff.congr hRead,h.1,h.2.trans ?_⟩
  simp only [Nat.add_zero]
  apply mul_le_mul_of_nonneg_right _ (by unfold weight; positivity)
  apply sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (hC j) hB) (by norm_num)) (hH (k-j))

end ChaplyginBlowup.Acoustic
