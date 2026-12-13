import ChaplyginBlowup.ProfileTotalJetRates

/-! Sum and compose operator-valued jets with the actual closed-slab
time slices and the same total derivative order. -/

noncomputable section

open Set Finset ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Ray

open DerivativeWeight

variable {D E F G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem ProfileTotalJetBound.add {T a r : ℝ} (hT : 0 < T) {N p : ℕ} {H K : ℕ → ℝ} {u v : ℝ × D → E}
    (hu : ContDiffOn ℝ ∞ u (Icc (0:ℝ) T ×ˢ (univ : Set D)))
    (hv : ContDiffOn ℝ ∞ v (Icc (0:ℝ) T ×ˢ (univ : Set D)))
    (hU : ProfileTotalJetBound T u N p a r H) (hV : ProfileTotalJetBound T v N p a r K) :
    ProfileTotalJetBound T (fun z => u z+v z) N p a r (fun k => H k+K k) := by
  intro t k hk x m
  let I := Icc (0:ℝ) T
  have hSlice : profileSlabTimeSlice T (fun z => u z+v z) k t =
      profileSlabTimeSlice T u k t + profileSlabTimeSlice T v k t := by
    funext y
    have hMap : MapsTo (fun s : ℝ => (s,y)) I (I ×ˢ (univ : Set D)) := fun _ hs => ⟨hs,mem_univ _⟩
    have hc : ContDiffOn ℝ ∞ (fun s : ℝ => (s,y)) I := (contDiff_id.prodMk contDiff_const).contDiffOn
    have hN : (k:ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl k
    exact iteratedDerivWithin_fun_add t.property (uniqueDiffOn_Icc hT)
      ((hu.comp hc hMap).of_le hN t t.property) ((hv.comp hc hMap).of_le hN t t.property)
  rw [hSlice]
  have hm : (m:ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  rw [iteratedFDeriv_add_apply ((profileSlabTimeSlice_contDiff hT hu k t).of_le hm).contDiffAt
    ((profileSlabTimeSlice_contDiff hT hv k t).of_le hm).contDiffAt]
  exact (norm_add_le _ _).trans ((add_le_add (hU t k hk x m) (hV t k hk x m)).trans_eq (add_mul _ _ _).symm)

theorem ProfileTotalJetBound.clm_comp {T a r : ℝ} (hT : 0 < T) {N p q : ℕ} {H K : ℕ → ℝ}
    {u : ℝ × D → F →L[ℝ] G} {v : ℝ × D → E →L[ℝ] F}
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hH : ∀ j, 0 ≤ H j) (hK : ∀ j, 0 ≤ K j)
    (hu : ContDiffOn ℝ ∞ u (Icc (0:ℝ) T ×ˢ (univ : Set D)))
    (hv : ContDiffOn ℝ ∞ v (Icc (0:ℝ) T ×ˢ (univ : Set D)))
    (hU : ProfileTotalJetBound T u N p a r H) (hV : ProfileTotalJetBound T v N q a r K) :
    ProfileTotalJetBound T (fun z => (u z).comp (v z)) N (p+q) a r
      (fun k => ∑ j ∈ range (k+1), 3*(H j*K (k-j))) :=
  ProfileTotalJetBound.bilinear hT (compL ℝ E F G) (norm_compL_le ℝ E F G) ha hr hH hK hu hv hU hV

theorem ProfileTotalJetBound.clm_apply {T a r : ℝ} (hT : 0 < T) {N p q : ℕ} {H K : ℕ → ℝ}
    {u : ℝ × D → E →L[ℝ] F} {v : ℝ × D → E}
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hH : ∀ j, 0 ≤ H j) (hK : ∀ j, 0 ≤ K j)
    (hu : ContDiffOn ℝ ∞ u (Icc (0:ℝ) T ×ˢ (univ : Set D)))
    (hv : ContDiffOn ℝ ∞ v (Icc (0:ℝ) T ×ˢ (univ : Set D)))
    (hU : ProfileTotalJetBound T u N p a r H) (hV : ProfileTotalJetBound T v N q a r K) :
    ProfileTotalJetBound T (fun z => u z (v z)) N (p+q) a r
      (fun k => ∑ j ∈ range (k+1), 3*(H j*K (k-j))) := by
  let B : (E →L[ℝ] F) →L[ℝ] E →L[ℝ] F := (ContinuousLinearMap.apply ℝ F).flip
  have hB : ‖B‖ ≤ 1 := B.opNorm_le_bound zero_le_one fun M => by
    refine (B M).opNorm_le_bound (by positivity) fun x => ?_
    simpa only [B,flip_apply,apply_apply,one_mul] using M.le_opNorm x
  exact ProfileTotalJetBound.bilinear hT B hB ha hr hH hK hu hv hU hV

end ChaplyginBlowup.Ray
