import ChaplyginBlowup.ProfileTimeSpaceCommutation
import ChaplyginBlowup.DerivativeWeightFrameDifferential

/-! Pointwise bounds for the actual closed-slab time derivatives and
their spatial Fréchet derivatives. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Ray

open DerivativeWeight

variable {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

def profileSlabTimeSlice (T : ℝ) (u : ℝ × D → E) (k : ℕ) (t : Icc (0:ℝ) T) (x : D) : E :=
  iteratedDerivWithin k (fun s => u (s,x)) (Icc 0 T) t

def ProfileMixedJetBound (T : ℝ) (u : ℝ × D → E) (N : ℕ) (a r H : ℝ) : Prop :=
  ∀ (t : Icc (0:ℝ) T) k, k ≤ N → ∀ x m,
    ‖iteratedFDeriv ℝ m (profileSlabTimeSlice T u k t) x‖ ≤ H*weight m a r

theorem profileSlabTimeSlice_contDiff {T : ℝ} (hT : 0 < T) {u : ℝ × D → E}
    (hu : ContDiffOn ℝ ∞ u (Icc (0:ℝ) T ×ˢ (univ : Set D))) (k : ℕ) (t : Icc (0:ℝ) T) :
    ContDiff ℝ ∞ (profileSlabTimeSlice T u k t) := contDiffOn_univ.mp
  ((profile_timeJet_contDiffOn_closedSlab hT isOpen_univ hu k).comp
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨t.property,mem_univ _⟩))

theorem ProfileMixedJetBound.mono {T a a' r r' H H' : ℝ} {N N' : ℕ} {u : ℝ × D → E}
    (hu : ProfileMixedJetBound T u N a r H) (hN : N' ≤ N) (hr : 0 ≤ r)
    (hH : 0 ≤ H) (ha' : a ≤ a') (hr' : r ≤ r') (hH' : H ≤ H') : ProfileMixedJetBound T u N' a' r' H' := by
  intro t k hk x m
  refine (hu t k (hk.trans hN) x m).trans ?_
  have hW : weight m a r ≤ weight m a' r' := by
    unfold weight
    have hr₁ := hr.trans hr'
    gcongr
  exact mul_le_mul hH' hW (by unfold weight; positivity) (hH.trans hH')

theorem profileMixedJetBound_zero_iff {T a r H : ℝ} {u : ℝ × D → E} :
    ProfileMixedJetBound T u 0 a r H ↔
      ∀ (t : Icc (0:ℝ) T) x m, ‖iteratedFDeriv ℝ m (fun y => u (t,y)) x‖ ≤ H*weight m a r := by
  have hZero (t : Icc (0:ℝ) T) : profileSlabTimeSlice T u 0 t = fun y => u (t,y) := by
    funext y
    simp only [profileSlabTimeSlice,iteratedDerivWithin_zero]
  constructor
  · intro h t x m
    rw [← hZero t]
    exact h t 0 le_rfl x m
  · intro h t k hk x m
    change ‖iteratedFDeriv ℝ m (profileSlabTimeSlice T u k t) x‖ ≤ H*weight m a r
    rw [Nat.eq_zero_of_le_zero hk,hZero]
    exact h t x m

theorem profileSlabTimeSlice_map {T : ℝ} (hT : 0 < T) (L : E →L[ℝ] F) {u : ℝ × D → E}
    (hu : ContDiffOn ℝ ∞ u (Icc (0:ℝ) T ×ˢ (univ : Set D))) (k : ℕ) (t : Icc (0:ℝ) T) :
    profileSlabTimeSlice T (L ∘ u) k t = L ∘ profileSlabTimeSlice T u k t := by
  funext x
  let I := Icc (0:ℝ) T
  have hSlice : ContDiffOn ℝ ∞ (fun s => u (s,x)) I :=
    hu.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hs => ⟨hs,mem_univ _⟩)
  have hk : (k:ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl k
  have he := L.iteratedFDerivWithin_comp_left (hSlice t t.property) (uniqueDiffOn_Icc hT) t.property hk
  exact congrArg (fun A => A (fun _ : Fin k => (1:ℝ))) he

theorem ProfileMixedJetBound.map {T a r H : ℝ} (hT : 0 < T) (L : E →L[ℝ] F) {N : ℕ} {u : ℝ × D → E}
    (hu : ContDiffOn ℝ ∞ u (Icc (0:ℝ) T ×ˢ (univ : Set D))) (h : ProfileMixedJetBound T u N a r H) :
    ProfileMixedJetBound T (L ∘ u) N a r (‖L‖*H) := by
  intro t k hk x m
  rw [profileSlabTimeSlice_map hT L hu]
  have hSm := profileSlabTimeSlice_contDiff hT hu k t
  have hm : (m:ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  rw [L.iteratedFDeriv_comp_left hSm.contDiffAt hm]
  exact (L.norm_compContinuousMultilinearMap_le _).trans
    ((mul_le_mul_of_nonneg_left (h t k hk x m) (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)

theorem ProfileMixedJetBound.spatialDifferential {T a r H : ℝ} (hT : 0 < T) {N : ℕ} {u : ℝ × D → E}
    (hu : ContDiffOn ℝ ∞ u (Icc (0:ℝ) T ×ˢ (univ : Set D))) (h : ProfileMixedJetBound T u N a r H) :
    ∀ (t : Icc (0:ℝ) T) k, k ≤ N → ∀ x m,
    ‖iteratedFDeriv ℝ m (profileSlabTimeSlice T (fun z : ℝ × D => fderiv ℝ (fun y => u (z.1,y)) z.2) k t) x‖ ≤
      H*weight (m+1) a r := by
  intro t k hk x m
  have he : profileSlabTimeSlice T (fun z : ℝ × D => fderiv ℝ (fun y => u (z.1,y)) z.2) k t =
      fderiv ℝ (profileSlabTimeSlice T u k t) := funext fun y =>
    (profile_timeJet_spatialSliceDerivative hT isOpen_univ hu k).2 (x := (t,y)) ⟨t.property,mem_univ _⟩
  rw [he]
  have hSm := profileSlabTimeSlice_contDiff hT hu k t
  have hGrad := (norm_iteratedFDerivWithin_precomp_fderiv_le isOpen_univ (mem_univ x) _ hSm.contDiffOn
     (ContinuousLinearMap.id ℝ D)).2 m
  have hb : ‖iteratedFDeriv ℝ m (fderiv ℝ (profileSlabTimeSlice T u k t)) x‖ ≤
      ‖iteratedFDeriv ℝ (m+1) (profileSlabTimeSlice T u k t) x‖ := by
    simpa only [comp_id,norm_id_le,iteratedFDerivWithin_univ] using
      hGrad.trans (mul_le_of_le_one_left (norm_nonneg _) (norm_id_le (𝕜 := ℝ) (E := D)))
  exact hb.trans (h t k hk x (m+1))

theorem profileMixedJetBound_succ_of_rate {T a r H : ℝ} (hT : 0 < T) {N : ℕ} {u v : ℝ × D → E}
    (hRate : ∀ (t : Icc (0:ℝ) T) x, HasDerivWithinAt (fun s => u (s,x)) (v (t,x)) (Icc 0 T) (t:ℝ))
    (hu : ProfileMixedJetBound T u 0 a r H) (hv : ProfileMixedJetBound T v N a r H) :
    ProfileMixedJetBound T u (N+1) a r H := by
  intro t k hk x m
  cases k with
  | zero => exact hu t 0 le_rfl x m
  | succ k =>
    have hEq : profileSlabTimeSlice T u (k+1) t = profileSlabTimeSlice T v k t := by
      funext y
      unfold profileSlabTimeSlice
      rw [iteratedDerivWithin_succ']
      apply iteratedDerivWithin_congr _ t.property
      intro s hs
      exact (hRate ⟨s,hs⟩ y).derivWithin (uniqueDiffOn_Icc hT s hs)
    rw [hEq]
    exact hv t k (Nat.le_of_succ_le_succ hk) x m

end ChaplyginBlowup.Ray
