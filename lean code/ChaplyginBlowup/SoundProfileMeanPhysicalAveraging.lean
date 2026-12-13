import ChaplyginBlowup.SoundProfileIntegrandMixedWeight
import ChaplyginBlowup.ClosedProfileMeanOrderedAngularAverage
import ChaplyginBlowup.ProfileAngularMeanNorm

/-! Read the actual mean force in the physical density before spatial
conjugation. Angular averaging preserves the same mixed derivative and
introduces no angular derivative or extra factor in the period norm. -/

noncomputable section

open Set Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray Angle

set_option maxHeartbeats 3700000 in
theorem profileSlabTimeSlice_angularAverage_eq {T p : ℝ}
    (hT : 0 < T) (hp : 0 ≤ p) (F : ℝ × (Space × ℝ) → AcousticFibre)
    (hF : ContDiffOn ℝ ∞ F (Icc (0:ℝ) T ×ˢ (univ : Set (Space × ℝ))))
    (k : ℕ) (t : Icc (0:ℝ) T) (x : Space) :
    profileSlabTimeSlice T (fun z : SpaceTime => averageOf p (fun θ => F (z.1,(z.2,θ)))) k t x =
      averageOf p (fun θ => profileSlabTimeSlice T F k t (x,θ)) := by
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set ℝ)
  let U (z : ℝ × ℝ) := F (z.1,(x,z.2))
  have hLift : ContDiff ℝ ∞ (fun z : ℝ × ℝ => (z.1,(x,z.2))) :=
    contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
  have hU : ContDiffOn ℝ ∞ U S :=
    hF.comp hLift.contDiffOn (fun _ hz => ⟨hz.1,mem_univ _⟩)
  induction k generalizing t with
  | zero => simp only [profileSlabTimeSlice,iteratedDerivWithin_zero]
  | succ k ih =>
    let V (z : ℝ × ℝ) := iteratedDerivWithin k (fun s => U (s,z.2)) I z.1
    let g (s : ℝ) := averageOf p (fun θ => V (s,θ))
    have hV : ContDiffOn ℝ ∞ V S := profile_timeJet_contDiffOn_closedSlab hT isOpen_univ hU k
    have hEq : EqOn (iteratedDerivWithin k (fun s => averageOf p (fun θ => F (s,(x,θ)))) I) g I :=
      fun s hs => ih ⟨s,hs⟩
    change iteratedDerivWithin (k+1) (fun s => averageOf p (fun θ => F (s,(x,θ)))) I t =
      averageOf p (fun θ => iteratedDerivWithin (k+1) (fun s => U (s,θ)) I t)
    rw [iteratedDerivWithin_succ,derivWithin_congr hEq (hEq t.property),← fderivWithin_derivWithin]
    rw [averageOf_fderivWithin_apply (convex_Icc _ _) (uniqueDiffOn_Icc hT) hp hV t.property]
    apply congrArg (averageOf p)
    funext θ
    have hPath : HasDerivWithinAt (fun s : ℝ => (s,θ)) (1,0) I t :=
      (hasDerivAt_id (t:ℝ)).hasDerivWithinAt.prodMk (hasDerivWithinAt_const (t:ℝ) I θ)
    have hD := ((hV.differentiableOn (by simp)) (t,θ) ⟨t.property,mem_univ θ⟩).hasFDerivWithinAt
    have hs := hD.comp_hasDerivWithinAt (t:ℝ) hPath
      (show MapsTo (fun s : ℝ => (s,θ)) I S from fun s hs => ⟨hs,mem_univ θ⟩)
    rw [iteratedDerivWithin_succ]
    exact (hs.derivWithin (uniqueDiffOn_Icc hT t t.property)).symm

/-- The slots in the cylindrical array selected by purely spatial
coordinate derivatives. -/
def profileSpatialAngleAxis (i : Fin 3) : Space × ℝ :=
  (axis i,0)

theorem norm_profileSpatialAngleWordJet_le (u : Space × ℝ → AcousticFibre) (z : Space × ℝ) (l : ℕ) :
    ‖orderedWordJet profileSpatialAngleAxis u z l‖ ≤
      ‖orderedWordJet transverseLabelAngleAxis u z l‖ := by
  let e : (Fin l → Fin 3) ↪ (Fin l → Fin 4) :=
    ⟨fun w => Fin.castSucc ∘ w,fun v w h => funext fun i => Fin.castSucc_injective 3 (congrFun h i)⟩
  let J := orderedWordJet transverseLabelAngleAxis u z l
  have hWord (w : Fin l → Fin 3) : (orderedWordJet profileSpatialAngleAxis u z l) w = J (e w) := by
    change orderedDerivative (List.ofFn (profileSpatialAngleAxis ∘ w)) u z =
      orderedDerivative (List.ofFn (transverseLabelAngleAxis ∘ (Fin.castSucc ∘ w))) u z
    congr 1
    apply congrArg List.ofFn
    funext i
    simp only [Function.comp_apply,profileSpatialAngleAxis,transverseLabelAngleAxis,Fin.lastCases_castSucc]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  simp_rw [hWord]
  rw [← Finset.sum_map (f := fun w => ‖J w‖^2) (s := univ) (e := e)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

set_option maxHeartbeats 3500000 in
theorem orderedWordJet_angularAverage_eq {p : ℝ} (hp : 0 ≤ p)
    (u : Space × ℝ → AcousticFibre) (hu : ContDiff ℝ ∞ u) (l : ℕ) (x : Space) :
    orderedWordJet axis (fun y => averageOf p (fun θ => u (y,θ))) x l =
      averageOf p (fun θ => orderedWordJet profileSpatialAngleAxis u (x,θ) l) := by
  let A := fun θ => orderedWordJet profileSpatialAngleAxis u (x,θ) l
  have hc : Continuous A := by
    have hAll : Continuous (fun z => orderedWordJet profileSpatialAngleAxis u z l) := by
      simpa only [one_smul] using continuous_orderedWordJet_smul profileSpatialAngleAxis 1 hu l
    exact hAll.comp (continuous_const.prodMk continuous_id)
  apply PiLp.ext
  intro w
  let L : FiniteL2Array (Fin l → Fin 3) AcousticFibre →L[ℝ] AcousticFibre :=
    PiLp.proj 2 (fun _ : Fin l → Fin 3 => AcousticFibre) w
  let d := List.ofFn (axis ∘ w)
  have hL : L (averageOf p A) = averageOf p (fun θ => L (A θ)) := by
    unfold averageOf
    rw [L.intervalIntegral_comp_comm (hc.intervalIntegrable _ _),map_smul]
  have h := orderedDerivativeWithin_averageOf (S := (univ : Set Space)) convex_univ uniqueDiffOn_univ
    hp (by simpa only [univ_prod_univ] using hu.contDiffOn) d (mem_univ x)
  have hBase := orderedDerivativeWithin_eqOn_open isOpen_univ (Subset.rfl (s := (univ : Set Space))) d
    (fun y => averageOf p (fun θ => u (y,θ))) (mem_univ x)
  rw [hBase] at h
  change orderedDerivative d (fun y => averageOf p (fun θ => u (y,θ))) x =
    L (averageOf p A)
  rw [hL,h]
  apply congrArg (averageOf p)
  funext θ
  rw [univ_prod_univ,orderedDerivativeWithin_eqOn_open isOpen_univ Subset.rfl _ _ (mem_univ (x,θ))]
  change orderedDerivative (d.map fun e => (e,0)) u (x,θ) =
    orderedDerivative (List.ofFn (profileSpatialAngleAxis ∘ w)) u (x,θ)
  simp only [d,List.map_ofFn,Function.comp_def,profileSpatialAngleAxis]

set_option maxHeartbeats 4400000 in
/-- The actual signed mean source in the physical density. The same
cylindrical derivative on the right loses only its angular slots. -/
theorem closedMeanSource_physicalMixedWord_bounds_of_integrand {T p : ℝ} (hT : 0 < T) (hp : 0 < p)
    {n : ℕ} (hn : 1 ≤ n) {b : SpaceTime → Space} {V : ℕ → SoundProfile} {G : SpaceTime → SoundState}
    {μ : Measure Space} [SFinite μ] (k l : ℕ) (t : Icc (0:ℝ) T) {B : ℝ} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let F := profileSoundFibre (meanProfileIntegrandWithin S n b V)
    let ν : Measure ℝ := (ENNReal.ofReal p)⁻¹ • volume.restrict (Ioc 0 p)
    let A := profileSlabTimeWordJet transverseLabelAngleAxis 1 F k t l
    let J (x : Space) := orderedWordJet axis (profileSlabTimeSlice T (soundFibreEquiv ∘ G) k t) x l
    ContDiffOn ℝ ∞ G S → ContDiffOn ℝ ∞ b S →
    (∀ i ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (V i) (S ×ˢ univ)) →
    EqOn G (fun z => -averageOf p (fun θ => profileKnownForce n (b z) V (z,θ)+
      (inner ℝ (b z) (V n (z,θ)).fst • (profileAngleDerivative (V 1) (z,θ)).fst,0))) O →
    MemLp A 2 (μ.prod ν) → lpNorm A 2 (μ.prod ν) ≤ B →
      MemLp J 2 μ ∧ lpNorm J 2 μ ≤ B := by
  intro S O F ν A J hG hb hV hSource hA hB
  have hWithin := meanProfileIntegrandWithin_contDiffOn
    ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ) hn hb hV
  have hF := profileSoundFibre_contDiffOn hWithin
  let u := profileSlabTimeSlice T F k t
  let K (z : Space × ℝ) := orderedWordJet profileSpatialAngleAxis u z l
  have hu : ContDiff ℝ ∞ u := profileSlabTimeSlice_contDiff hT hF k t
  have hK : Continuous K := by
    simpa only [one_smul] using continuous_orderedWordJet_smul profileSpatialAngleAxis 1 hu l
  have hPoint (z : Space × ℝ) : ‖K z‖ ≤ ‖A z‖ := by
    simpa only [K,A,profileSlabTimeWordJet,one_smul,u] using norm_profileSpatialAngleWordJet_le u z l
  have hKm : MemLp K 2 (μ.prod ν) :=
    hA.norm.mono' hK.aestronglyMeasurable (Filter.Eventually.of_forall hPoint)
  have hKB : lpNorm K 2 (μ.prod ν) ≤ B := by
    have he := lpNorm_mono_real hA.norm hPoint
    rw [lpNorm_norm hA.aestronglyMeasurable] at he
    exact he.trans hB
  have hMean := memLp_and_lpNorm_averageOf_two_le hp K hKm
  have hClosed := closedMeanSource_eq_integrand_average hp.le hT hn hG.continuousOn hb hV hSource
  have hGRead : EqOn (soundFibreEquiv ∘ G)
      (fun z : SpaceTime => -averageOf p (fun θ => F (z.1,(z.2,θ)))) S := by
    intro z hz
    let W (θ : ℝ) := meanProfileIntegrandWithin S n b V (z,θ)
    have hCont : Continuous W := continuousOn_univ.mp (hWithin.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun θ _ => ⟨hz,mem_univ θ⟩))
    let L := soundFibreEquiv.toContinuousLinearMap
    change L (G z) = -averageOf p (fun θ => L (W θ))
    rw [hClosed hz,map_neg]
    apply congrArg Neg.neg
    change L (averageOf p W) = averageOf p (fun θ => L (W θ))
    unfold averageOf
    rw [L.intervalIntegral_comp_comm (hCont.intervalIntegrable _ _),map_smul]
  have hSlice : profileSlabTimeSlice T (soundFibreEquiv ∘ G) k t =
      fun x => (-1:ℝ) • (averageOf p (fun θ => u (x,θ))) := by
    funext x
    have hSame : EqOn (fun s : ℝ => soundFibreEquiv (G (s,x)))
        (fun s => -averageOf p (fun θ => F (s,(x,θ)))) (Icc 0 T) := by
      intro s hs
      exact hGRead (show (s,x) ∈ S from ⟨hs,mem_univ x⟩)
    have h := iteratedDerivWithin_congr (n := k) hSame t.property
    change profileSlabTimeSlice T (soundFibreEquiv ∘ G) k t x =
      iteratedDerivWithin k (-(fun s => averageOf p (fun θ => F (s,(x,θ))))) (Icc 0 T) t at h
    rw [iteratedDerivWithin_neg] at h
    rw [h]
    change -(profileSlabTimeSlice T (fun z : SpaceTime => averageOf p (fun θ => F (z.1,(z.2,θ)))) k t x) =
      (-1:ℝ) • averageOf p (fun θ => u (x,θ))
    rw [profileSlabTimeSlice_angularAverage_eq hT hp.le F hF k t x,neg_one_smul]
  have hAvg : ContDiff ℝ ∞ (fun x => averageOf p (fun θ => u (x,θ))) := by
    apply contDiffOn_univ.mp
    exact (intervalIntegral_contDiffOn_product isClosed_univ convex_univ uniqueDiffOn_univ hp.le
      (by simpa only [univ_prod_univ] using hu.contDiffOn)).const_smul p⁻¹
  have hArr : J = -(fun x => averageOf p (fun θ => K (x,θ))) := by
    change (fun x => orderedWordJet axis (profileSlabTimeSlice T (soundFibreEquiv ∘ G) k t) x l) = _
    rw [hSlice]
    have he := orderedWordJet_const_smul axis (-1) 1 hAvg l
    simp only [one_smul] at he
    rw [he,neg_one_smul]
    apply congrArg Neg.neg
    funext x
    exact orderedWordJet_angularAverage_eq hp.le u hu l x
  rw [hArr]
  exact ⟨hMean.1.neg,(lpNorm_neg _ _ _).le.trans (hMean.2.trans hKB)⟩

end ChaplyginBlowup.Acoustic
