import ChaplyginBlowup.PreparedPacketHistoryIncrementTensor
import ChaplyginBlowup.PreparedPacketHistoryTrace
import ChaplyginBlowup.OrderedWordJetFDerivBound

/-! Read the two finite-profile contributions in the actual Sobolev trace
of the prior interval. The same trace can receive the Newton correction. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight TimeSobolev

set_option maxHeartbeats 20000000 in
theorem ClosedSoundProfilePrefix.exists_historySobolev_of_completedPrefix
    {S Told T a R G D freq Peak : ℝ} {N : ℕ} {X normal : SpaceTime → Space}
    {K : Set Space} {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
    {amp : Icc (0:ℝ) T → ℝ} {lead : SoundProfile}
    (P : ClosedSoundProfilePrefix T a R N N X normal K old φ amp lead)
    {hT : 0 < T} {hOld : 0 < Told} (hST : S ≤ T) (hSOld : S ≤ Told)
    (ha : 0 ≤ a) (hG : 0 ≤ G) (hD : 0 ≤ D) (hf : 1 ≤ freq) (hPeak : 0 ≤ Peak)
    {vOld v : SpaceTime → Space} {cOld c : SpaceTime → ℝ}
    (Pc : ClosedBackgroundSobolevPath hT c 1) (Pv : ClosedBackgroundSobolevPath hT v 0)
    (PcOld : ClosedBackgroundSobolevPath hOld cOld 1) (PvOld : ClosedBackgroundSobolevPath hOld vOld 0) :
    let I := Icc (0:ℝ) S
    let j (t : I) : Icc (0:ℝ) T := ⟨t.1,t.2.1,t.2.2.trans hST⟩
    let V (w : SpaceTime) := ∑ i ∈ Finset.Icc 1 N,
      (freq⁻¹)^i • (P.mean i w+P.oscillation i (w,freq*φ w))
    let B := (2:ℝ)^15*P.A
    let L := G*(D*(4*(4*P.r))+2)*Real.exp B
    let C (m : ℕ) (H : ℝ) := Real.sqrt (2/(2*Real.pi)+2*(2*Real.pi))*(H*(4*P.r)*Real.exp B)*
      weight m B (max 1 L)
    EqOn (fun w => (v w,c w)) (fun w => old w+V w) (Icc (0:ℝ) T ×ˢ (univ : Set Space)) →
    EqOn (fun w => (vOld w,cOld w)) old (I ×ˢ (univ : Set Space)) →
    (∀ t : I, 0 < amp (j t) ∧ amp (j t) ≤ Peak) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => φ (t,x))) →
    (∀ (t : I) n, 0 < n → ∀ x,
      ‖iteratedFDeriv ℝ n (fun y => (y,φ (t,y))) x‖ ≤ D*weight n P.A G) →
    ∃ A : List Space → Trace S EnergySpace,
      (∀ n t, HasSpatialWeakDerivativesTo n (fun w => A w t)) ∧
      (∀ t, (A [] t : Space → AcousticFibre) =ᵐ[volume]
        fun x => soundPerturbation v c (t,x)-soundPerturbation vOld cOld (t,x)) ∧
      ∀ m, ‖spatialSobolevTraceSize A m‖ ≤ (2:ℝ)^m*(
        freq⁻¹*(Peak*freq^m*∑ i ∈ Finset.Icc 1 N,C m (P.oscillationCap i 0))+
        (freq⁻¹)^2*∑ i ∈ Finset.Icc 2 (N-1),C m (P.meanCap i 0)) := by
  intro I j V B L C hApprox hOldState hAmp hφ hPhase
  obtain ⟨A,hA,hRep⟩ := exists_preparedPacket_historyTrace_of_closed_paths hSOld hST PcOld PvOld Pc Pv
  let f (t : I) (x : Space) := soundFibreEquiv (V (t,x))
  have hTrace (t : I) : (A [] t : Space → AcousticFibre) =ᵐ[volume] f t := by
    apply (hRep t).mono
    intro x hx
    rw [hx]
    change soundPerturbation v c (t,x)-soundPerturbation vOld cOld (t,x) = f t x
    have hSound (v₁ : SpaceTime → Space) (c₁ : SpaceTime → ℝ) (w : SpaceTime) :
        soundPerturbation v₁ c₁ w = soundFibreEquiv (v₁ w,c₁ w)-soundRest := by
      change energyPairMap (c₁ w-1,v₁ w) = energyPairMap (c₁ w,v₁ w)-energyPairMap (1,0)
      rw [← map_sub]
      simp only [Prod.mk_sub_mk,sub_zero]
    have hAt : (v (t,x),c (t,x)) = old (t,x)+V (t,x) :=
      hApprox (show ((t:ℝ),x) ∈ Icc 0 T ×ˢ (univ : Set Space) from ⟨(j t).property,mem_univ x⟩)
    have hBase : (vOld (t,x),cOld (t,x)) = old (t,x) :=
      hOldState (show ((t:ℝ),x) ∈ I ×ˢ (univ : Set Space) from ⟨t.property,mem_univ x⟩)
    rw [hSound,hSound,hAt,hBase,map_add]
    dsimp only [f]
    abel
  let cap (m : ℕ) := freq⁻¹*(Peak*freq^m*∑ i ∈ Finset.Icc 1 N,C m (P.oscillationCap i 0))+
    (freq⁻¹)^2*∑ i ∈ Finset.Icc 2 (N-1),C m (P.meanCap i 0)
  let c₀ (H : ℝ) := Real.sqrt (2/(2*Real.pi)+2*(2*Real.pi))*(H*(4*P.r)*Real.exp B)
  have hB : 0 ≤ B := mul_nonneg (by positivity) P.exponent_nonneg
  have hL : 0 ≤ L := by dsimp only [L]; have hr := zero_le_one.trans P.radius_one_le; positivity
  have hC (m : ℕ) {H : ℝ} (hH : 0 ≤ H) : 0 ≤ C m H := by
    dsimp only [C,weight]
    have hr := zero_le_one.trans P.radius_one_le
    positivity [le_trans zero_le_one (le_max_left 1 L)]
  have hf₀ := zero_le_one.trans hf
  have hInv₀ := inv_nonneg.mpr hf₀
  refine ⟨A,hA,hRep,?_⟩
  intro m
  have hCap₀ : 0 ≤ cap m := by
    dsimp only [cap]
    exact add_nonneg (mul_nonneg hInv₀ (mul_nonneg (mul_nonneg hPeak (pow_nonneg hf₀ _))
      (Finset.sum_nonneg fun i _ => hC m (P.caps_nonneg i 0).2)))
      (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => hC m (P.caps_nonneg i 0).1))
  apply spatialSobolevTraceSize_le_of_wordBounds m A hCap₀
  intro k hk d
  apply (ContinuousMap.norm_le _ hCap₀).mpr
  intro t
  obtain ⟨hsmooth,hLp,hNorm⟩ := P.historySlice_incrementTensor ha hG hD hf (j t) (hAmp t).1 k (hφ t) (hPhase t)
  let J := iteratedFDeriv ℝ k (f t)
  let w := (List.ofFn d).map axis
  let U := orderedDerivative w (f t)
  have he : (A w t : Space → AcousticFibre) =ᵐ[volume] U :=
    (hA m t).ae_eq_orderedDerivative_of_smoothBase hsmooth (hTrace t) w (by simpa [w] using hk)
  have hU : Continuous U := (contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ w hsmooth.contDiffOn)).continuous
  have hDom (x : Space) : ‖U x‖ ≤ 1*‖J x‖ := by
    dsimp only [U,w,J]
    rw [List.map_ofFn,← iteratedFDerivWithin_apply_orderedWord isOpen_univ hsmooth.contDiffOn k (axis ∘ d) (mem_univ x),
      iteratedFDerivWithin_univ,one_mul]
    exact ((iteratedFDeriv ℝ k (f t) x).le_opNorm (axis ∘ d)).trans_eq (by simp [axis,PiLp.norm_single])
  have hL₂ := memLp_and_lpNorm_le_of_pointwise_norm_le_mul hU.aestronglyMeasurable hLp zero_le_one hDom
  have hN : ‖A w t‖ = lpNorm U 2 volume := by
    rw [← toReal_eLpNorm hL₂.1.aestronglyMeasurable,← eLpNorm_congr_ae he,← Lp.norm_def]
  have hWeight : weight k B L ≤ weight m B (max 1 L) :=
    (weight_le_of_parameters le_rfl hL (le_max_right 1 L) k).trans (weight_mono_order hB (le_max_left 1 L) hk)
  have hEnlarge {H : ℝ} (hH : 0 ≤ H) : c₀ H*weight k B L ≤ C m H := by
    have hc₀ : 0 ≤ c₀ H := by dsimp only [c₀]; have hr := zero_le_one.trans P.radius_one_le; positivity
    exact mul_le_mul_of_nonneg_left hWeight hc₀
  have hOsc : (∑ i ∈ Finset.Icc 1 N,c₀ (P.oscillationCap i 0)*weight k B L) ≤
      ∑ i ∈ Finset.Icc 1 N,C m (P.oscillationCap i 0) :=
    Finset.sum_le_sum fun i _ => hEnlarge (P.caps_nonneg i 0).2
  have hMean : (∑ i ∈ Finset.Icc 2 (N-1),c₀ (P.meanCap i 0)*weight k B L) ≤
      ∑ i ∈ Finset.Icc 2 (N-1),C m (P.meanCap i 0) :=
    Finset.sum_le_sum fun i _ => hEnlarge (P.caps_nonneg i 0).1
  have hUF : amp (j t)*freq^k ≤ Peak*freq^m :=
    mul_le_mul (hAmp t).2 (pow_le_pow_right₀ hf hk) (pow_nonneg hf₀ _) hPeak
  have hNonnegOsc : 0 ≤ ∑ i ∈ Finset.Icc 1 N,C m (P.oscillationCap i 0) :=
    Finset.sum_nonneg fun i _ => hC m (P.caps_nonneg i 0).2
  have hOscProduct := (mul_le_mul_of_nonneg_left hOsc (mul_nonneg (hAmp t).1.le (pow_nonneg hf₀ k))).trans
    (mul_le_mul_of_nonneg_right hUF hNonnegOsc)
  change ‖A w t‖ ≤ cap m
  rw [hN]
  refine (hL₂.2.trans (by simpa only [one_mul] using hNorm)).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left hOscProduct hInv₀)
    (mul_le_mul_of_nonneg_left hMean (sq_nonneg _))

end ChaplyginBlowup.Acoustic
