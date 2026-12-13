import ChaplyginBlowup.SoundProfileFiniteRecursionPrefix
import ChaplyginBlowup.ProfileCylinderTensorReadout
import ChaplyginBlowup.GeneralProfilePhaseSpatialTrace

/-! Bound the spatial phase trace on one history slice using its actual
amplitude. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

set_option maxHeartbeats 11000000 in
theorem preparedPacket_historyPhaseSlice_spatialTensor
    {T a R A r G D freq : ℝ} {amp : Icc (0:ℝ) T → ℝ} {V : SoundProfile} {H : ℕ → ℝ}
    (ha : 0 ≤ a) (hA : 0 ≤ A) (hr : 1 ≤ r) (hG : 0 ≤ G) (hD : 0 ≤ D) (hf : 1 ≤ freq)
    (t : Icc (0:ℝ) T) (hAmp : 0 < amp t) (hH : 0 ≤ H 0) (m : ℕ) (φ : Space → ℝ)
    (hφ : ContDiff ℝ ∞ φ)
    (hV : ContDiff ℝ ∞ (fun y : Space × ℝ => soundFibreEquiv (V ((t,y.1),y.2))))
    (hPer : ∀ x, Function.Periodic (fun θ => V ((t,x),θ)) (2*Real.pi))
    (hPhase : ∀ n, 0 < n → ∀ x, ‖iteratedFDeriv ℝ n (fun y => (y,φ y)) x‖ ≤ D*weight n A G)
    (hVNorm : ClosedProfileCylinderBounds T a R A r 0 amp V H) :
    let p := 2*Real.pi
    let B := (2:ℝ)^15*A
    let C := Real.sqrt (2/p+2*p)*(H 0*(4*r)*Real.exp B)
    let L := G*(D*(4*(4*r))+2)*Real.exp B
    let f (x : Space) := soundFibreEquiv (V ((t,x),freq*φ x))
    let J := iteratedFDeriv ℝ m f
    MemLp J 2 volume ∧ lpNorm J 2 volume ≤ amp t*freq^m*(C*weight m B L) := by
  intro p B C L f J
  let F (y : Space × ℝ) := soundFibreEquiv (V ((t,y.1),y.2))
  let μ := profileCylinderMeasure a R
  let ν := (volume : Measure Space).prod (volume.restrict (Ioc (0:ℝ) p))
  let χ := conjugatingWeight a R
  let W (n : ℕ) (y : Space × ℝ) := orderedWordJet transverseLabelAngleAxis F y n
  have hWords (n : ℕ) : MemLp (W n) 2 μ ∧ lpNorm (W n) 2 μ ≤ (amp t*H 0)*weight n A r := by
    obtain ⟨hMem,hNorm,_,_⟩ := hVNorm t 0 le_rfl n
    have hSlice : profileSlabTimeSlice T (profileSoundFibre V) 0 t = F := by
      funext y
      simp only [profileSlabTimeSlice,iteratedDerivWithin_zero,profileSoundFibre,F]
    have hWord : profileSlabTimeWordJet transverseLabelAngleAxis (amp t)⁻¹ (profileSoundFibre V) 0 t n =
        (amp t)⁻¹ • W n := by
      funext y
      change (amp t)⁻¹ • orderedWordJet transverseLabelAngleAxis
        (profileSlabTimeSlice T (profileSoundFibre V) 0 t) y n = _
      simp only [hSlice,W,Pi.smul_apply]
    have hScaled : MemLp ((amp t)⁻¹ • W n) 2 μ ∧
        lpNorm ((amp t)⁻¹ • W n) 2 μ ≤ H 0*weight n A r := by
      rw [hWord] at hMem hNorm
      exact ⟨hMem,by simpa only [Nat.add_zero] using hNorm⟩
    have hRescale : amp t • ((amp t)⁻¹ • W n) = W n := by
      rw [smul_smul,mul_inv_cancel₀ hAmp.ne',one_smul]
    have hLp := hScaled.1.const_smul (amp t)
    have hCap := mul_le_mul_of_nonneg_left hScaled.2 hAmp.le
    have hLpNorm : lpNorm (amp t • ((amp t)⁻¹ • W n)) 2 μ ≤ (amp t*H 0)*weight n A r := by
      rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hAmp.le,mul_assoc]
      exact hCap
    rw [hRescale] at hLp hLpNorm
    exact ⟨hLp,hLpNorm⟩
  have hOrders (n : ℕ) : eLpNorm (fun y : Space × ℝ => χ y.1 • iteratedFDeriv ℝ n F y) 2 ν ≤
      ENNReal.ofReal ((amp t*H 0)*weight n A (4*r)) := by
    obtain ⟨hLp,hBound⟩ := profileCylinder_weighted_tensor_le_of_wordJet hV n (hWords n)
    rw [← ofReal_lpNorm hLp]
    exact ENNReal.ofReal_le_ofReal hBound
  let : FiniteDimensional ℝ AcousticFibre :=
    FiniteDimensional.of_injective soundFibreEquiv.symm.toLinearEquiv.toLinearMap soundFibreEquiv.symm.injective
  have hp : 0 < p := by dsimp only [p]; positivity
  have hr' : 1 ≤ 4*r := by linarith only [hr]
  have hRaw := profilePhaseGraph_weighted_spatialJets_l2 volume hp hA (mul_nonneg hAmp.le hH)
    hr' hG hD hf χ (conjugatingWeight_contDiff a R).continuous.measurable hφ hV
    (fun x θ => congrArg soundFibreEquiv (hPer x θ)) hPhase hOrders m
  have hScaledC : Real.sqrt (2/p+2*p)*((amp t*H 0)*(4*r)*Real.exp B) = amp t*C := by
    dsimp only [C]
    ring
  have hBound : eLpNorm (fun x => χ x • J x) 2 volume ≤ ENNReal.ofReal (amp t*freq^m*(C*weight m B L)) := by
    dsimp only at hRaw
    change eLpNorm (fun x => χ x • J x) 2 volume ≤
      ENNReal.ofReal (freq^m*((Real.sqrt (2/p+2*p)*((amp t*H 0)*(4*r)*Real.exp B))*weight m B L)) at hRaw
    rw [hScaledC] at hRaw
    exact hRaw.trans_eq (congrArg ENNReal.ofReal (by ring))
  have hSmooth : ContDiff ℝ ∞ f := hV.comp (contDiff_id.prodMk (hφ.const_smul freq))
  have hJ := hSmooth.continuous_iteratedFDeriv (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)
  have hWeighted : MemLp (fun x => χ x • J x) 2 volume :=
    ⟨((conjugatingWeight_contDiff a R).continuous.smul hJ).aestronglyMeasurable,
      hBound.trans_lt ENNReal.ofReal_lt_top⟩
  have hCap₀ : 0 ≤ amp t*freq^m*(C*weight m B L) := by
    dsimp only [C,weight,L]
    have hf₀ := zero_le_one.trans hf
    have hr₀ := zero_le_one.trans hr
    positivity
  have hLpBound : lpNorm (fun x => χ x • J x) 2 volume ≤ amp t*freq^m*(C*weight m B L) := by
    rwa [← ofReal_lpNorm hWeighted,ENNReal.ofReal_le_ofReal_iff hCap₀] at hBound
  obtain ⟨hLp,hNorm⟩ := memLp_and_lpNorm_le_of_pointwise_norm_le_mul hJ.aestronglyMeasurable
    hWeighted zero_le_one (fun x => by
      have hχ : 1 ≤ χ x := by
        change 1 ≤ (1+‖x‖^2/R^2)^(a/2)
        exact Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by positivity)
      rw [one_mul,norm_smul,Real.norm_of_nonneg (zero_le_one.trans hχ)]
      exact le_mul_of_one_le_left (norm_nonneg _) hχ)
  exact ⟨hLp,(by simpa only [one_mul] using hNorm : lpNorm J 2 volume ≤ _).trans hLpBound⟩

/-- For the same completed prefix, read oscillating profiles at the
actual phase and mean profiles as angle-independent fields on the slice. -/
theorem ClosedSoundProfilePrefix.historySlice_spatialTensors
    {T a R G D freq : ℝ} {N : ℕ} {X normal : SpaceTime → Space}
    {K : Set Space} {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
    {amp : Icc (0:ℝ) T → ℝ} {lead : SoundProfile}
    (P : ClosedSoundProfilePrefix T a R N N X normal K old φ amp lead)
    (ha : 0 ≤ a) (hG : 0 ≤ G) (hD : 0 ≤ D) (hf : 1 ≤ freq)
    (t : Icc (0:ℝ) T) (hAmp : 0 < amp t) (m : ℕ)
    (hφ : ContDiff ℝ ∞ (fun x => φ (t,x)))
    (hPhase : ∀ n, 0 < n → ∀ x,
      ‖iteratedFDeriv ℝ n (fun y => (y,φ (t,y))) x‖ ≤ D*weight n P.A G) :
    let p := 2*Real.pi
    let B := (2:ℝ)^15*P.A
    let L := G*(D*(4*(4*P.r))+2)*Real.exp B
    let cap (H : ℝ) := Real.sqrt (2/p+2*p)*(H*(4*P.r)*Real.exp B)*weight m B L
    (∀ i ∈ Finset.Icc 1 N,
      let J := iteratedFDeriv ℝ m (fun x => soundFibreEquiv (P.oscillation i ((t,x),freq*φ (t,x))))
      MemLp J 2 volume ∧ lpNorm J 2 volume ≤ amp t*freq^m*cap (P.oscillationCap i 0)) ∧
    ∀ i ∈ Finset.Icc 2 (N-1),
      let J := iteratedFDeriv ℝ m (fun x => soundFibreEquiv (P.mean i (t,x)))
      MemLp J 2 volume ∧ lpNorm J 2 volume ≤ cap (P.meanCap i 0) := by
  intro p B L cap
  let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
  let Ω := S ×ˢ (univ : Set ℝ)
  have hSlice (U : SoundProfile) (hU : ContDiffOn ℝ ∞ U Ω) :
      ContDiff ℝ ∞ (fun y : Space × ℝ => soundFibreEquiv (U ((t,y.1),y.2))) := by
    have hEmb : ContDiff ℝ ∞ (fun y : Space × ℝ => (((t:ℝ),y.1),y.2)) :=
      (contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd
    exact soundFibreEquiv.contDiff.comp (hU.comp_contDiff hEmb (fun y => ⟨⟨t.property,mem_univ y.1⟩,mem_univ y.2⟩))
  obtain ⟨hMean,hOsc⟩ := P.closedTimeSlots
  refine ⟨?_,?_⟩
  · intro i hi
    exact preparedPacket_historyPhaseSlice_spatialTensor ha P.exponent_nonneg P.radius_one_le hG hD hf
      t hAmp (P.caps_nonneg i 0).2 m (fun x => φ (t,x)) hφ (hSlice _ (P.oscillation_smooth i hi))
      (fun x => (P.oscillation_periodic i hi (t,x) ⟨t.property,mem_univ x⟩).1)
      hPhase ((hOsc i hi).mono le_rfl (zero_le_one.trans P.radius_one_le) le_rfl (by decide)
        (fun j _ => (P.caps_nonneg i j).2))
  · intro i hi
    have hi' : i ∈ Finset.Icc 1 (N-1) := by
      obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hi
      exact Finset.mem_Icc.mpr ⟨(by decide : (1:ℕ) ≤ 2).trans hlo,hhi⟩
    let U : SoundProfile := P.mean i ∘ Prod.fst
    have hU : ContDiffOn ℝ ∞ U Ω :=
      (P.mean_smooth i hi').comp contDiff_fst.contDiffOn (fun _ hy => hy.1)
    have h := preparedPacket_historyPhaseSlice_spatialTensor (V := U) (freq := 1) (amp := fun _ => 1)
      ha P.exponent_nonneg P.radius_one_le hG hD le_rfl t zero_lt_one (P.caps_nonneg i 0).1
      m (fun x => φ (t,x)) hφ (hSlice U hU) (fun _ _ => rfl) hPhase
      ((hMean i hi').mono le_rfl (zero_le_one.trans P.radius_one_le) le_rfl (by decide)
        (fun j _ => (P.caps_nonneg i j).1))
    simpa only [U,Function.comp_apply,one_mul,one_pow] using h

end ChaplyginBlowup.Acoustic
