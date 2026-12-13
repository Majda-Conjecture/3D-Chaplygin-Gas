import ChaplyginBlowup.ClosedLinearSoundSlab
import ChaplyginBlowup.SoundProfileMeanSpatialTrace
import ChaplyginBlowup.SoundLinearizedJetReflection
import ChaplyginBlowup.WeightedSoundStrongLinearization

/-! Recover the closed-window smoothness and one-sided spatial-word rates
of the actual profile mean selected by the all-space physical inverse. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

/-- Genuine weighted linearized sound coefficients, including the
spatial log-weight contribution in the lower-order row. -/
def weightedProfileMeanCoefficient (a R : ℝ) (Z : SpaceTime → AcousticFibre) :
    Option (Fin 3) → SpaceTime → AcousticFibre →L[ℝ] AcousticFibre
  | some i, z => soundPrincipal (axis i) (Z z)
  | none, z => ∑ i : Fin 3, ((soundPrincipal (axis i)).flip (spatialSliceWord [axis i] Z z)-
      (conjugatingLogGradient a R z.2 i) • soundPrincipal (axis i) (Z z))

theorem weightedProfileMeanCoefficient_contDiffOn {T : ℝ} (hT : 0 < T) (a : ℝ) {R : ℝ} (hR : 0 < R)
    {Z : SpaceTime → AcousticFibre} (hZ : ContDiffOn ℝ ∞ Z (Icc 0 T ×ˢ (univ : Set Space)))
    (j : Option (Fin 3)) : ContDiffOn ℝ ∞ (weightedProfileMeanCoefficient a R Z j)
      (Icc 0 T ×ˢ (univ : Set Space)) := by
  cases j with
  | some i => exact (soundPrincipal (axis i)).contDiff.comp_contDiffOn hZ
  | none =>
    unfold weightedProfileMeanCoefficient
    apply ContDiffOn.sum
    intro i _
    have hGrad : ContDiff ℝ ∞ (fun z : SpaceTime => conjugatingLogGradient a R z.2 i) :=
      (EuclideanSpace.proj i).contDiff.comp ((conjugatingLogGradient_contDiff a hR).comp contDiff_snd)
    exact (((soundPrincipal (axis i)).flip.contDiff.comp_contDiffOn
      (spatialSliceWord_contDiffOn hT hZ [axis i]))).sub
      (hGrad.contDiffOn.smul ((soundPrincipal (axis i)).contDiff.comp_contDiffOn hZ))

private theorem fderiv_spatialDirection_eq_sliceWord {f : SpaceTime → AcousticFibre} {z : SpaceTime}
    (h : DifferentiableAt ℝ f z) (i : Fin 3) :
    fderiv ℝ f z (spatialDirection i) = spatialSliceWord [axis i] f z := by
  rcases z with ⟨t,x⟩
  have he := (h.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).fderiv
  exact (congrArg (fun L : Space →L[ℝ] AcousticFibre => L (axis i)) he).symm

set_option maxHeartbeats 19000000 in
theorem profileMean_closedRegularity_of_physicalTrace {T a R : ℝ} (hT : 0 < T) (hR : 0 < R)
    (v : SpaceTime → Space) (c : SpaceTime → ℝ) (M G : SpaceTime → SoundState)
    (U : List Space → Trace T EnergySpace)
    (hU : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => U w t)) (hM₂ : ContDiff ℝ 2 M) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Z₀ (z : SpaceTime) : SoundState := (v z,c z)
    let Z (z : SpaceTime) := energyPairMap (c z,v z)
    let χ := conjugatingWeight a R
    let u (z : SpaceTime) := χ z.2 • energyPairMap ((M z).snd,(M z).fst)
    let F (z : SpaceTime) := χ z.2 • energyPairMap ((G z).snd,(G z).fst)
    let A := weightedProfileMeanCoefficient a R Z
    ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ G S →
    (∀ (t : I) x, DifferentiableAt ℝ v (t,x) ∧ DifferentiableAt ℝ c (t,x)) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => M (t,x))) →
    (∀ (t : I) x, let z : SpaceTime := (t,x)
      soundJetResidual (Z₀ z) (fderiv ℝ M z)+soundSpaceOperator (M z) (fderiv ℝ Z₀ z) = G z) →
    (∀ t : I, (U [] t : Space → AcousticFibre) =ᵐ[volume] fun x => u (t,x)) →
    ContDiffOn ℝ ∞ M S ∧ (∀ l, ContDiffOn ℝ ∞ (spatialSliceWord l u) S) ∧
      ∀ l (t : I) x, HasDerivWithinAt (fun s => spatialSliceWord l u (s,x))
        (spatialSliceWord l (closedLinearSoundRate A F u) (t,x)) I (t:ℝ) := by
  intro I S Z₀ Z χ u F A hv hc hG hD hM hEq hRead
  have hχ : ContDiff ℝ ∞ χ := conjugatingWeight_contDiff a R
  have hχnz (x : Space) : χ x ≠ 0 := (conjugatingWeight_pos a R x).ne'
  have hZ : ContDiffOn ℝ ∞ Z S := energyPairMap.contDiff.comp_contDiffOn (hc.prodMk hv)
  have hF : ContDiffOn ℝ ∞ F S := (hχ.comp contDiff_snd).contDiffOn.smul
    (energyPairMap.contDiff.comp_contDiffOn (hG.snd.prodMk hG.fst))
  have hu (t : I) : ContDiff ℝ ∞ (fun x => u (t,x)) := hχ.smul
    (energyPairMap.contDiff.comp ((hM t).snd.prodMk (hM t).fst))
  have h₂ : (2:ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl 2
  have hu₂ : ContDiff ℝ 2 u := ((hχ.comp contDiff_snd).of_le h₂).smul
    (energyPairMap.contDiff.comp (hM₂.snd.prodMk hM₂.fst))
  obtain ⟨_,_,_,hWords⟩ := profileMean_weighted_spatialWords_of_physicalTrace hT U hU M hM hRead
  have hJ (l : List Space) : ContinuousOn (spatialSliceWord l u) S := hWords l |>.congr (by
    rintro ⟨t,x⟩ hz
    simp only [spatialSliceWord,projIcc_of_mem hT.le hz.1]
    rfl)
  have hRate (t : I) (x : Space) : HasDerivWithinAt (fun s => u (s,x))
      (closedLinearSoundRate A F u (t,x)) I (t:ℝ) := by
    let z : SpaceTime := (t,x)
    have hm := hM₂.differentiable (by norm_num) z
    have hud := hu₂.differentiable (by norm_num) z
    obtain ⟨hvz,hcz⟩ := hD t x
    have hZd : DifferentiableAt ℝ Z z := energyPairMap.differentiableAt.comp z (hcz.prodMk hvz)
    have hRaw : soundLinearization v c (fun y => (M y).fst) (fun y => (M y).snd) z = G z :=
      (soundLinearization_eq_firstJets (Z := Z₀) (hvz.prodMk hcz) hm).trans (hEq t x)
    have hStrong := weighted_soundLinearization_eq_weightedPrincipalProducts a R hvz hm.fst hcz hm.snd
    dsimp only at hStrong
    rw [hRaw] at hStrong
    change F z = fderiv ℝ u z (1,0)-
      (∑ i : Fin 3, (soundPrincipal (axis i) (Z z)
        (fderiv ℝ u z (spatialDirection i)-(conjugatingLogGradient a R z.2 i) • u z)+
        soundPrincipal (axis i) (u z) (fderiv ℝ Z z (spatialDirection i)))) at hStrong
    have hSp (i : Fin 3) := fderiv_spatialDirection_eq_sliceWord hud i
    have hSpZ (i : Fin 3) := fderiv_spatialDirection_eq_sliceWord hZd i
    simp_rw [hSp,hSpZ,map_sub,map_smul] at hStrong
    have hRows : closedLinearSoundRate A F u z = F z+
        ∑ i : Fin 3, (soundPrincipal (axis i) (Z z) (spatialSliceWord [axis i] u z)-
          (conjugatingLogGradient a R z.2 i) • soundPrincipal (axis i) (Z z) (u z)+
          soundPrincipal (axis i) (u z) (spatialSliceWord [axis i] Z z)) := by
      rw [closedLinearSoundRate_eq_rows]
      congr 1
      change (∑ i : Fin 3, ((soundPrincipal (axis i)).flip (spatialSliceWord [axis i] Z z)-
        (conjugatingLogGradient a R z.2 i) • soundPrincipal (axis i) (Z z))) (u z) + _ = _
      rw [sum_apply,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [sub_apply,flip_apply,smul_apply]
      abel
    have hRateEq : fderiv ℝ u z (1,0) = closedLinearSoundRate A F u z := by
      rw [hRows,hStrong]
      abel
    have hPath : HasDerivAt (fun s : ℝ => (s,x)) ((1,0):SpaceTime) t :=
      (hasDerivAt_id (t:ℝ)).prodMk (hasDerivAt_const (t:ℝ) x)
    have h := hud.hasFDerivAt.comp_hasDerivAt (t:ℝ) hPath
    exact (hRateEq ▸ h).hasDerivWithinAt
  obtain ⟨hSmooth,hRateWords⟩ := contDiffOn_spatialWords_of_closedLinearSoundRate hT A F u
    (weightedProfileMeanCoefficient_contDiffOn hT a hR hZ) hF hu hJ hRate
  have hWeighted : ContDiffOn ℝ ∞ u S := hSmooth []
  have hPhysical : ContDiffOn ℝ ∞ (fun z : SpaceTime => (χ z.2)⁻¹ • u z) S :=
    (((hχ.inv hχnz).comp contDiff_snd).contDiffOn).smul hWeighted
  have hUnweight (z : SpaceTime) : (χ z.2)⁻¹ • u z = energyPairMap ((M z).snd,(M z).fst) := by
    simp only [u,smul_smul,inv_mul_cancel₀ (hχnz z.2),one_smul]
  have hM' : ContDiffOn ℝ ∞ M S := by
    have hw := (WithLp.sndL 2 ℝ ℝ Space).contDiff.comp_contDiffOn hPhysical
    have hs := (WithLp.fstL 2 ℝ ℝ Space).contDiff.comp_contDiffOn hPhysical
    exact (hw.prodMk hs).congr (by intro z _; simp only [Function.comp_def,hUnweight]; rfl)
  exact ⟨hM',hSmooth,hRateWords⟩

end ChaplyginBlowup.Acoustic
