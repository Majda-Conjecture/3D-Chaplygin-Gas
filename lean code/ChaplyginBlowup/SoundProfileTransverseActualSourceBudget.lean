import ChaplyginBlowup.SoundProfileTransversePhysicalForcing
import ChaplyginBlowup.ProfileLagrangianUniformLabelWeight

/-! Pull the actual spatial transverse source back to the original
labels with the same amplitude normalization and physical radius. -/

noncomputable section

open Set MeasureTheory Finset InnerProductSpace
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic

open Ray TimeSobolev DerivativeWeight

set_option maxHeartbeats 12000000 in
theorem exists_profile_transverseActualSource_uniformLabel_le_weight :
    ∃ Cshift : ℝ, 0 < Cshift ∧
    ∀ {T ℓ w R Δ J A r ρ D θ C Hs Hp Hg α : ℝ} (_ : 0 < T) {n : ℕ} (_ : 1 ≤ n)
      (N : ℕ) (X Y v b : SpaceTime → Space) (c : SpaceTime → ℝ)
      (ell σ : SpaceTime × ℝ → ℝ) (M : ℕ → SpaceTime → SoundState) (U : ℕ → SoundProfile)
      (g : Trace T ℝ),
      0 ≤ w → 0 < R → 0 ≤ A → 1 ≤ r → 1 ≤ ρ → 0 ≤ D → 0 < θ → θ ≤ 1 → 0 ≤ C →
      0 ≤ Hs → 0 ≤ Hp → 0 ≤ Hg →
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      let Ω := S ×ˢ (univ : Set ℝ)
      let Λ := I ×ˢ (univ : Set (Space × ℝ))
      let p := 2*Real.pi
      let d := transverseLabelAngleAxis
      let q (t : I) := (α*g t)⁻¹
      let atSpace (z : ℝ × (Space × ℝ)) : SpaceTime × ℝ := ((z.1,z.2.1),z.2.2)
      let V (i : ℕ) (z : SpaceTime × ℝ) := M i z.1+U i z
      let G := meanProfileIntegrandWithin S n b V
      let skew (z : ℝ × (Space × ℝ)) := ell (atSpace z) • velocitySkew v (atSpace z).1 (b (atSpace z).1)
      let pressure (z : ℝ × (Space × ℝ)) := gradient (fun x => c (z.1,x)*σ ((z.1,x),z.2.2)) z.2.1
      let oscillatory := profileSoundFibre (profileOscillatoryIntegrand T n b M U)
      let F (z : ℝ × (Space × ℝ)) := profileTransverseSpatialInput p v b c ell σ G (atSpace z)
      let Flabel (z : ℝ × (Space × ℝ)) := F (z.1,(X (z.1,z.2.1),z.2.2))
      let B (z : ℝ × (Space × ℝ)) : Space × ℝ := (-v (z.1,z.2.1),0)
      let Bnd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ × (Space × ℝ) → E)
          (H : ℝ) (t : I) (j m : ℕ) :=
        let jet := profileSlabTimeWordJet d (q t) f j t m
        MemLp jet 2 (profileCylinderMeasure w R) ∧ lpNorm jet 2 (profileCylinderMeasure w R) ≤ H*weight m A r ∧
        MemLp jet ∞ (profileCylinderMeasure 0 R) ∧ lpNorm jet ∞ (profileCylinderMeasure 0 R) ≤ H*weight m A r
      ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ Y S → ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ b S →
      ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ ell Ω → ContDiffOn ℝ ∞ σ Ω →
      (∀ i ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (M i) S ∧ ContDiffOn ℝ ∞ (U i) Ω) →
      ContDiffOn ℝ ∞ oscillatory Λ →
      (∀ (t : I) y, HasDerivWithinAt (fun u => X (u,y)) (v (t,X (t,y))) I (t:ℝ)) →
      (∀ (t : I) y, Y (t,X (t,y)) = y) → (∀ (t : I) x, X (t,Y (t,x)) = x) →
      (∀ (t : I) x, ‖Y (t,x)-x‖ ≤ Δ) → (∀ (t : I) x, |(fderiv ℝ (fun y => Y (t,y)) x).det| ≤ J) →
      (∀ (t : I) (k : ℕ), 0 < k → ∀ y, ‖iteratedFDeriv ℝ k (fun x => X (t,x)) y‖ ≤ D*weight k A ρ) →
      (∀ (t : I) (j : ℕ), j < N → ∀ m x, ‖orderedWordJet d (profileSlabTimeSlice T B j t) x m‖ ≤ C*weight m A r) →
      (∀ (t : I) (j : ℕ), j ≤ N → ∀ m, Bnd skew Hs t j m ∧ Bnd pressure Hp t j m ∧ Bnd oscillatory Hg t j m) →
      let A' : ℕ → ℝ := Nat.rec A (fun _ a => a+θ*(1+a))
      let r' : ℕ → ℝ := Nat.rec r (fun _ s => 8*s)
      let cost (j : ℕ) := 4*r' j*Real.exp (Cshift*(1+A' j)*2^16*(θ⁻¹)^15)
      let H' : ℕ → ℝ := Nat.rec (Hs+Hp+2*Hg) (fun j h => h*(1+(2:ℝ)^N*(3*C*cost j)))
      let rLabel := ∑ j ∈ range (N+1), 2*(ρ*((D+1)*(4*r' j)+2)*Real.exp (A' j))
      let Hlabel₂ := ((1+Δ/R)^(2*w)*J)^(1/(2:ℝ≥0∞)).toReal * ∑ j ∈ range (N+1), H' j
      let HlabelTop := ∑ j ∈ range (N+1), H' j
      ContDiffOn ℝ ∞ Flabel Λ ∧ 0 ≤ Hlabel₂ ∧ 0 ≤ HlabelTop ∧ 0 ≤ rLabel ∧
      ∀ (t : I) (j : ℕ), j ≤ N → ∀ m,
        let u (x : transverseLabelAngleRegion ℓ) := profileSlabTimeWordJet d (q t) Flabel j t m x.val
        MemLp u 2 (transverseWeightedLabelAngleMeasure ℓ w R) ∧
          lpNorm u 2 (transverseWeightedLabelAngleMeasure ℓ w R) ≤ Hlabel₂*weight m (A' N) rLabel ∧
        MemLp u ∞ (transverseLabelAngleMeasure ℓ) ∧ lpNorm u ∞ (transverseLabelAngleMeasure ℓ) ≤ HlabelTop*weight m (A' N) rLabel := by
  obtain ⟨Cshift,hCshift,hPull⟩ := exists_profile_lagrangianTimeJet_uniformLabel_le_weight (E := Space)
  refine ⟨Cshift,hCshift,?_⟩
  intro T ℓ w R Δ J A r ρ D θ C Hs Hp Hg α hT n hn N X Y v b c ell σ M U g hw hR hA hr hρ hD hθ hθ₁ hC hHs hHp hHg
    I S Ω Λ p d q atSpace V G skew pressure oscillatory F Flabel B Bnd hX hY hv hb hc hell hσ hU hOsc hPath hYX hXY
    hDisp hDet hXJet hBJet hComponents A' r' cost H' rLabel Hlabel₂ HlabelTop
  have hH : 0 ≤ Hs+Hp+2*Hg := by positivity
  have hp : 0 ≤ p := by dsimp only [p]; positivity
  have hV (i : ℕ) (hi : i ∈ Finset.Icc 1 n) : ContDiffOn ℝ ∞ (V i) Ω :=
    ((hU i hi).1.comp contDiff_fst.contDiffOn (fun _ hz => hz.1)).add (hU i hi).2
  have hG : ContDiffOn ℝ ∞ G Ω :=
    meanProfileIntegrandWithin_contDiffOn ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ) hn hb hV
  have hAtSpace : ContDiff ℝ ∞ atSpace := (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk
    (contDiff_snd.comp contDiff_snd)
  have hAtMap : MapsTo atSpace Λ Ω := fun _ hz => ⟨⟨hz.1,mem_univ _⟩,mem_univ _⟩
  have hFs : ContDiffOn ℝ ∞ F Λ := (profileTransverseSpatialInput_contDiffOn hT hp hv hb hc hell hσ hG).comp
    hAtSpace.contDiffOn hAtMap
  have hLift : ContDiffOn ℝ ∞ (fun z : ℝ × (Space × ℝ) => (z.1,(X (z.1,z.2.1),z.2.2))) Λ :=
    contDiff_fst.contDiffOn.prodMk ((hX.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
      (fun _ hz => ⟨hz.1,mem_univ _⟩)).prodMk (contDiff_snd.comp contDiff_snd).contDiffOn)
  have hFl : ContDiffOn ℝ ∞ Flabel Λ := hFs.comp hLift (fun _ hz => ⟨hz.1,mem_univ _⟩)
  have hPhysical (t : I) (j : ℕ) (hj : j ≤ N) (m : ℕ) : Bnd F (Hs+Hp+2*Hg) t j m := by
    obtain ⟨⟨hs₂,hs₂',hsTop,hsTop'⟩,⟨hp₂,hp₂',hpTop,hpTop'⟩,⟨hg₂,hg₂',hgTop,hgTop'⟩⟩ := hComponents t j hj m
    have h := profile_transverseSpatialInput_mixedWord_le_of_oscillatoryIntegrand (a := w) (R := R)
      hT hn v b c ell σ M U t j m (q t) (Hs*weight m A r) (Hp*weight m A r) (Hg*weight m A r)
      (Hs*weight m A r) (Hp*weight m A r) (Hg*weight m A r)
      hv hb hc hell hσ hU hOsc hg₂ hg₂' hgTop hgTop' hs₂ hs₂' hp₂ hp₂' hsTop hsTop' hpTop hpTop'
    have hSum : Hs*weight m A r+Hp*weight m A r+2*(Hg*weight m A r) = (Hs+Hp+2*Hg)*weight m A r := by ring
    exact ⟨h.2.1,h.2.2.1.trans_eq hSum,h.2.2.2.1,h.2.2.2.2.trans_eq hSum⟩
  have hPull₂ (t : I) := hPull (ℓ := ℓ) (a := w) (R := R) hT (show (1:ℝ≥0∞) ≤ 2 by norm_num)
    hw hR hA hr hρ hD hθ hθ₁ hC hH X Y v F hX hY hv hFs hPath hYX hXY t N (q t)
    (hDisp t) (hDet t) (hXJet t) (hBJet t) (fun j hj m => ⟨(hPhysical t j hj m).1,(hPhysical t j hj m).2.1⟩)
  have hPullTop (t : I) := hPull (ℓ := ℓ) (a := 0) (R := R) hT (show (1:ℝ≥0∞) ≤ (⊤:ℝ≥0∞) from le_top)
    le_rfl hR hA hr hρ hD hθ hθ₁ hC hH X Y v F hX hY hv hFs hPath hYX hXY t N (q t)
    (hDisp t) (hDet t) (hXJet t) (hBJet t) (fun j hj m => (hPhysical t j hj m).2.2)
  have hPosTop (t : I) : 0 ≤ HlabelTop := by
    simpa only [ENNReal.div_top,ENNReal.toReal_zero,Real.rpow_zero,one_mul] using (hPullTop t).2.1
  let t₀ : I := ⟨0,le_rfl,hT.le⟩
  refine ⟨hFl,(hPull₂ t₀).2.1,hPosTop t₀,(hPull₂ t₀).1,?_⟩
  intro t j hj m u
  obtain ⟨h₂,h₂'⟩ := (hPull₂ t).2.2 j hj m
  obtain ⟨hTop,hTop'⟩ := (hPullTop t).2.2 j hj m
  refine ⟨h₂,h₂',?_,?_⟩
  · simpa only [transverseWeightedLabelAngleMeasure_zero_weight] using hTop
  · simpa only [transverseWeightedLabelAngleMeasure_zero_weight,ENNReal.div_top,ENNReal.toReal_zero,
      Real.rpow_zero,one_mul] using hTop'

end ChaplyginBlowup.Acoustic
