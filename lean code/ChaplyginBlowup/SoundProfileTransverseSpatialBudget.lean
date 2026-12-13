import ChaplyginBlowup.SoundProfileClosedTransverseSpatialSource
import ChaplyginBlowup.SoundProfileCenteredPhysicalVelocity

/-! Combine the three terms of the actual transverse spatial right-hand
side in the same physical cylinder measures and at the same slice time. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Angle Ray

private theorem unweightedProfileCylinder_restrict (R : ℝ) :
    profileCylinderMeasure 0 R = ((volume : Measure Space).prod (volume : Measure ℝ)).restrict
      ((univ : Set Space) ×ˢ Ico 0 (2 * Real.pi)) := by
  rw [profileCylinderMeasure_zero_weight, ← Measure.prod_restrict, Measure.restrict_univ]

/-- The unweighted essential bound extends to both ends of the period
for a continuous space-angle jet. -/
theorem profileCylinder_pointwise_le_of_lpNorm_top {E : Type*} [NormedAddCommGroup E]
    {R K : ℝ} {f : Space × ℝ → E} (hf : Continuous f)
    (hLp : MemLp f (⊤ : ℝ≥0∞) (profileCylinderMeasure 0 R))
    (hK : lpNorm f (⊤ : ℝ≥0∞) (profileCylinderMeasure 0 R) ≤ K) :
    ∀ x θ, θ ∈ Icc 0 (2 * Real.pi) → ‖f (x,θ)‖ ≤ K := by
  let p := 2 * Real.pi
  have hp : 0 < p := by dsimp only [p]; positivity
  let μ := (volume : Measure Space).prod (volume : Measure ℝ)
  let W := (univ : Set Space) ×ˢ Ioo 0 p
  have hAE : ∀ᵐ z ∂μ.restrict W, ‖f z‖ ≤ K := by
    have h := (ae_le_lpNorm_exponent_top hLp).mono (fun z hz => hz.trans hK)
    rw [unweightedProfileCylinder_restrict] at h
    exact ae_restrict_of_ae_restrict_of_subset (Set.prod_mono Subset.rfl Ioo_subset_Ico_self) h
  have hEq : (fun z => min ‖f z‖ K) =ᵐ[μ.restrict W] fun z => ‖f z‖ :=
    hAE.mono (fun _ hz => min_eq_left hz)
  have hOn := Measure.eqOn_open_of_ae_eq hEq (isOpen_univ.prod isOpen_Ioo)
    (hf.norm.min continuous_const).continuousOn hf.norm.continuousOn
  have hSub : W ⊆ {z | ‖f z‖ ≤ K} := fun z hz => min_eq_left_iff.mp (hOn hz)
  have hClosure := closure_minimal hSub (isClosed_le hf.norm continuous_const)
  intro x θ hθ
  have hMem : (x,θ) ∈ closure W := by
    dsimp only [W]
    rw [closure_prod_eq, closure_univ, closure_Ioo hp.ne]
    exact ⟨mem_univ _,hθ⟩
  exact hClosure hMem

private theorem spatialMixedWord_add {T : ℝ} (hT : 0 < T)
    {f g : ℝ × (Space × ℝ) → Space}
    (hf : ContDiffOn ℝ ∞ f (Icc 0 T ×ˢ (univ : Set (Space × ℝ))))
    (hg : ContDiffOn ℝ ∞ g (Icc 0 T ×ˢ (univ : Set (Space × ℝ))))
    (j m : ℕ) (t : Icc (0:ℝ) T) (q : ℝ) :
    let J := fun u => profileSlabTimeWordJet transverseLabelAngleAxis q u j t m
    J (fun z => f z+g z) = J f+J g := by
  intro J
  have hSlice : profileSlabTimeSlice T (fun z => f z+g z) j t =
      fun x => profileSlabTimeSlice T f j t x+profileSlabTimeSlice T g j t x := by
    funext x
    have hPath : ContDiff ℝ ∞ (fun s : ℝ => (s,x)) := contDiff_id.prodMk contDiff_const
    have hMap : MapsTo (fun s : ℝ => (s,x)) (Icc 0 T) (Icc 0 T ×ˢ (univ : Set (Space × ℝ))) :=
      fun _ hs => ⟨hs,mem_univ _⟩
    exact iteratedDerivWithin_fun_add t.property (uniqueDiffOn_Icc hT)
      (contDiffOn_infty.mp (hf.comp hPath.contDiffOn hMap) j t t.property)
      (contDiffOn_infty.mp (hg.comp hPath.contDiffOn hMap) j t t.property)
  funext x
  let d := transverseLabelAngleAxis
  let F := profileSlabTimeSlice T f j t
  let G := profileSlabTimeSlice T g j t
  have hArray : orderedWordJet d (fun y => F y+G y) x m = orderedWordJet d F x m+orderedWordJet d G x m := by
    apply PiLp.ext
    intro w
    exact orderedDerivative_add isOpen_univ _ (profileSlabTimeSlice_contDiff hT hf j t).contDiffOn
      (profileSlabTimeSlice_contDiff hT hg j t).contDiffOn (mem_univ x)
  change q • orderedWordJet d (profileSlabTimeSlice T (fun z => f z+g z) j t) x m =
    q • orderedWordJet d F x m+q • orderedWordJet d G x m
  rw [hSlice,hArray,smul_add]

private theorem spatialMixedWord_neg {T : ℝ} (hT : 0 < T)
    {f : ℝ × (Space × ℝ) → Space}
    (hf : ContDiffOn ℝ ∞ f (Icc 0 T ×ˢ (univ : Set (Space × ℝ))))
    (j m : ℕ) (t : Icc (0:ℝ) T) (q : ℝ) :
    let J := fun u => profileSlabTimeWordJet transverseLabelAngleAxis q u j t m
    J (fun z => -f z) = -J f := by
  intro J
  let L := -(ContinuousLinearMap.id ℝ Space)
  have hSlice : profileSlabTimeSlice T (fun z => -f z) j t = L ∘ profileSlabTimeSlice T f j t :=
    profileSlabTimeSlice_map hT L hf j t
  funext x
  let d := transverseLabelAngleAxis
  let F := profileSlabTimeSlice T f j t
  have hArray : orderedWordJet d (L ∘ F) x m = -orderedWordJet d F x m := by
    apply PiLp.ext
    intro w
    exact orderedDerivative_map isOpen_univ _ L (profileSlabTimeSlice_contDiff hT hf j t).contDiffOn (mem_univ x)
  change q • orderedWordJet d (profileSlabTimeSlice T (fun z => -f z) j t) x m = -(q • orderedWordJet d F x m)
  rw [hSlice,hArray,smul_neg]

set_option maxHeartbeats 11800000 in
theorem profile_transverseSpatialInput_mixedWord_le {T a R : ℝ} (hT : 0 < T)
    (v b : SpaceTime → Space) (c : SpaceTime → ℝ) (ell σ : SpaceTime × ℝ → ℝ) (G H : SoundProfile)
    (t : Icc (0:ℝ) T) (j m : ℕ) (q X₂ P₂ C₂ X₀ P₀ C₀ : ℝ) :
    let p := 2*Real.pi
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let S' := Icc (0:ℝ) T ×ˢ (univ : Set (Space × ℝ))
    let A (U : SoundProfile) (z : SpaceTime × ℝ) := U z-averageOf p (fun θ => U (z.1,θ))
    let w (z : ℝ × (Space × ℝ)) : SpaceTime × ℝ := ((z.1,z.2.1),z.2.2)
    let X (z : ℝ × (Space × ℝ)) := ell (w z) • velocitySkew v (w z).1 (b (w z).1)
    let P (z : ℝ × (Space × ℝ)) := gradient (fun y => c (z.1,y)*σ ((z.1,y),z.2.2)) z.2.1
    let F (z : ℝ × (Space × ℝ)) := profileTransverseSpatialInput p v b c ell σ G (w z)
    let μ := profileCylinderMeasure a R
    let μ₀ := profileCylinderMeasure 0 R
    let J := fun u => profileSlabTimeWordJet transverseLabelAngleAxis q u j t m
    let JH := profileSlabTimeWordJet transverseLabelAngleAxis q (profileSoundFibre H) j t m
    ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ b S → ContDiffOn ℝ ∞ c S →
    ContDiffOn ℝ ∞ ell Ω → ContDiffOn ℝ ∞ σ Ω → ContDiffOn ℝ ∞ G Ω → ContDiffOn ℝ ∞ H Ω →
    EqOn (A G) (A H) Ω →
    (∀ x θ, θ ∈ Icc 0 p → ‖JH (x,θ)‖ ≤ C₀) → MemLp JH 2 μ → lpNorm JH 2 μ ≤ C₂ →
    MemLp (J X) 2 μ → lpNorm (J X) 2 μ ≤ X₂ → MemLp (J P) 2 μ → lpNorm (J P) 2 μ ≤ P₂ →
    MemLp (J X) ∞ μ₀ → lpNorm (J X) ∞ μ₀ ≤ X₀ → MemLp (J P) ∞ μ₀ → lpNorm (J P) ∞ μ₀ ≤ P₀ →
    ContDiffOn ℝ ∞ F S' ∧ MemLp (J F) 2 μ ∧ lpNorm (J F) 2 μ ≤ X₂+P₂+2*C₂ ∧
      MemLp (J F) ∞ μ₀ ∧ lpNorm (J F) ∞ μ₀ ≤ X₀+P₀+2*C₀ := by
  intro p S Ω S' A w X P F μ μ₀ J JH hv hb hc hell hσ hG hH hEq hCtop hCLp hC₂
    hX₂ hX₂cap hP₂ hP₂cap hX₀ hX₀cap hP₀ hP₀cap
  have hp : 0 < p := by dsimp only [p]; positivity
  have hw : ContDiff ℝ ∞ w := (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk
    (contDiff_snd.comp contDiff_snd)
  have hwMap : MapsTo w S' Ω := fun _ hz => ⟨⟨hz.1,mem_univ _⟩,mem_univ _⟩
  let U (z : ℝ × (Space × ℝ)) := (A G (w z)).fst
  have hMean : ContDiffOn ℝ ∞ (fun z : SpaceTime => averageOf p (fun θ => G (z,θ))) S :=
    (intervalIntegral_contDiffOn_product (isClosed_Icc.prod isClosed_univ)
      ((convex_Icc _ _).prod convex_univ) ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ) hp.le hG).const_smul p⁻¹
  have hU : ContDiffOn ℝ ∞ U S' :=
    ((hG.sub (hMean.comp contDiff_fst.contDiffOn (fun _ hz => hz.1))).comp hw.contDiffOn hwMap).fst
  have hF : ContDiffOn ℝ ∞ F S' :=
    (profileTransverseSpatialInput_contDiffOn hT hp.le hv hb hc hell hσ hG).comp hw.contDiffOn hwMap
  have hJac : ContDiffOn ℝ ∞ (velocityJacobian v) S := (profile_timeJet_spatialSliceDerivative hT isOpen_univ hv 0).1
  let L : (Space →L[ℝ] Space) →L[ℝ] (Space →L[ℝ] Space) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ)).toLinearIsometry.toContinuousLinearMap
  have hSkew : ContDiffOn ℝ ∞ (velocitySkew v) S := hJac.sub (L.contDiff.comp_contDiffOn hJac)
  have hX : ContDiffOn ℝ ∞ X S' := (hell.comp hw.contDiffOn hwMap).smul
    (((hSkew.clm_apply hb).comp (contDiff_fst.comp hw).contDiffOn (fun z hz => (hwMap hz).1)))
  have hFormula : F = fun z => (X z+-P z)+U z := by
    funext z
    dsimp only [F,profileTransverseSpatialInput,X,P,U,A,w]
    rw [Prod.fst_sub]
    abel_nf
  have hP : ContDiffOn ℝ ∞ P S' := by
    apply ((hX.add hU).sub hF).congr
    intro z hz
    rw [hFormula]
    apply (eq_sub_iff_add_eq).2
    calc
      P z + ((X z + -P z) + U z) = (X z + U z) + (P z + -P z) := by ac_rfl
      _ = X z + U z := by rw [add_neg_cancel, add_zero]
  have hJ : J F = (J X-J P)+J U := by
    have hOuter : J (fun z => (X z+-P z)+U z) = J (fun z => X z+-P z)+J U :=
      spatialMixedWord_add hT (hX.add hP.neg) hU j m t q
    have hInner : J (fun z => X z+-P z) = J X+J (fun z => -P z) :=
      spatialMixedWord_add hT hX hP.neg j m t q
    have hNeg : J (fun z => -P z) = -J P := spatialMixedWord_neg hT hP j m t q
    rw [hFormula,hOuter,hInner,hNeg,sub_eq_add_neg]
  let μx := densityMeasure (fun x : Space => (conjugatingWeight a R x)^2)
  have hμx : IsLocallyFiniteMeasure μx := IsLocallyFiniteMeasure.withDensity_ofReal
    (((conjugatingWeight_contDiff a R).pow 2).continuous)
  let : SigmaFinite μx := sigmaFinite_of_locallyFinite
  have hC := profile_centeredVelocity_mixedWord_le hT hp (μ := μx) G H t j m q hH hEq hCtop hCLp hC₂
  have hPos : 0 ≤ C₀ := (norm_nonneg _).trans (hCtop 0 0 ⟨le_rfl,hp.le⟩)
  have hAngle : ∀ᵐ z ∂μ₀, z.2 ∈ Icc 0 p := by
    change ∀ᵐ z ∂profileCylinderMeasure 0 R, z.2 ∈ Icc 0 p
    rw [unweightedProfileCylinder_restrict]
    exact (ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ico)).mono
      (fun z hz => Ico_subset_Icc_self hz.2)
  have hUCont : Continuous (J U) :=
    continuous_orderedWordJet_smul transverseLabelAngleAxis q (profileSlabTimeSlice_contDiff hT hU j t) m
  have hAE : ∀ᵐ z ∂μ₀, ‖J U z‖ ≤ 2*C₀ := hAngle.mono (fun z hz => hC.1 z.1 z.2 hz)
  have hU₀ : MemLp (J U) ∞ μ₀ := memLp_top_of_bound hUCont.aestronglyMeasurable _ hAE
  have hU₀cap : lpNorm (J U) ∞ μ₀ ≤ 2*C₀ := by
    rw [← toReal_eLpNorm hU₀.1,eLpNorm_exponent_top]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound hAE)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hTotal {r : ℝ≥0∞} {ν : Measure (Space × ℝ)} (hr : 1 ≤ r) {x g z : ℝ}
      (hX : MemLp (J X) r ν) (hP : MemLp (J P) r ν) (hU : MemLp (J U) r ν)
      (hcX : lpNorm (J X) r ν ≤ x) (hcP : lpNorm (J P) r ν ≤ g) (hcU : lpNorm (J U) r ν ≤ z) :
      MemLp (J F) r ν ∧ lpNorm (J F) r ν ≤ x+g+z := by
    rw [hJ]
    exact ⟨(hX.sub hP).add hU, (lpNorm_add_le (hX.sub hP) hr).trans
      (add_le_add ((lpNorm_sub_le hX hr).trans (add_le_add hcX hcP)) hcU)⟩
  obtain ⟨hF₂,hF₂cap⟩ := hTotal (by norm_num : (1:ℝ≥0∞) ≤ 2) hX₂ hP₂ hC.2.1 hX₂cap hP₂cap hC.2.2
  obtain ⟨hF₀,hF₀cap⟩ := hTotal (le_top : (1:ℝ≥0∞) ≤ ⊤) hX₀ hP₀ hU₀ hX₀cap hP₀cap hU₀cap
  exact ⟨hF,hF₂,hF₂cap,hF₀,hF₀cap⟩

end ChaplyginBlowup.Acoustic
