import ChaplyginBlowup.AcousticDriveSymmetricTrace
import ChaplyginBlowup.AcousticFiniteProducts
import ChaplyginBlowup.SpatialCoefficientTraceAlgebra

/-! Construct the kinetic Sobolev traces of the same acoustic solution
by multiplying the symmetric trace by the actual sound-speed coefficient. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped BoundedContinuousFunction ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open HasContinuousBoundedSpatialDerivativesTo TimeSobolev

set_option maxHeartbeats 15000000 in
/-- Recover the kinetic trace of the same acoustic solution from only
background Sobolev derivatives through `m+2`. -/
theorem AcousticDriveSolution.exists_kineticTraceJets_of_finite_spatial_background
    (m : ℕ) {T cMin : ℝ} {hT : 0 < T} (hcMin : 0 < cMin)
    {c f : SpaceTime → ℝ} {v J : SpaceTime → Space}
    (Z : AcousticDriveSolution T hT c v f J)
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x)))
    (hLo : ∀ (t : Icc (0:ℝ) T) x, cMin ≤ c (t,x))
    (G : List Space → Trace T EnergySpace)
    (hG : ∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => G l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x)))
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (W : List Space → Trace T EnergySpace)
    (hW : ∀ t, HasSpatialWeakDerivativesTo m (fun l => W l t))
    (hRep : ∀ t : Icc (0:ℝ) T, (Z.energyTrace t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      energyPairMap (((c (t,x))^2)⁻¹*(W [] t x).fst,(W [] t x).snd)) :
    ∃ U : List Space → Trace T EnergySpace, U [] = Z.energyTrace ∧
      ∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t) := by
  let I := Icc (0:ℝ) T
  let P := (energyPairMap.comp (inl ℝ ℝ Space)).comp (WithLp.fstL 2 ℝ ℝ Space)
  let Q := (energyPairMap.comp (inr ℝ ℝ Space)).comp (WithLp.sndL 2 ℝ ℝ Space)
  let c₀ (t : I) (x : Space) := c (t,x)
  let A (t : I) (x : Space) := ((c₀ t x)^2)⁻¹ • P+Q
  have hc₀ (t : I) : ContDiff ℝ ∞ (c₀ t) := hc t
  have hnz (t : I) (x : Space) : c₀ t x ≠ 0 := (hcMin.trans_le (hLo t x)).ne'
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight P
  have hA : HasContinuousBoundedSpatialDerivativesTo m A := by
    let g (t : I) (x : Space) := energyPairMap (c₀ t x-1,v (t,x))
    have hg (t : I) : ContDiff ℝ ∞ (g t) :=
      energyPairMap.contDiff.comp (((hc₀ t).sub contDiff_const).prodMk (hv t))
    have hJ := hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace (n := m) le_rfl G g hg hG hG₀
    have hC := hJ.map (WithLp.fstL 2 ℝ ℝ Space) hg
    have hC' : HasContinuousBoundedSpatialDerivativesTo m c₀ := by
      change HasContinuousBoundedSpatialDerivativesTo m (fun t x => c₀ t x-1) at hC
      simpa only [sub_add_cancel] using hC.add (HasContinuousBoundedSpatialDerivativesTo.const (1:ℝ))
        (fun t => (hc₀ t).sub contDiff_const) (fun _ => contDiff_const)
    have hCMul : HasContinuousBoundedSpatialDerivativesTo m (fun t x => c₀ t x*c₀ t x) :=
      hC'.bilinear (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) hC' hc₀ hc₀
    have hC₂ : HasContinuousBoundedSpatialDerivativesTo m (fun t x => (c₀ t x)^2) := by
      simpa only [pow_two] using hCMul
    have hLo₂ (t : I) (x : Space) : cMin^2 ≤ (c₀ t x)^2 := pow_le_pow_left₀ hcMin.le (hLo t x) 2
    have hI := hC₂.inv (sq_pos_of_pos hcMin) (fun t => (hc₀ t).pow 2) hLo₂
    have hDiff (t : I) : ContDiff ℝ ∞ (fun x => ((c₀ t x)^2)⁻¹) :=
      ((hc₀ t).pow 2).inv (fun x => pow_ne_zero _ (hnz t x))
    exact (hI.map L hDiff).add (HasContinuousBoundedSpatialDerivativesTo.const Q)
      (fun t => L.contDiff.comp (hDiff t)) (fun _ => contDiff_const)
  have hASmooth (t : I) : ContDiff ℝ ∞ (A t) :=
    ((((hc₀ t).pow 2).inv (fun x => pow_ne_zero 2 (hnz t x))).smul
      (contDiff_const (c := P))).add (contDiff_const (c := Q))
  obtain ⟨U,hU,hURep⟩ := exists_trace_spatialJets_of_finiteMultiplier A hASmooth hA W hW
  refine ⟨U,?_,hU⟩
  apply ContinuousMap.ext
  intro t
  apply Lp.ext
  filter_upwards [hURep t,hRep t] with x h₁ h₂
  rw [h₁,h₂]
  simp only [A,P,Q,add_apply,comp_apply,smul_apply,← map_smul,← map_add]
  apply congrArg energyPairMap
  apply Prod.ext <;> simp [WithLp.fstL,WithLp.sndL,inl,inr,smul_eq_mul,c₀]

/-- Spatial-slice spelling retained for the original ordered-variable reader.
This is the same finite-background construction, with no change of hypotheses. -/
theorem AcousticDriveSolution.exists_kineticTraceJets_of_finite_slices
    (m : ℕ) {T cMin : ℝ} {hT : 0 < T} (hcMin : 0 < cMin)
    {c f : SpaceTime → ℝ} {v J : SpaceTime → Space}
    (Z : AcousticDriveSolution T hT c v f J)
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x)))
    (hLo : ∀ (t : Icc (0:ℝ) T) x, cMin ≤ c (t,x))
    (G : List Space → Trace T EnergySpace)
    (hG : ∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => G l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x)))
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (W : List Space → Trace T EnergySpace)
    (hW : ∀ t, HasSpatialWeakDerivativesTo m (fun l => W l t))
    (hRep : ∀ t : Icc (0:ℝ) T, (Z.energyTrace t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      energyPairMap (((c (t,x))^2)⁻¹*(W [] t x).fst,(W [] t x).snd)) :
    ∃ U : List Space → Trace T EnergySpace, U [] = Z.energyTrace ∧
      ∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t) := by
  exact Z.exists_kineticTraceJets_of_finite_spatial_background m hcMin hc hLo G hG hG₀ hv W hW hRep

/-- Compatibility with the smooth spacetime entry. The construction itself
needs only spatial smoothness and the finite continuous Sobolev background. -/
theorem AcousticDriveSolution.exists_kineticTraceJets_of_finite_background
    (m : ℕ) {T cMin : ℝ} {hT : 0 < T} (hcMin : 0 < cMin)
    {c f : SpaceTime → ℝ} {v J : SpaceTime → Space}
    (Z : AcousticDriveSolution T hT c v f J)
    (hc : ContDiffOn ℝ ∞ c (Icc 0 T ×ˢ (univ : Set Space)))
    (hLo : ∀ (t : Icc (0:ℝ) T) x, cMin ≤ c (t,x))
    (G : List Space → Trace T EnergySpace)
    (hG : ∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => G l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x)))
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (W : List Space → Trace T EnergySpace)
    (hW : ∀ t, HasSpatialWeakDerivativesTo m (fun l => W l t))
    (hRep : ∀ t : Icc (0:ℝ) T, (Z.energyTrace t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      energyPairMap (((c (t,x))^2)⁻¹*(W [] t x).fst,(W [] t x).snd)) :
    ∃ U : List Space → Trace T EnergySpace, U [] = Z.energyTrace ∧
      ∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t) := by
  apply Z.exists_kineticTraceJets_of_finite_spatial_background m hcMin _ hLo G hG hG₀ hv W hW hRep
  intro t
  exact contDiffOn_univ.mp
    (hc.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨t.property,mem_univ x⟩))

end ChaplyginBlowup.Acoustic
