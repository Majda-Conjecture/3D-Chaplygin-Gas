import ChaplyginBlowup.LeadingProfileGramCoordinates
import ChaplyginBlowup.SoundProfileLeadingHomogeneousTime

/-! The homogeneous trace is the Gram coordinate of the actual leading
wave. The trace extension agrees with that coordinate throughout its label cylinder. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Ray TimeSobolev Variational

private theorem traceField_of_closedCylinder {T : ℝ} (hT : 0 < T) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set (Space × ℝ)}
    {F : ℝ × (Space × ℝ) → E} (hF : ContDiffOn ℝ ∞ F (Icc (0:ℝ) T ×ˢ D)) :
    ∃ W : (Space × ℝ) → Trace T E,
      EqOn (fun z => traceExtension hT.le (W z.2) z.1) F (Icc (0:ℝ) T ×ˢ D) := by
  classical
  let I := Icc (0:ℝ) T
  have hCont (x : Space × ℝ) (hx : x ∈ D) : Continuous (fun t : I => F (t,x)) :=
    hF.continuousOn.comp_continuous (continuous_subtype_val.prodMk continuous_const)
      (fun t => ⟨t.property,hx⟩)
  let W (x : Space × ℝ) : Trace T E := if hx : x ∈ D then ⟨fun t => F (t,x),hCont x hx⟩ else 0
  refine ⟨W,?_⟩
  rintro ⟨t,x⟩ hz
  change (W x) (projIcc 0 T hT.le t) = F (t,x)
  rw [projIcc_of_mem hT.le hz.1]
  simp only [W,dif_pos hz.2]
  rfl

set_option maxHeartbeats 17500000 in
/-- Construct the label trace and its generator from the original leading
amplitude and actual transported frame, retaining their pointwise readout. -/
theorem exists_leadingProfile_labelTrace_of_actualAmplitude {T : ℝ} (hT : 0 < T)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {O : Set Space} (X v b a : SpaceTime → Space) (f : ℝ → ℝ)
    (Q Q₁ : Space → Trace T (E →L[ℝ] Space)) :
    let I := Icc (0:ℝ) T
    let D := O ×ˢ (univ : Set ℝ)
    let Ω := I ×ˢ D
    let Qf (z : ℝ × (Space × ℝ)) := traceExtension hT.le (Q z.2.1) z.1
    let Q₁f (z : ℝ × (Space × ℝ)) := traceExtension hT.le (Q₁ z.2.1) z.1
    let P (z : ℝ × (Space × ℝ)) := (Ring.inverse (gramOperator (Qf z))).comp (Qf z).adjoint
    let κ (z : ℝ × (Space × ℝ)) := f z.2.2 • a (z.1,X (z.1,z.2.1))
    let B (z : ℝ × (Space × ℝ)) := -(2:ℝ) • (P z).comp (Q₁f z)
    ContDiffOn ℝ ∞ Q₁f Ω → ContDiffOn ℝ ∞ P Ω → ContDiffOn ℝ ∞ κ Ω →
    (∀ y ∈ O, ∀ t : I, IsUnit (gramOperator (Q y t))) →
    (∀ y ∈ O, ∀ t : I, HasDerivWithinAt (traceExtension hT.le (Q y))
      (Q₁ y t) I (t:ℝ) ∧ Q₁ y t = (velocityJacobian v (t,X (t,y))).comp (Q y t)) →
    (∀ y ∈ O, ∀ t : I, b (t,X (t,y)) ≠ 0 ∧
      Set.range (Q y t) = {z : Space | ⟪b (t,X (t,y)),z⟫_ℝ = 0}) →
    (∀ y ∈ O, ∀ (t : I) θ, ⟪b (t,X (t,y)),κ (t,(y,θ))⟫_ℝ = 0) →
    (∀ y ∈ O, ∀ (t : I) θ, let z : SpaceTime := (t,X (t,y))
      HasDerivWithinAt (fun s => κ (s,(y,θ)))
        (amplitudeRhs (velocityJacobian v z) (b z) (κ (t,(y,θ)))) I (t:ℝ)) →
    ∃ (Btr : (Space × ℝ) → Trace T (E →L[ℝ] E)) (W : (Space × ℝ) → Trace T E),
      let Bf (z : ℝ × (Space × ℝ)) := traceExtension hT.le (Btr z.2) z.1
      let Wf (z : ℝ × (Space × ℝ)) := traceExtension hT.le (W z.2) z.1
      ContDiffOn ℝ ∞ Bf Ω ∧ ContDiffOn ℝ ∞ Wf Ω ∧ EqOn Bf B Ω ∧
      EqOn Wf (fun z => P z (κ z)) Ω ∧
      (∀ y ∈ O, ∀ (t : I) θ, κ (t,(y,θ)) = Qf (t,(y,θ)) (Wf (t,(y,θ)))) ∧
      ∀ x ∈ D, ∀ t : I, HasDerivWithinAt (traceExtension hT.le (W x))
        (Btr x t (W x t)) I (t:ℝ) := by
  intro I D Ω Qf Q₁f P κ B hQ₁ hP hκ hUnit hQ hRange hTang hRate
  have hB : ContDiffOn ℝ ∞ B Ω := (hP.clm_comp hQ₁).const_smul (-(2:ℝ))
  let w (z : ℝ × (Space × ℝ)) := P z (κ z)
  have hw : ContDiffOn ℝ ∞ w Ω := hP.clm_apply hκ
  obtain ⟨Btr,hBtr⟩ := traceField_of_closedCylinder hT hB
  obtain ⟨W,hW⟩ := traceField_of_closedCylinder hT hw
  have hQRead (t : I) (x : Space × ℝ) : Qf (t,x) = Q x.1 t := by
    simp only [Qf,traceExtension,projIcc_of_mem hT.le t.property]
    rfl
  have hQ₁Read (t : I) (x : Space × ℝ) : Q₁f (t,x) = Q₁ x.1 t := by
    simp only [Q₁f,traceExtension,projIcc_of_mem hT.le t.property]
    rfl
  have hWRead (t : I) {x : Space × ℝ} (hx : x ∈ D) : W x t = w (t,x) := by
    have h := hW (show ((t:ℝ),x) ∈ Ω from ⟨t.property,hx⟩)
    simpa only [traceExtension,projIcc_of_mem hT.le t.property] using h
  have hBRead (t : I) {x : Space × ℝ} (hx : x ∈ D) : Btr x t = B (t,x) := by
    have h := hBtr (show ((t:ℝ),x) ∈ Ω from ⟨t.property,hx⟩)
    simpa only [traceExtension,projIcc_of_mem hT.le t.property] using h
  have hRep (y : Space) (hy : y ∈ O) (t : I) (θ : ℝ) :
      κ (t,(y,θ)) = Qf (t,(y,θ)) (traceExtension hT.le (W (y,θ)) t) := by
    have hx : (y,θ) ∈ D := ⟨hy,mem_univ _⟩
    change _ = Qf (t,(y,θ)) (traceExtension hT.le (W (y,θ)) t)
    rw [traceExtension,projIcc_of_mem hT.le t.property,hWRead t hx]
    have hz : κ (t,(y,θ)) ∈ Set.range (Q y t) := (hRange y hy t).2.symm ▸ hTang y hy t θ
    obtain ⟨e,he⟩ := hz
    change κ (t,(y,θ)) = gramProjection (Qf (t,(y,θ))) (κ (t,(y,θ)))
    rw [hQRead,← he,gramProjection_eq_self_of_range _ (hUnit y hy t)]
  refine ⟨Btr,W,hB.congr hBtr,hw.congr hW,hBtr,hW,hRep,?_⟩
  rintro ⟨y,θ⟩ hx t
  let q := traceExtension hT.le (Q y)
  let u (s : ℝ) := κ (s,(y,θ))
  let w₀ := traceExtension hT.le (W (y,θ))
  let A := velocityJacobian v (t,X (t,y))
  have hWc : ContDiffOn ℝ ∞ (fun s => w (s,(y,θ))) I :=
    hw.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hs => ⟨hs,hx⟩)
  have hCon : EqOn w₀ (fun s => w (s,(y,θ))) I := fun s hs =>
    hW (show (s,((y,θ):Space × ℝ)) ∈ Ω from ⟨hs,hx⟩)
  have hD := ((hWc.congr hCon).differentiableOn (by simp) t t.property).hasDerivWithinAt
  have hq : q t = Q y t := hQRead t (y,θ)
  have hqRate : HasDerivWithinAt q (A.comp (q t)) I (t:ℝ) := by
    rw [hq,← (hQ y hx.1 t).2]
    exact (hQ y hx.1 t).1
  have hRepr : EqOn u (fun s => q s (w₀ s)) I := fun s hs => hRep y hx.1 ⟨s,hs⟩ θ
  have h := normalizedHomogeneousCoordinates_hasDerivWithinAt t.property (uniqueDiffOn_Icc hT t t.property)
    q A (b (t,X (t,y))) u w₀ _ hqRate (hRange y hx.1 t).1
    (hq.symm ▸ (hRange y hx.1 t).2) (hq.symm ▸ hUnit y hx.1 t) hRepr (hRate y hx.1 t θ) hD
  apply h.congr_deriv
  rw [hBRead t hx]
  change _ = (-(2:ℝ) • (P (t,(y,θ))).comp (Q₁f (t,(y,θ)))) (W (y,θ) t)
  rw [hQ₁Read, (hQ y hx.1 t).2]
  have hw₀ : w₀ t = W (y,θ) t := by
    simp only [w₀,traceExtension,projIcc_of_mem hT.le t.property]
    rfl
  have hu : u t = Q y t (W (y,θ) t) := by
    have hh : u t = q t (w₀ t) := hRepr t.property
    rwa [hq,hw₀] at hh
  rw [hq,hu]
  simp only [A,P,hQRead,smul_apply,comp_apply]

end ChaplyginBlowup.Acoustic
