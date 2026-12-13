import ChaplyginBlowup.CorrectedTransportWords
import ChaplyginBlowup.JacobiMaterialScalarBalance
import ChaplyginBlowup.CorrectedMaterialSobolevSum

/-! The along-flow trace for the exact z and Dz just estimated. The
spatial representatives and differentiated equations come from the
same two mass fields on the full physical slab. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

/-- For the empty word retain the given mass field itself. For positive
orders use the joint representative of its actual Bochner derivative. -/
def massSpatialWord {T : ℝ} {ρ : SpaceTime → ℝ} (f : MassSlabL2 T ρ)
    (J : List Space → spaceFirstL2 T) : List Space → SpaceTime → Space
  | [] => f
  | e::l => ((slabL2Slices T).symm ((slabSpatialSlices T).symm (J (e::l))) : SlabFields T)

theorem massSpatialWord_properties {T C : ℝ} {m : ℕ} {ρ : SpaceTime → ℝ}
    (hC : ∀ᵐ y ∂slabVolume T, ρ y ≤ C)
    (f : MassSlabL2 T ρ) (V : TimeL2 T SpatialL2)
    (hV : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), V t x = f (t,x))
    (J : List Space → spaceFirstL2 T) (h₀ : J [] = slabSpatialSlices T V)
    (hJ : HasSpatialWeakDerivativesTo m J) :
    let U (l : List Space) := (slabSpatialSlices T).symm (J l)
    HasTimeL2SpatialWeakDerivativesTo m U ∧ ∀ l : List Space,
      MemLp (massSpatialWord f J l) 2 (slabMassMeasure T ρ) ∧
      ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), U l t x = massSpatialWord f J l (t,x) := by
  intro U
  refine ⟨?_,?_⟩
  · intro l e hl
    apply ae_isSpatialWeakDerivative_of_slabSpatialSlices
    simpa only [U,LinearIsometryEquiv.apply_symm_apply] using hJ l e hl
  intro l
  cases l with
  | nil =>
    refine ⟨Lp.memLp f,?_⟩
    simpa only [U,h₀,LinearIsometryEquiv.symm_apply_apply,massSpatialWord] using hV
  | cons e l =>
    let w := (slabL2Slices T).symm (U (e::l))
    have hm : MemLp (w : SpaceTime → Space) 2 (slabVolume T) := (slabVolume_eq_prod T).symm ▸ Lp.memLp w
    refine ⟨(hm.smul_measure ENNReal.ofReal_ne_top).mono_measure (slabMassMeasure_le_smul_volume hC),?_⟩
    have he := slabL2Slices_ae w
    simpa only [w,U,massSpatialWord,LinearIsometryEquiv.apply_symm_apply] using he

set_option maxHeartbeats 5200000 in
/-- Mass material derivative and the two slab Sobolev fields produce the
physical time trace, including its Hilbert trace constant for every derivative.
No time-continuity of the forcing F occurs among the inputs. -/
theorem exists_correctedFlowTrace_of_massMaterialSobolev {T a A : ℝ} (hT : 0 < T)
    (ha : 0 < a) (e : ℝ → Space ≃ₜ Space) {v : SpaceTime → Space} {c : SpaceTime → ℝ}
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U) :
    let I := Icc (0:ℝ) T
    let slab := I ×ˢ (univ : Set Space)
    let X (y : SpaceTime) := e y.1 y.2
    let Y (y : SpaceTime) := (e y.1).symm y.2
    let ρ (y : SpaceTime) := (c y)⁻¹
    let γ := relativeMassResidual ρ v
    let μ := slabMassMeasure T ρ
    slab ⊆ O → slab ⊆ U → ContDiffOn ℝ ∞ X O → Measurable X →
    ContDiffOn ℝ ∞ Y U → Measurable Y → ContDiffOn ℝ ∞ v U →
    ContDiffOn ℝ ∞ c U → Measurable c → (∀ y ∈ U, 0 < c y) →
    MapsTo (flowLift X) O U → EqOn (directional (1,0) X) (v ∘ flowLift X) O →
    (∀ y ∈ O, 0 < lagrangianMass X ρ y) → MemLp γ ⊤ μ →
    (∀ y ∈ slab, a ≤ ρ y ∧ ρ y ≤ A) →
    ∀ {b m : ℕ} (V : List Space → Trace T EnergySpace),
    (∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => V l t)) →
    (∀ t, ∀ᵐ x ∂(volume : Measure Space), V [] t x = energyPairMap (c (t,x)-1,v (t,x))) →
    ∀ (N : MassSlabL2 T ρ →L[ℝ] TimeL2 T SpatialL2),
    (∀ f : MassSlabL2 T ρ, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), N f t x = f (t,x)) →
    ∀ (z F : MassSlabL2 T ρ), IsWeakMassMaterialDerivative ρ v z F →
    ∀ {L H L' H' : ℝ}, HasSlabSobolevBounds b m (N z) L H → HasSlabSobolevBounds b m (N F) L' H' →
    ∃ (Z J : List Space → spaceFirstL2 T) (W : List Space → Trace T SpatialL2),
      Z [] = slabSpatialSlices T (N z) ∧ J [] = slabSpatialSlices T (N F) ∧
      HasSpatialWeakDerivativesTo m Z ∧ HasSpatialWeakDerivativesTo m J ∧
      labelTimeSobolevNorm Z b ≤ L ∧ labelTimeSobolevNorm Z m ≤ H ∧
      labelTimeSobolevNorm J b ≤ L' ∧ labelTimeSobolevNorm J m ≤ H' ∧
      (∀ l : List Space, l.length ≤ m → traceToLp hT.le (W l) = (slabSpatialSlices T).symm (Z l)) ∧
      (∀ t, HasSpatialWeakDerivativesTo m (fun l => W l t)) ∧
      (∀ l : List Space, l.length ≤ m →
        let z' := massSpatialWord z Z
        let F' := massSpatialWord F J
        ‖W l‖ ≤ (Real.sqrt a)⁻¹*(lpNorm (z' l) 2 μ / Real.sqrt T+
          Real.sqrt T*lpNorm (fun y => correctedTransportWord v z' F' l y+(γ y/2) • z' l y) 2 μ)) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), traceExtension hT.le (W []) t x = z (t,x)) := by
  intro I slab X Y ρ γ μ hS hS' hX hXm hY hYm hv hc hcm hpos hMap hFlow hw hγ hRange
    b m V hV hV₀ N hN z F hEq L H L' H' hz hF
  obtain ⟨Z,hZ₀,hZ,hZL,hZH⟩ := hz
  obtain ⟨J,hJ₀,hJ,hJL,hJH⟩ := hF
  have hInt : (slabInterior T : Set SpaceTime) ⊆ slab := fun y hy => ⟨Ioo_subset_Icc_self hy.1,hy.2⟩
  have hUpper : ∀ᵐ y ∂slabVolume T, ρ y ≤ A := (ae_restrict_mem (slabInterior T).isOpen.measurableSet).mono fun y hy => (hRange y (hInt hy)).2
  obtain ⟨hZt,hZp⟩ := massSpatialWord_properties hUpper z (N z) (hN z) Z hZ₀ hZ
  obtain ⟨hJt,hJp⟩ := massSpatialWord_properties hUpper F (N F) (hN F) J hJ₀ hJ
  have hSlice (t : I) : ∀ x : Space, ((t:ℝ),x) ∈ U := fun x => hS' ⟨t.2,mem_univ x⟩
  have hvS (t : I) : ContDiff ℝ ∞ (fun x : Space => v (t,x)) :=
    contDiffOn_univ.mp (hv.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun x _ => hSlice t x)
  have hcS (t : I) : ContDiff ℝ ∞ (fun x : Space => c (t,x)) :=
    contDiffOn_univ.mp (hc.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun x _ => hSlice t x)
  let f (t : I) (x : Space) := energyPairMap (c (t,x)-1,v (t,x))
  have hf (t : I) : ContDiff ℝ ∞ (f t) :=
    energyPairMap.contDiff.comp (((hcS t).sub contDiff_const).prodMk (hvS t))
  have hCap := (hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace (n := m) le_rfl V f hf hV hV₀).map
    (WithLp.sndL 2 ℝ ℝ Space) hf
  let z' := massSpatialWord z Z
  let F' := massSpatialWord F J
  have hUₛ := hInt.trans hS'
  have hρ : ContDiffOn ℝ ∞ ρ U := hc.inv fun y hy => (hpos y hy).ne'
  have hEq' := hEq.componentBalance (hc.mono hUₛ) (hv.mono hUₛ) hcm
    (fun y hy => hpos y (hUₛ hy)) ha (fun y hy => (hRange y (hInt hy)).1)
  obtain ⟨W,hId,hWords,hBound,_⟩ := exists_sobolevTrace_of_correctedMaterialEquation hT e
    (v := v) (ρ := ρ) hO hU hS hS' hX hXm hY hYm hv hρ hcm.inv
    (fun y hy => inv_pos.mpr (hpos y hy)) hMap hFlow hw hγ ha hRange m z' F'
    (fun l => (slabSpatialSlices T).symm (Z l)) (fun l => (slabSpatialSlices T).symm (J l))
    hZt hJt (fun l _ => ⟨(hZp l).1,(hJp l).1⟩)
    (fun l _ => ⟨(hZp l).2,(hJp l).2⟩) hEq'
    (correctedTransportWord_memLp (hv.mono hUₛ) hCap hvS z' F' (fun l _ => (hZp l).1) (fun l _ => (hJp l).1))
  refine ⟨Z,J,W,hZ₀,hJ₀,hZ,hJ,hZL,hZH,hJL,hJH,hId,hWords,hBound,?_⟩
  have hBase := hId [] (Nat.zero_le _)
  rw [hZ₀,LinearIsometryEquiv.symm_apply_apply] at hBase
  have hExt := traceToLp_ae hT.le (W [])
  rw [hBase] at hExt
  filter_upwards [hExt,hN z] with t ht hrep
  rw [← ht]
  exact hrep

end ChaplyginBlowup.Acoustic
