import ChaplyginBlowup.AcousticEnergyProjection
import ChaplyginBlowup.AcousticWeightedForces
import ChaplyginBlowup.SpatialWeakTranslationOperator
import ChaplyginBlowup.TimeL2LocalSpatialMultiplier

/-! The exogenous part of the weighted symmetric acoustic equation is
obtained from the original forcing and the same physical velocity.
In the scalar equation the two powers of sound speed cancel on the
original forcing. The remaining velocity term is a local multiplier. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

local notation "AcousticFibre" => WithLp 2 (ℝ × Space)

def weightedVelocityAcousticSource (a R : ℝ) (c γ : SpaceTime → ℝ)
    (v : SpaceTime → Space) (z : SpaceTime) : AcousticFibre →L[ℝ] AcousticFibre :=
  let g := conjugatingLogGradient a R z.2
  let D := (γ z+⟪v z,g⟫) • ContinuousLinearMap.id ℝ Space-(2:ℝ) • velocityJacobian v z
  let S := (-c z) • innerSL ℝ g
  (energyPairMap.comp (S.prod D)).comp (WithLp.sndL 2 ℝ ℝ Space)

theorem weightedVelocityAcousticSource_apply (a R : ℝ) (c γ : SpaceTime → ℝ)
    (v : SpaceTime → Space) (z : SpaceTime) (u : Space) :
    weightedVelocityAcousticSource a R c γ v z (energyPairMap (0,u)) =
      energyPairMap (-c z*⟪conjugatingLogGradient a R z.2,u⟫,
        ((γ z+⟪v z,conjugatingLogGradient a R z.2⟫) • ContinuousLinearMap.id ℝ Space-
          (2:ℝ) • velocityJacobian v z) u) := rfl

set_option maxHeartbeats 1800000 in
theorem weightedVelocityAcousticSource_contDiffOn {O : Set SpaceTime} (hO : IsOpen O)
    {a R : ℝ} (hR : 0 < R) {c γ : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ContDiffOn ℝ ∞ c O) (hγ : ContDiffOn ℝ ∞ γ O) (hv : ContDiffOn ℝ ∞ v O) :
    ContDiffOn ℝ ∞ (weightedVelocityAcousticSource a R c γ v) O := by
  let g (z : SpaceTime) := conjugatingLogGradient a R z.2
  let D (z : SpaceTime) :=
    (γ z+⟪v z,g z⟫) • ContinuousLinearMap.id ℝ Space-(2:ℝ) • velocityJacobian v z
  let S (z : SpaceTime) := (-c z) • innerSL ℝ (g z)
  have hg : ContDiffOn ℝ ∞ g O :=
    ((conjugatingLogGradient_contDiff a hR).comp contDiff_snd).contDiffOn
  have hD : ContDiffOn ℝ ∞ D O := ((hγ.add (hv.inner ℝ hg)).smul contDiffOn_const).sub
    ((contDiffOn_const (c := (2:ℝ))).smul (velocityJacobian_contDiffOn hO hv))
  have hS : ContDiffOn ℝ ∞ S O :=
    hc.neg.smul ((innerSL ℝ (E := Space)).contDiff.comp_contDiffOn hg)
  let L := energyPairMap.comp (inl ℝ ℝ Space)
  let M := energyPairMap.comp (inr ℝ ℝ Space)
  let P := WithLp.sndL 2 ℝ ℝ Space
  have hL : ContDiffOn ℝ ∞ (fun _ : SpaceTime => L) O := contDiffOn_const
  have hM : ContDiffOn ℝ ∞ (fun _ : SpaceTime => M) O := contDiffOn_const
  have hP : ContDiffOn ℝ ∞ (fun _ : SpaceTime => P) O := contDiffOn_const
  have he : weightedVelocityAcousticSource a R c γ v =
      fun z => (L.comp ((S z).comp P))+(M.comp ((D z).comp P)) := by
    funext z
    apply ContinuousLinearMap.ext
    intro y
    change energyPairMap (S z (P y),D z (P y)) =
      energyPairMap (S z (P y),0)+energyPairMap (0,D z (P y))
    rw [← map_add,Prod.mk_add_mk,add_zero,zero_add]
  rw [he]
  exact (hL.clm_comp (hS.clm_comp hP)).add (hM.clm_comp (hD.clm_comp hP))

theorem weightedVelocityAcousticSource_add_input {a R : ℝ}
    {c γ f : SpaceTime → ℝ} {v u F : SpaceTime → Space} {z : SpaceTime} (hc : c z ≠ 0) :
    energyPairMap (conjugatingWeight a R z.2*f z,conjugatingWeight a R z.2 • F z) +
      weightedVelocityAcousticSource a R c γ v z (energyPairMap (0,u z)) =
      energyPairMap (c z^2*weightedScalarBase a R c f u z,weightedPressureBase a R v u F γ z) := by
  rw [weightedVelocityAcousticSource_apply,← map_add,Prod.mk_add_mk]
  apply congrArg energyPairMap
  apply Prod.ext
  · let g := ⟪conjugatingLogGradient a R z.2,u z⟫
    let W := conjugatingWeight a R z.2
    change W*f z+(-c z)*g = c z^2*((c z)⁻¹^2*W*f z-(c z)⁻¹*g)
    have h₂ : c z^2*((c z)⁻¹)^2 = 1 := by
      rw [← mul_pow,mul_inv_cancel₀ hc,one_pow]
    have h₁ : c z^2*(c z)⁻¹ = c z := by
      rw [pow_two,mul_assoc,mul_inv_cancel₀ hc,mul_one]
    calc
      _ = (c z^2*((c z)⁻¹)^2)*W*f z-(c z^2*(c z)⁻¹)*g := by
        rw [h₂,h₁,one_mul]
        ring
      _ = _ := by ring
  · let A := (γ z+⟪v z,conjugatingLogGradient a R z.2⟫) • ContinuousLinearMap.id ℝ Space
    let B := (2:ℝ) • velocityJacobian v z
    change conjugatingWeight a R z.2 • F z+(A-B) (u z) =
      conjugatingWeight a R z.2 • F z-(B-A) (u z)
    simp only [sub_apply]
    abel

set_option maxHeartbeats 3600000 in
theorem exists_weightedAcousticExogenous_spatialJets {T a R : ℝ} (hT : 0 < T) (n : ℕ)
    {c γ f : SpaceTime → ℝ} {v u F : SpaceTime → Space}
    (hC : ∀ t ∈ Icc 0 T, ∀ x, c (t,x) ≠ 0)
    (U : List Space → TimeL2 T SpatialL2) (hU : HasTimeL2SpatialWeakDerivativesTo n U)
    (hU₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), U [] t x = u (t,x))
    (J : List Space → TimeL2 T EnergySpace) (hJ : HasTimeL2SpatialWeakDerivativesTo n J)
    (hJ₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      J [] t x = energyPairMap (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x))) :
    let I := Icc (0:ℝ) T
    let K (t : I) (x : Space) := weightedVelocityAcousticSource a R c γ v (t,x)
    ∀ (hK : ∀ t, ContDiff ℝ ∞ (K t)) (b : List Space → ℝ) (L : List Space → ℝ≥0)
      (hb : ∀ t l x, ‖orderedDerivative l (K t) x‖ ≤ b l),
    (∀ l t s x, ‖orderedDerivative l (K t) x-orderedDerivative l (K s) x‖ ≤ L l*dist t s) →
    ∃ X : List Space → TimeL2 T EnergySpace, HasTimeL2SpatialWeakDerivativesTo n X ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        X [] t x = energyPairMap
          (c (t,x)^2*weightedScalarBase a R c f u (t,x),weightedPressureBase a R v u F γ (t,x))) ∧
      ∀ l, ∀ᵐ t ∂timeMeasure T,
        let s := projIcc 0 T hT.le t
        let A := spatialOrderedMultiplier (hK s) b (hb s)
        let V (j : List Space) := (acousticVectorInsert.compLpL 2 (timeMeasure T) (U j)) t
        X l t = J l t+orderedJetProduct A V l := by
  intro I K hK b L hb hL
  let τ := timeMeasure T
  let V (l : List Space) := acousticVectorInsert.compLpL 2 τ (U l)
  have hInsert (e : Space) {x y : SpatialL2} (h : IsSpatialWeakDerivative e x y) :
      IsSpatialWeakDerivative e (acousticVectorInsert x) (acousticVectorInsert y) :=
    IsSpatialWeakDerivative.compLpL (E := Space) (F := AcousticFibre) h
      (energyPairMap.comp (inr ℝ ℝ Space))
  have hV : HasTimeL2SpatialWeakDerivativesTo n V := hU.map acousticVectorInsert hInsert
  have hProduct := exists_timeL2_spatialJets_of_localMultiplier (E := AcousticFibre)
    hT.le n K hK b L hb hL V hV
  rcases hProduct with ⟨D,hD,hVal,hDRep⟩
  refine ⟨J+D,hJ.add hD,?_,?_⟩
  · have hTime : ∀ᵐ t ∂τ, t ∈ Ioc (0:ℝ) T := ae_restrict_mem measurableSet_Ioc
    have hv : ∀ᵐ t ∂τ, V [] t = acousticVectorInsert (U [] t) :=
      acousticVectorInsert.coeFn_compLpL (U [])
    filter_upwards [Lp.coeFn_add (J []) (D []),hJ₀,hU₀,hDRep,hv,hTime]
      with t hSum hJt hUt hDt hVt ht
    let s : I := ⟨t,Ioc_subset_Icc_self ht⟩
    have hs : projIcc 0 T hT.le t = s := projIcc_of_mem hT.le s.property
    have hDrep : ∀ᵐ x ∂(volume : Measure Space),
        D [] t x = K s x (energyPairMap (0,u (t,x))) := by
      change ∀ᵐ x ∂(volume : Measure Space), D [] t x =
        K (projIcc 0 T hT.le t) x (V [] t x) at hDt
      rw [hs,hVt] at hDt
      filter_upwards [hDt,acousticVectorInsert_ae (U [] t),hUt] with x hx hIns hUtx
      rw [hx,hIns,hUtx]
    change ∀ᵐ x ∂(volume : Measure Space), (J []+D []) t x = _
    change (J []+D []) t = J [] t+D [] t at hSum
    rw [hSum]
    filter_upwards [Lp.coeFn_add (J [] t) (D [] t),hJt,hDrep] with x hsum hJx hDx
    change (J [] t+D [] t) x = _
    change (J [] t+D [] t) x = J [] t x+D [] t x at hsum
    rw [hsum,hJx,hDx]
    change energyPairMap (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x)) +
      weightedVelocityAcousticSource a R c γ v (t,x) (energyPairMap (0,u (t,x))) = _
    exact weightedVelocityAcousticSource_add_input (a := a) (R := R) (c := c) (γ := γ) (f := f)
      (v := v) (u := u) (F := F) (z := (t,x)) (hC t (Ioc_subset_Icc_self ht) x)
  · intro l
    filter_upwards [Lp.coeFn_add (J l) (D l),hVal l] with t ht hd
    let s := projIcc 0 T hT.le t
    let A := spatialOrderedMultiplier (hK s) b (hb s)
    change D l t = orderedJetProduct A (fun j => V j t) l at hd
    change (J l+D l) t = J l t+D l t at ht
    exact ht.trans (congrArg (J l t + ·) hd)

end ChaplyginBlowup.Acoustic
