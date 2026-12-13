import ChaplyginBlowup.SoundProfilePreparedCurvatureCost
import ChaplyginBlowup.SoundProfileHessianRadiusPatch
import ChaplyginBlowup.PreparedPacketPhysicalHessianMargins

/-! The Hessian at the actual phase graph, with the interior and exterior
orders of the remainder kept separate. The signed bound transfers to the
physical representative of exactly this finite sum. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Angle DerivativeWeight

set_option maxHeartbeats 17500000 in
theorem ClosedSoundProfilePrefix.phaseGraph_physicalEnthalpyCurvature
    {T w R ℓ L freq Peak D B B₁ B₂ F F₁ C₀ C₁ C₂ Kparent Klead : ℝ} {N : ℕ}
    (hT : 0 < T) (hN : 2 ≤ N) (hw : 0 ≤ w) (hw' : |w| ≤ (3:ℝ)/2) (hR : 1 ≤ R)
    (hfq : 1 ≤ freq) (hPeak : 0 ≤ Peak) (hD : 0 ≤ D)
    {X Y normal a v : SpaceTime → Space} {K : Set Space} {c φ cNew : SpaceTime → ℝ}
    {f : ℝ → ℝ} {amp : Icc (0:ℝ) T → ℝ}
    (P : ClosedSoundProfilePrefix T w R N N X normal K (fun z => (v z,c z)) φ amp
      (fun z => (f z.2 • a z.1,0))) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let old (z : SpaceTime) : SoundState := (v z,c z)
    let U (z : SpaceTime) : SoundState := old z+∑ i ∈ Finset.Icc 1 N,
      (freq⁻¹)^i • (P.mean i z+P.oscillation i (phaseGraph freq φ z))
    let b (z : SpaceTime) := 2*⟪normal z,velocityJacobian v z (a z)⟫/(c z*‖normal z‖^2)
    let e (t : ℝ) (s : SpaceTime → ℝ) (y : Space) := (1-(s (t,y))^2)/2
    let H (t : ℝ) (s : SpaceTime → ℝ) (x : Space) := fderiv ℝ (gradient (e t s)) x
    let HC (s : SpaceTime → ℝ) := velocityJacobian (spatialGradient (chaplyginEnthalpy (fun z => (s z)⁻¹)))
    let slope (z : SpaceTime) := ⟪normal z,velocityJacobian v z (a z)⟫*deriv f (freq*φ z)
    let lead (z : SpaceTime) := leadingPacketEnthalpyHessian (normal z) 1 (slope z)
    let Cw := ‖(snd ℝ Space ℝ).comp soundFibreEquiv.symm.toContinuousLinearMap‖*(16*weight 2 P.A P.r)
    let M := Cw*P.meanCap 2 0
    let C := Cw*(1+∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range 4, (P.meanCap i j+Peak*P.oscillationCap i j))
    let J := ((Finset.Icc 3 N).card:ℝ)
    let R₀ := M+J*C
    let R₁ := M+J*C*D
    let R₂ := M+J*2*C*D^2
    let G := 2*(2*Real.pi)*F
    let Rlead := F*(2*B₁*D+B*D^2)+G*B₂
    let D₀ := B*G+R₀
    let D₁ := G*B₁+B*F*D+R₁
    let D₂ := C₂+(B*F₁*D^2+2*Rlead)+R₂
    let Cerr := C₀*(Rlead+R₂)+D₀*D₂+2*C₁*D₁+D₁^2
    let Ctail := ClosedSoundProfilePrefix.phaseGraph_enthalpyHessian_with_radial_tail.choose
    let A := 9*Ctail*(∑ i ∈ Finset.Icc 2 N,P.meanCap i 0)*weight 4 (max P.A 33) P.r
    let Btail := C₀*A+A*(C₂+A)+A*C₁+(C₁+A)*A
    let Cext := max 1 Btail
    (∀ t : I, 0 < amp t ∧ amp t ≤ Peak) →
    ContDiffOn ℝ ∞ U S → ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ a S →
    ContDiffOn ℝ ∞ normal S → ContDiffOn ℝ ∞ φ S → ContDiff ℝ ∞ f →
    (∀ z ∈ S, c z ≠ 0 ∧ normal z ≠ 0) →
    (∀ (t : I) x, normal (t,x) = gradient (fun y => φ (t,y)) x) →
    (∀ z ∈ S, ∀ β, (P.oscillation 2 (z,β)).snd = b z*normalizedPrimitive (2*Real.pi) f β) →
    Function.Periodic f (2*Real.pi) → averageOf (2*Real.pi) f = 0 →
    (∀ β, |f β| ≤ F) → (∀ β, |deriv f β| ≤ F₁) →
    (∀ (t : I) x, |b (t,x)| ≤ B ∧ ‖gradient (fun y => b (t,y)) x‖ ≤ B₁ ∧
      ‖fderiv ℝ (gradient (fun y => b (t,y))) x‖ ≤ B₂) →
    (∀ (t : I) x i, 1 ≤ i → i ≤ 2 → ‖iteratedFDeriv ℝ i (fun y => (y,φ (t,y))) x‖ ≤ D^i) →
    (∀ (t : I) x, |c (t,x)| ≤ C₀ ∧ ‖gradient (fun y => c (t,y)) x‖ ≤ C₁ ∧
      ‖fderiv ℝ (gradient (fun y => c (t,y))) x‖ ≤ C₂) →
    0 ≤ L → K ⊆ Metric.closedBall 0 (ℓ/2) →
    (∀ (t : I) x, X (t,Y (t,x)) = x) → (∀ (t : I) y, ‖X (t,y)‖ ≤ L*‖y‖) →
    (∀ (t : I) y, y ∉ K → a (t,X (t,y)) = 0) →
    (∀ z ∈ S, DifferentiableAt ℝ c z ∧ DifferentiableAt ℝ cNew z) →
    EqOn cNew (Prod.snd ∘ U) S →
    (∀ (t : I) (x q : Space), ⟪HC c (t,x) q,q⟫ ≤ Kparent*‖q‖^2) →
    (∀ (t : I) (x q : Space), ⟪lead (t,x) q,q⟫ ≤ Klead*‖q‖^2) →
    (∀ (t : I) (x q : Space), ⟪HC cNew (t,x) q,q⟫ ≤
      (Kparent+Klead+Cerr*(freq⁻¹+(freq^2)⁻¹))*‖q‖^2) ∧
    ∀ (t : I) x,
      ‖HC cNew (t,x)-HC c (t,x)-lead (t,x)‖ ≤
        2*Cerr*freq⁻¹*(if ‖x‖ ≤ (ℓ/2)*L then 1 else 0)+
        Cext*((freq^2)⁻¹*radialPowerEnvelope w R ‖x‖) := by
  intro I S old U b e H HC slope lead Cw M C J R₀ R₁ R₂ G Rlead D₀ D₁ D₂ Cerr Ctail A Btail Cext
    hAmp hU hv hc ha hn hφ hf hNonzero hNormal hSound hPeriod hMean hF hF₁ hb hφJet hcJet
    hL hK hXY hX haOff hDiff hAgree hParent hLead
  have hCerr : 0 ≤ Cerr := by
    let t₀ : I := ⟨0,le_rfl,hT.le⟩
    have hR₀ : 0 ≤ P.r := zero_le_one.trans P.radius_one_le
    have hB₀ := (abs_nonneg _).trans (hb t₀ 0).1
    have hB₁ := (norm_nonneg _).trans (hb t₀ 0).2.1
    have hB₂ := (norm_nonneg _).trans (hb t₀ 0).2.2
    have hF₀ := (abs_nonneg _).trans (hF 0)
    have hFd := (abs_nonneg _).trans (hF₁ 0)
    have hc₀ := (abs_nonneg _).trans (hcJet t₀ 0).1
    have hc₁ := (norm_nonneg _).trans (hcJet t₀ 0).2.1
    have hc₂ := (norm_nonneg _).trans (hcJet t₀ 0).2.2
    have hMean₀ := (P.caps_nonneg 2 0).1
    have hSum : 0 ≤ ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range 4, (P.meanCap i j+Peak*P.oscillationCap i j) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => add_nonneg (P.caps_nonneg i j).1
        (mul_nonneg hPeak (P.caps_nonneg i j).2)
    dsimp only [Cerr,D₀,D₁,D₂,Rlead,R₂,R₁,R₀,G,J,M,C,Cw,weight]
    positivity
  have error (t : I) (x : Space) :
      ‖H t (Prod.snd ∘ U) x-H t c x-lead (t,x)‖ ≤ Cerr*(freq⁻¹+(freq^2)⁻¹) := by
    obtain ⟨E,hE,hBound⟩ := P.phaseGraph_enthalpyHessian_of_completedWords hT hN hfq hPeak hD hAmp
      t x 1 (a (t,x)) (by simp) hU hv hc ha hn hφ hf hNonzero (hNormal t x) hSound
      hPeriod hMean hF hF₁ (hb t x).1 (hb t x).2.1 (hb t x).2.2
      (hφJet t x) (hcJet t x).1 (hcJet t x).2.1 (hcJet t x).2.2
    change H t (Prod.snd ∘ U) x-H t c x = lead (t,x)+E at hE
    rw [hE,add_sub_cancel_left]
    exact hBound
  have hOld : EqOn c (Prod.snd ∘ old) S := fun _ _ => rfl
  refine ⟨preparedPacket_physicalEnthalpyHessian_le_of_closedSplit lead hDiff hOld hAgree hParent hLead error,?_⟩
  intro t x
  have hAt (y : Space) : ((t:ℝ),y) ∈ S := ⟨t.property,mem_univ y⟩
  have hc₀ : ContDiff ℝ ∞ (fun y => c (t,y)) := contDiffOn_univ.mp
    (hc.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun y _ => hAt y))
  have hH₀ : HC c (t,x) = H t c x := velocityJacobian_spatialGradient_enthalpy_of_slice_representative
    t x (fun y => (hDiff _ (hAt y)).1) (fun y => hOld (hAt y))
  have hH₁ : HC cNew (t,x) = H t (Prod.snd ∘ U) x :=
    velocityJacobian_spatialGradient_enthalpy_of_slice_representative
      t x (fun y => (hDiff _ (hAt y)).2) (fun y => hAgree (hAt y))
  rw [hH₀,hH₁]
  have hTail := ClosedSoundProfilePrefix.phaseGraph_enthalpyHessian_with_radial_tail.choose_spec.2
    hN P hT hw hw' hR hfq Y hL hK t (hXY t) (hX t) (haOff t) x hc₀ (hNonzero _ (hAt x)).1
    (hcJet t x).1 (hcJet t x).2.1 (hcJet t x).2.2 hCerr (fun _ => error t x)
  have hFactor : 0 ≤ (freq^2)⁻¹*radialPowerEnvelope w R ‖x‖ := by unfold radialPowerEnvelope; positivity
  exact hTail.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_right 1 Btail) hFactor))

end ChaplyginBlowup.Acoustic
