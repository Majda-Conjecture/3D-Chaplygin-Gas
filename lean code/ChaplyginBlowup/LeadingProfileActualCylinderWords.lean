import ChaplyginBlowup.LeadingProfileCylinderWordCost
import ChaplyginBlowup.LeadingProfileFrameDataFromActualFlow
import ChaplyginBlowup.LeadingProfileLabelCoordinateBudget
import ChaplyginBlowup.SoundProfileTimeGradeCylinderAlignment

/-! Obtain the finite closed-time arrays of the actual first wave from
its spatial arrays, the same transported frame and the homogeneous equation. -/

noncomputable section

open Set Finset MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Ray TimeSobolev DerivativeWeight

local notation "P₂" => EuclideanSpace ℝ (Fin 2)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 42000000 in
/-- Both norms are for the literal leading wave on the original closed
slab, with the comparison amplitude applied after differentiation. -/
theorem exists_actualLeadingProfileCylinderWords_with_cost :
  ∃ Cg Ct : ℝ, 0 < Cg ∧ 0 < Ct ∧
  ∀ {T ℓ w R A r ρ H L θ Dpos dY Δinv Jinv Δ Jdet H₂ H₀ : ℝ}
    (_hT : 0 < T) (_hw : 0 ≤ w) (_hR : 0 < R) (_hA : 0 ≤ A) (_hr : 1 ≤ r) (_hρ : 1 ≤ ρ)
    (_hH : 0 ≤ H) (_hL : 0 ≤ L) (_hθ : 0 < θ) (_hθ₁ : θ ≤ 1) (_hDpos : 0 ≤ Dpos) (_hdY : 0 ≤ dY)
    (_hH₂ : 0 ≤ H₂) (_hH₀ : 0 ≤ H₀) {O K : Set Space} (_hO : IsOpen O) (_hK : IsClosed K)
    (_hKO : K ⊆ O) (_hBall : K ⊆ Metric.closedBall 0 (ℓ/2))
    (_hRegion : transverseLabelAngleRegion ℓ ⊆ O ×ˢ (univ : Set ℝ))
    (X Y v b a : SpaceTime → Space) (f : ℝ → ℝ) (N : ℕ) {m₀ : Space} (hm₀ : m₀ ≠ 0)
    (amp : Icc (0:ℝ) T → ℝ),
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let S₀ := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let F (z : ℝ × (Space × ℝ)) := f z.2.2 • a (z.1,z.2.1)
    let G (k : ℕ) := H*profileTimeFactor L k
    let J (t : I) (j m : ℕ) := profileSlabTimeWordJet transverseLabelAngleAxis (amp t)⁻¹ F j t m
    ClosedSlabFlowRegularity T X v → ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ Y S →
    ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ b S → ContDiffOn ℝ ∞ a S → ContDiff ℝ ∞ f →
    (∀ (t : I) y, Y (t,X (t,y)) = y) → (∀ (t : I) x, X (t,Y (t,x)) = x) →
    (∀ y ∈ O, ∀ t : I, b (t,X (t,y)) = transportedPhaseCovector X m₀ (t,y)) →
    (∀ z ∈ S, b z ≠ 0) → (∀ z ∈ S₀, ⟪b z,a z⟫_ℝ = 0) →
    (∀ z ∈ S₀, materialDerivative v a z = amplitudeRhs (velocityJacobian v z) (b z) (a z)) →
    (∀ (t : I) y, y ∉ K → a (t,X (t,y)) = 0) →
    ProfileTotalJetBound T (velocityJacobian X) N 0 A r G →
    ProfileTotalJetBound T (velocityJacobian Y ∘ flowLift X) N 0 A r G →
    ProfileTotalJetBound T (v ∘ flowLift X) N 0 A r G →
    (∀ (t : I) x, ‖Y (t,x)-x‖ ≤ Δinv) → (∀ (t : I) x, |(fderiv ℝ (fun y => Y (t,y)) x).det| ≤ Jinv) →
    (∀ (t : I) m, 0 < m → ∀ y, ‖iteratedFDeriv ℝ m (fun x => X (t,x)) y‖ ≤ Dpos*weight m A ρ) →
    (∀ (t : I) x, ‖X (t,x)-x‖ ≤ Δ) → (∀ (t : I) x, |(fderiv ℝ (fun y => X (t,y)) x).det| ≤ Jdet) →
    (∀ (t : I) m, 0 < m → ∀ x, ‖iteratedFDeriv ℝ m (fun y => Y (t,y)) x‖ ≤ dY*weight m A r) →
    (∀ (t : I) m, MemLp (J t 0 m) 2 (profileCylinderMeasure w R) ∧
      lpNorm (J t 0 m) 2 (profileCylinderMeasure w R) ≤ H₂*weight m A r ∧
      MemLp (J t 0 m) ∞ (profileCylinderMeasure 0 R) ∧
      lpNorm (J t 0 m) ∞ (profileCylinderMeasure 0 R) ≤ H₀*weight m A r) →
    let data := closedLeadingProfileCylinderWordCosts Cg Ct A r ρ H L θ
      ‖(fixedTransverseFrame m₀ hm₀).toContinuousLinearMap‖ w R Dpos dY Δinv Jinv Δ Jdet H₂ H₀ N
    let D := data.1
    let A' := data.2.1
    let r' := data.2.2
    0 ≤ D ∧ A ≤ A' ∧ r ≤ r' ∧
      ∀ (t : I) j, j ≤ N → ∀ m,
        MemLp (J t j m) 2 (profileCylinderMeasure w R) ∧
        lpNorm (J t j m) 2 (profileCylinderMeasure w R) ≤ D*weight (m+j) A' r' ∧
        MemLp (J t j m) ∞ (profileCylinderMeasure 0 R) ∧
        lpNorm (J t j m) ∞ (profileCylinderMeasure 0 R) ≤ D*weight (m+j) A' r' := by
  obtain ⟨Cg,hCg,hFrame⟩ := exists_leadingProfile_frameData_of_actualFlow_with_cost
  obtain ⟨Ct,hCt,hProfile⟩ := exists_leadingProfile_physicalTimeWords_of_homogeneousTrace (E := P₂)
  refine ⟨Cg,Ct,hCg,hCt,?_⟩
  intro T ℓ w R A r ρ H L θ Dpos dY Δinv Jinv Δ Jdet H₂ H₀ hT hw hR hA hr hρ hH hL hθ hθ₁ hDpos hdY hH₂ hH₀ O K hO hK hKO hBall hRegion
    X Y v b a f N m₀ hm₀ amp
    I S S₀ F G J hFlow hX hY hv hb ha hf hYX hXY hPhase hNz hPerp hEq hSupp hDX hDY hV
    hDispInv hDetInv hXPos hDisp hDet hYPos hFirst data Dcap Aout rout
  let Λ := I ×ˢ (univ : Set (Space × ℝ))
  obtain ⟨Q,B,W,hQf,hPf,hBf,hWf,hWRead,hRead,hODE,hCQ,hCP,hCB,hCV,hGeom⟩ :=
    hFrame hT hO X Y v b a f N hm₀ hA hr hH hL hθ hθ₁ hFlow hX hY hv hb ha hf hYX hXY hPhase hNz
      hPerp hEq hDX hDY hV
  let C := closedProfileFrameWordCosts Cg A r H L θ ‖(fixedTransverseFrame m₀ hm₀).toContinuousLinearMap‖ N
  let CQ := C.frame
  let CP := C.projection
  let CB := C.generator
  let CV := C.transport
  let D := O ×ˢ (univ : Set ℝ)
  let Qf (z : ℝ × (Space × ℝ)) := traceExtension hT.le (Q z.2.1) z.1
  let P (z : ℝ × (Space × ℝ)) := (Ring.inverse (Variational.gramOperator (Qf z))).comp (Qf z).adjoint
  let Bf (z : ℝ × (Space × ℝ)) := traceExtension hT.le (B z.2) z.1
  let Wf (z : ℝ × (Space × ℝ)) := traceExtension hT.le (W z.2) z.1
  let adv (z : ℝ × (Space × ℝ)) : Space × ℝ :=
    (velocityJacobian Y (z.1,X (z.1,z.2.1)) (v (z.1,X (z.1,z.2.1))),0)
  let AΓ := A+θ*(1+A)
  let rΓ := 2*max r (2*r*(1+3*(1+H)^2*(‖(fixedTransverseFrame m₀ hm₀).toContinuousLinearMap‖*H)^2))
  let rₗ := 2*(ρ*((Dpos+1)*(4*r)+2)*Real.exp A)
  let s := max rₗ rΓ
  have hAΓ : A ≤ AΓ := le_add_of_nonneg_right (by positivity)
  have hAΓ₀ := hA.trans hAΓ
  have hrΓ : r ≤ rΓ := by
    have h := le_max_left r (2*r*(1+3*(1+H)^2*(‖(fixedTransverseFrame m₀ hm₀).toContinuousLinearMap‖*H)^2))
    change r ≤ 2*max r (2*r*(1+3*(1+H)^2*(‖(fixedTransverseFrame m₀ hm₀).toContinuousLinearMap‖*H)^2))
    linarith only [hr,h]
  have hrΓ₀ := zero_le_one.trans (hr.trans hrΓ)
  have hs := (hr.trans hrΓ).trans (le_max_right rₗ rΓ)
  have hFS : ContDiffOn ℝ ∞ F Λ :=
    ((hf.comp (contDiff_snd.comp contDiff_snd)).contDiffOn).smul
      (ha.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn (fun _ hz => ⟨hz.1,mem_univ _⟩))
  have hBase {p : ℝ≥0∞} (hp : 1 ≤ p) (w' C : ℝ) (hw' : 0 ≤ w') (hC : 0 ≤ C)
      (hFst : ∀ (t : I) m, MemLp (J t 0 m) p (profileCylinderMeasure w' R) ∧
        lpNorm (J t 0 m) p (profileCylinderMeasure w' R) ≤ C*weight m A r) :
      let HB := leadingProfileLabelWordCap CP Δinv Jinv w' R p C
      0 ≤ HB ∧ ∀ (t : I) m,
        let jet (x : transverseLabelAngleRegion ℓ) := profileSlabTimeWordJet transverseLabelAngleAxis (amp t)⁻¹ Wf 0 t m x.val
        MemLp jet p (transverseWeightedLabelAngleMeasure ℓ w' R) ∧
        lpNorm jet p (transverseWeightedLabelAngleMeasure ℓ w' R) ≤ HB*weight m AΓ s := by
    let Cₗ := ((1+Δinv/R)^(2*w')*Jinv)^(1/p).toReal*C
    have hLabel (t : I) := leadingProfile_labelCoordinate_zeroGrade (ℓ := ℓ) hT hp hw' hR hA hr hρ hDpos hrΓ₀ hC hCP
      hO hRegion X Y v a f Q W t (amp t)⁻¹ hX hY hv hFS hFlow.path_rate hYX hXY (hDispInv t) (hDetInv t)
      (hXPos t) hPf hWRead (fun m x => (hGeom t 0 (Nat.zero_le N) x.val (hRegion x.property) m).2.1) (hFst t)
    let zero : I := ⟨0,le_rfl,hT.le⟩
    refine ⟨show 0 ≤ 3*CP*Cₗ from mul_nonneg (by positivity) (hLabel zero).1,?_⟩
    intro t m
    have h := (hLabel t).2.2 m
    have hAa : max A (A+θ*(1+A)) = AΓ := max_eq_right hAΓ
    change _ ∧ _ ≤ (3*CP*Cₗ)*weight m AΓ s
    simpa only [hAa,Cₗ,s,rₗ,Wf] using h
  let HB₂ := leadingProfileLabelWordCap CP Δinv Jinv w R 2 H₂
  obtain ⟨hHB₂,hBase₂⟩ := hBase (p := 2) (by norm_num) w H₂ hw hH₂ fun t m => ⟨(hFirst t m).1,(hFirst t m).2.1⟩
  let HB₀ := leadingProfileLabelWordCap CP Δinv Jinv 0 R ∞ H₀
  obtain ⟨hHB₀,hBase₀⟩ := hBase (p := ∞) le_top 0 H₀ le_rfl hH₀ fun t m => (hFirst t m).2.2
  let HB := max HB₂ HB₀
  have hHB : 0 ≤ HB := hHB₂.trans (le_max_left _ _)
  let AW : ℕ → ℝ := Nat.rec AΓ (fun _ b => b+θ*(1+b))
  let RW : ℕ → ℝ := Nat.rec s (fun _ z => 8*z)
  let HW := HB*(1+3*CB*(2:ℝ)^N)^N
  let loss (j : ℕ) := 4*RW j*Real.exp (Ct*(1+AW j)*2^16*(θ⁻¹)^15)
  let HJ : ℕ → ℝ := Nat.rec ((2:ℝ)^N*(3*CQ*HW)) (fun j h => h*(1+(2:ℝ)^N*(3*CV*loss j)))
  let RJ (j : ℕ) := 2*(r*((dY+1)*(4*RW j)+2)*Real.exp (AW j))
  let bound (p : ℝ≥0∞) (w' : ℝ) (j : ℕ) := ((1+Δ/R)^(2*w')*Jdet)^(1/p).toReal*HJ j
  have hAW (j : ℕ) : 0 ≤ AW j := by
    induction j with
    | zero => exact hAΓ₀
    | succ j ih => change 0 ≤ AW j+θ*(1+AW j); positivity
  have hRW (j : ℕ) : 0 ≤ RW j := by
    induction j with
    | zero => exact zero_le_one.trans hs
    | succ j ih => change 0 ≤ 8*RW j; positivity
  have hRJ (j : ℕ) : 0 ≤ RJ j := by have := hRW j; dsimp only [RJ]; positivity
  have hWiden (C : ℝ) (hC : 0 ≤ C) (m : ℕ) : C*weight m AΓ rΓ ≤ C*weight m AΓ s :=
    mul_le_mul_of_nonneg_left (weight_le_of_parameters le_rfl hrΓ₀ (le_max_right _ _) m) hC
  have hEstimate {p : ℝ≥0∞} (hp : 1 ≤ p) (w' H' : ℝ) (hw' : 0 ≤ w') (hH' : H' ≤ HB)
      (hJ : ∀ (t : I) m,
        let jet (x : transverseLabelAngleRegion ℓ) := profileSlabTimeWordJet transverseLabelAngleAxis (amp t)⁻¹ Wf 0 t m x.val
        MemLp jet p (transverseWeightedLabelAngleMeasure ℓ w' R) ∧
        lpNorm jet p (transverseWeightedLabelAngleMeasure ℓ w' R) ≤ H'*weight m AΓ s) :
      ∀ (t : I) j, j ≤ N → ∀ m, MemLp (J t j m) p (profileCylinderMeasure w' R) ∧
        lpNorm (J t j m) p (profileCylinderMeasure w' R) ≤ bound p w' j*weight m (AW j) (RJ j) := by
    intro t j hj m
    exact hProfile (Δ := Δ) (Jdet := Jdet) hT hO hK hKO hBall hRegion X Y v a f Q B W
      hw' hR hAΓ₀ hr hs hdY hCV hCQ hCB hHB hθ hθ₁ hp hQf hBf hWf hX hY hv hFlow.path_rate hYX hXY hODE
      hRead hSupp t N (amp t)⁻¹ (hDisp t) (hDet t)
      (fun k hk x => (hYPos t k hk x).trans (mul_le_mul_of_nonneg_left
        (weight_le_of_parameters hAΓ (zero_le_one.trans hr) le_rfl k) hdY))
      (fun k hk l y => ((hGeom t k hk.le y.val (hRegion y.property) l).2.2.2).trans (hWiden CV hCV l))
      (fun k hk l y => ((hGeom t k hk y.val (hRegion y.property) l).1).trans (hWiden CQ hCQ l))
      (fun k hk l y => ((hGeom t k hk.le y.val (hRegion y.property) l).2.2.1).trans (hWiden CB hCB l))
      (fun l => ⟨(hJ t l).1,(hJ t l).2.trans (mul_le_mul_of_nonneg_right hH' (by unfold weight; positivity))⟩)
      j hj m
  have hTwo := hEstimate (p := 2) (by norm_num) w HB₂ hw (le_max_left _ _) hBase₂
  have hTop := hEstimate (p := ∞) le_top 0 HB₀ le_rfl (le_max_right _ _) hBase₀
  obtain ⟨hCost,hExponent,hRad,hAligned⟩ := profileCylinder_uniformTimeGradeWords (w := w) (R := R) hT.le
    F N (fun t => (amp t)⁻¹) (bound 2 w) (bound ∞ 0) AW RJ (fun j _ => hAW j) (fun j _ => hRJ j)
    (fun t j hj m => ⟨(hTwo t j hj m).1,(hTwo t j hj m).2,(hTop t j hj m).1,(hTop t j hj m).2⟩)
  let Df := ∑ j ∈ range (N+1), (bound 2 w j+bound ∞ 0 j)
  let Af := ∑ j ∈ range (N+1), AW j
  let rf := 1+∑ j ∈ range (N+1), RJ j
  change 0 ≤ Df ∧ A ≤ max A Af ∧ r ≤ max r rf ∧ _
  refine ⟨hCost,le_max_left _ _,le_max_left _ _,?_⟩
  intro t j hj m
  obtain ⟨h₂,b₂,h₀,b₀⟩ := hAligned t j hj m
  have hPay := mul_le_mul_of_nonneg_left (weight_le_of_parameters (le_max_right A Af)
    (zero_le_one.trans hRad) (le_max_right r rf) (m+j)) hCost
  exact ⟨h₂,b₂.trans hPay,h₀,b₀.trans hPay⟩


set_option maxHeartbeats 14000000 in
theorem exists_actualLeadingProfileCylinderWords {T ℓ w R A r ρ H L θ Dpos dY Δinv Jinv Δ Jdet H₂ H₀ : ℝ}
    (hT : 0 < T) (hw : 0 ≤ w) (hR : 0 < R) (hA : 0 ≤ A) (hr : 1 ≤ r) (hρ : 1 ≤ ρ)
    (hH : 0 ≤ H) (hL : 0 ≤ L) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hDpos : 0 ≤ Dpos) (hdY : 0 ≤ dY)
    (hH₂ : 0 ≤ H₂) (hH₀ : 0 ≤ H₀) {O K : Set Space} (hO : IsOpen O) (hK : IsClosed K)
    (hKO : K ⊆ O) (hBall : K ⊆ Metric.closedBall 0 (ℓ/2))
    (hRegion : transverseLabelAngleRegion ℓ ⊆ O ×ˢ (univ : Set ℝ))
    (X Y v b a : SpaceTime → Space) (f : ℝ → ℝ) (N : ℕ) {m₀ : Space} (hm₀ : m₀ ≠ 0)
    (amp : Icc (0:ℝ) T → ℝ) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let S₀ := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let F (z : ℝ × (Space × ℝ)) := f z.2.2 • a (z.1,z.2.1)
    let G (k : ℕ) := H*profileTimeFactor L k
    let J (t : I) (j m : ℕ) := profileSlabTimeWordJet transverseLabelAngleAxis (amp t)⁻¹ F j t m
    ClosedSlabFlowRegularity T X v → ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ Y S →
    ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ b S → ContDiffOn ℝ ∞ a S → ContDiff ℝ ∞ f →
    (∀ (t : I) y, Y (t,X (t,y)) = y) → (∀ (t : I) x, X (t,Y (t,x)) = x) →
    (∀ y ∈ O, ∀ t : I, b (t,X (t,y)) = transportedPhaseCovector X m₀ (t,y)) →
    (∀ z ∈ S, b z ≠ 0) → (∀ z ∈ S₀, ⟪b z,a z⟫_ℝ = 0) →
    (∀ z ∈ S₀, materialDerivative v a z = amplitudeRhs (velocityJacobian v z) (b z) (a z)) →
    (∀ (t : I) y, y ∉ K → a (t,X (t,y)) = 0) →
    ProfileTotalJetBound T (velocityJacobian X) N 0 A r G →
    ProfileTotalJetBound T (velocityJacobian Y ∘ flowLift X) N 0 A r G →
    ProfileTotalJetBound T (v ∘ flowLift X) N 0 A r G →
    (∀ (t : I) x, ‖Y (t,x)-x‖ ≤ Δinv) → (∀ (t : I) x, |(fderiv ℝ (fun y => Y (t,y)) x).det| ≤ Jinv) →
    (∀ (t : I) m, 0 < m → ∀ y, ‖iteratedFDeriv ℝ m (fun x => X (t,x)) y‖ ≤ Dpos*weight m A ρ) →
    (∀ (t : I) x, ‖X (t,x)-x‖ ≤ Δ) → (∀ (t : I) x, |(fderiv ℝ (fun y => X (t,y)) x).det| ≤ Jdet) →
    (∀ (t : I) m, 0 < m → ∀ x, ‖iteratedFDeriv ℝ m (fun y => Y (t,y)) x‖ ≤ dY*weight m A r) →
    (∀ (t : I) m, MemLp (J t 0 m) 2 (profileCylinderMeasure w R) ∧
      lpNorm (J t 0 m) 2 (profileCylinderMeasure w R) ≤ H₂*weight m A r ∧
      MemLp (J t 0 m) ∞ (profileCylinderMeasure 0 R) ∧
      lpNorm (J t 0 m) ∞ (profileCylinderMeasure 0 R) ≤ H₀*weight m A r) →
    ∃ D A' r' : ℝ, 0 ≤ D ∧ A ≤ A' ∧ r ≤ r' ∧
      ∀ (t : I) j, j ≤ N → ∀ m,
        MemLp (J t j m) 2 (profileCylinderMeasure w R) ∧
        lpNorm (J t j m) 2 (profileCylinderMeasure w R) ≤ D*weight (m+j) A' r' ∧
        MemLp (J t j m) ∞ (profileCylinderMeasure 0 R) ∧
        lpNorm (J t j m) ∞ (profileCylinderMeasure 0 R) ≤ D*weight (m+j) A' r' := by
  obtain ⟨_,_,_,_,construct⟩ := exists_actualLeadingProfileCylinderWords_with_cost
  intro I S S₀ F G J hFlow hX hY hv hb ha hf hYX hXY hPhase hNz hPerp hEq hSupp hDX hDY hV
    hDispInv hDetInv hXPos hDisp hDet hYPos hFirst
  exact ⟨_,_,_,construct hT hw hR hA hr hρ hH hL hθ hθ₁ hDpos hdY hH₂ hH₀ hO hK hKO hBall hRegion
    X Y v b a f N hm₀ amp hFlow hX hY hv hb ha hf hYX hXY hPhase hNz hPerp hEq hSupp hDX hDY hV
    hDispInv hDetInv hXPos hDisp hDet hYPos hFirst⟩

end ChaplyginBlowup.Acoustic
