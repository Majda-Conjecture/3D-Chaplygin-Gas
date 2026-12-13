import ChaplyginBlowup.WeightedInversePhysicalNorm
import ChaplyginBlowup.CoherentSpatialTraceJets
import ChaplyginBlowup.AcousticJacobiTraceSum
import ChaplyginBlowup.AcousticDriveSymmetricTrace
import ChaplyginBlowup.JacobiOrdinaryExistence

/-! The norm at a given order is a norm of the same physical
solution when its derivatives are obtained in two constructions. -/

noncomputable section

open Finset Filter MeasureTheory Set

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev

set_option maxHeartbeats 10000000 in
theorem weightedInversePhysicalSobolevNorm_congr_of_words {T r : ℝ} (k : ℕ)
    {U U' : List Space → Trace T SpatialL2} {W W' : List Space → Trace T EnergySpace}
    {R R' X X' : List Space → spaceFirstL2 T}
    (h : ∀ l : List Space, l.length ≤ k → U l = U' l ∧ W l = W' l ∧ R l = R' l ∧ X l = X' l) :
    weightedInversePhysicalSobolevNorm k r U W R X = weightedInversePhysicalSobolevNorm k r U' W' R' X' := by
  have hLen (j : ℕ) (hj : j ∈ range (k+1)) (I : Fin j → Fin 3) :
      ((List.ofFn I).map axis).length ≤ k := by
    simpa only [List.length_map,List.length_ofFn] using (Nat.lt_succ_iff.mp (mem_range.mp hj))
  have hTrace {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      {A B : List Space → Trace T (HilbertSpatialL2 E)} (h₀ : ∀ l, l.length ≤ k → A l = B l) :
      spatialSobolevTraceSize A k = spatialSobolevTraceSize B k := by
    apply ContinuousMap.ext
    intro t
    change Real.sqrt (∑ j ∈ range (k+1), (k.choose j:ℝ)*
      ∑ I : Fin j → Fin 3, ‖A ((List.ofFn I).map axis) t‖^2) =
      Real.sqrt (∑ j ∈ range (k+1), (k.choose j:ℝ)*
        ∑ I : Fin j → Fin 3, ‖B ((List.ofFn I).map axis) t‖^2)
    apply congrArg Real.sqrt
    apply sum_congr rfl
    intro j hj
    apply congrArg ((k.choose j:ℝ) * ·)
    apply sum_congr rfl
    intro I _
    rw [h₀ _ (hLen j hj I)]
  have hField {A B : List Space → spaceFirstL2 T} (h₀ : ∀ l, l.length ≤ k → A l = B l) :
      labelTimeSobolevNorm A k = labelTimeSobolevNorm B k := by
    unfold labelTimeSobolevNorm
    apply congrArg Real.sqrt
    apply sum_congr rfl
    intro j hj
    apply congrArg ((k.choose j:ℝ) * ·)
    apply sum_congr rfl
    intro I _
    rw [h₀ _ (hLen j hj I)]
  have hC : coupledSobolevTraceSize k U W = coupledSobolevTraceSize k U' W' := by
    apply ContinuousMap.ext
    intro t
    change Real.sqrt ((spatialSobolevTraceSize U k t)^2+(spatialSobolevTraceSize W k t)^2) =
      Real.sqrt ((spatialSobolevTraceSize U' k t)^2+(spatialSobolevTraceSize W' k t)^2)
    rw [hTrace (A := U) (B := U') (fun l hl => (h l hl).1),
      hTrace (A := W) (B := W') (fun l hl => (h l hl).2.1)]
  unfold weightedInversePhysicalSobolevNorm
  rw [hC,hField (fun l hl => (h l hl).2.2.1),hField (fun l hl => (h l hl).2.2.2)]

set_option maxHeartbeats 8500000 in
theorem weightedInversePhysicalSobolevNorm_eq_of_same_base {T r : ℝ} {k m n : ℕ}
    (hm : k ≤ m) (hn : k ≤ n)
    {U U' : List Space → Trace T SpatialL2} {W W' : List Space → Trace T EnergySpace}
    {R R' X X' : List Space → spaceFirstL2 T}
    (hU : ∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t))
    (hU' : ∀ t, HasSpatialWeakDerivativesTo n (fun l => U' l t))
    (hW : ∀ t, HasSpatialWeakDerivativesTo m (fun l => W l t))
    (hW' : ∀ t, HasSpatialWeakDerivativesTo n (fun l => W' l t))
    (hR : HasSpatialWeakDerivativesTo m R) (hR' : HasSpatialWeakDerivativesTo n R')
    (hX : HasSpatialWeakDerivativesTo m X) (hX' : HasSpatialWeakDerivativesTo n X')
    (hU₀ : U [] = U' []) (hW₀ : W [] = W' []) (hR₀ : R [] = R' []) (hX₀ : X [] = X' []) :
    weightedInversePhysicalSobolevNorm k r U W R X = weightedInversePhysicalSobolevNorm k r U' W' R' X' := by
  apply weightedInversePhysicalSobolevNorm_congr_of_words
  intro l hl
  have hml := hl.trans hm
  have hnl := hl.trans hn
  refine ⟨ContinuousMap.ext fun t => ?_,ContinuousMap.ext fun t => ?_,
    hR.eq_of_base hR' hR₀ l hml hnl,hX.eq_of_base hX' hX₀ l hml hnl⟩
  · exact (hU t).eq_of_base (hU' t) (congrArg (fun w : Trace T SpatialL2 => w t) hU₀) l hml hnl
  · exact (hW t).eq_of_base (hW' t) (congrArg (fun w : Trace T EnergySpace => w t) hW₀) l hml hnl

private theorem physicalTrace_eq_of_ae_fields {T : ℝ} (hT : 0 < T) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (A B : Trace T (HilbertSpatialL2 E))
    (h : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      traceToLp hT.le A t x = traceToLp hT.le B t x) : A = B := by
  apply traceToLp_injective_of_pos hT
  apply Lp.ext
  exact h.mono fun _ ht => Lp.ext ht

set_option maxHeartbeats 6700000 in
/-- Reconstructing a given physical inverse at different derivative
orders gives the same norm at every shared order. Equality is read from
the physical fields almost everywhere. -/
theorem weightedInversePhysicalSobolevNorm_eq_of_ae_fields {T r : ℝ}
    (hT : 0 < T) {k m n : ℕ} (hm : k ≤ m) (hn : k ≤ n)
    {U U' : List Space → Trace T SpatialL2} {W W' : List Space → Trace T EnergySpace}
    {R R' X X' : List Space → spaceFirstL2 T}
    (hU : ∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t))
    (hU' : ∀ t, HasSpatialWeakDerivativesTo n (fun l => U' l t))
    (hW : ∀ t, HasSpatialWeakDerivativesTo m (fun l => W l t))
    (hW' : ∀ t, HasSpatialWeakDerivativesTo n (fun l => W' l t))
    (hR : HasSpatialWeakDerivativesTo m R) (hR' : HasSpatialWeakDerivativesTo n R')
    (hX : HasSpatialWeakDerivativesTo m X) (hX' : HasSpatialWeakDerivativesTo n X')
    (hU₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      traceToLp hT.le (U []) t x = traceToLp hT.le (U' []) t x)
    (hW₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      traceToLp hT.le (W []) t x = traceToLp hT.le (W' []) t x)
    (hR₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      (slabSpatialSlices T).symm (R []) t x = (slabSpatialSlices T).symm (R' []) t x)
    (hX₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      (slabSpatialSlices T).symm (X []) t x = (slabSpatialSlices T).symm (X' []) t x) :
    weightedInversePhysicalSobolevNorm k r U W R X = weightedInversePhysicalSobolevNorm k r U' W' R' X' := by
  have hField {f g : spaceFirstL2 T} (h : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      (slabSpatialSlices T).symm f t x = (slabSpatialSlices T).symm g t x) : f = g := by
    apply (slabSpatialSlices T).symm.injective
    apply Lp.ext
    exact h.mono fun t ht => Lp.ext ht
  exact weightedInversePhysicalSobolevNorm_eq_of_same_base hm hn hU hU' hW hW' hR hR' hX hX'
    (physicalTrace_eq_of_ae_fields hT (U []) (U' []) hU₀)
    (physicalTrace_eq_of_ae_fields hT (W []) (W' []) hW₀) (hField hR₀) (hField hX₀)

set_option maxHeartbeats 10000000 in
/-- Different finite-order readouts of the same acoustic and Jacobi
solutions determine one physical norm at each common order. -/
theorem OrdinaryJacobiSolution.weightedInversePhysicalSobolevNorm_eq_at_common_order
    {T r : ℝ} (hT : 0 < T) {k m n : ℕ} (hm : k ≤ m) (hn : k ≤ n)
    {X v J : SpaceTime → Space} {ρ β c f : SpaceTime → ℝ} {F : MassSlabL2 T ρ}
    (S : OrdinaryJacobiSolution X v ρ β F) (Y : AcousticDriveSolution T hT c v f J)
    (hc : ∀ (t : Icc (0:ℝ) T) x, c (t,x) ≠ 0)
    {U U' : List Space → Trace T SpatialL2} {W W' : List Space → Trace T EnergySpace}
    {R R' Ξ Ξ' : List Space → spaceFirstL2 T}
    (hU : ∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t))
    (hU' : ∀ t, HasSpatialWeakDerivativesTo n (fun l => U' l t))
    (hW : ∀ t, HasSpatialWeakDerivativesTo m (fun l => W l t))
    (hW' : ∀ t, HasSpatialWeakDerivativesTo n (fun l => W' l t))
    (hR : HasSpatialWeakDerivativesTo m R) (hR' : HasSpatialWeakDerivativesTo n R')
    (hΞ : HasSpatialWeakDerivativesTo m Ξ) (hΞ' : HasSpatialWeakDerivativesTo n Ξ')
    (hU₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, traceToLp hT.le (U []) t x = S.velocity (t,x))
    (hU₀' : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, traceToLp hT.le (U' []) t x = S.velocity (t,x))
    (hW₀ : ∀ t : Icc (0:ℝ) T, (Y.energyTrace t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      energyPairMap (((c (t,x))^2)⁻¹*(W [] t x).fst,(W [] t x).snd))
    (hW₀' : ∀ t : Icc (0:ℝ) T, (Y.energyTrace t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      energyPairMap (((c (t,x))^2)⁻¹*(W' [] t x).fst,(W' [] t x).snd)) :
    let γ := relativeMassResidual ρ v
    let kin (R Ξ : List Space → spaceFirstL2 T) :=
      ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        (slabSpatialSlices T).symm (R []) t x =
          S.kinematics.Dξ (t,x)-γ (t,x) • S.kinematics.ξ (t,x) ∧
        (slabSpatialSlices T).symm (Ξ []) t x = S.kinematics.ξ (t,x)
    kin R Ξ → kin R' Ξ' →
    weightedInversePhysicalSobolevNorm k r U W R Ξ = weightedInversePhysicalSobolevNorm k r U' W' R' Ξ' := by
  intro γ kin hK hK'
  apply weightedInversePhysicalSobolevNorm_eq_of_ae_fields hT hm hn hU hU' hW hW' hR hR' hΞ hΞ'
  · filter_upwards [hU₀,hU₀'] with t ht ht'
    filter_upwards [ht,ht'] with x hx hx'
    exact hx.trans hx'.symm
  · filter_upwards [Y.symmetricTrace_ae (W []) hc hW₀,Y.symmetricTrace_ae (W' []) hc hW₀'] with t ht ht'
    filter_upwards [ht,ht'] with x hx hx'
    exact hx.trans hx'.symm
  · filter_upwards [hK,hK'] with t ht ht'
    filter_upwards [ht,ht'] with x hx hx'
    exact hx.1.trans hx'.1.symm
  · filter_upwards [hK,hK'] with t ht ht'
    filter_upwards [ht,ht'] with x hx hx'
    exact hx.2.trans hx'.2.symm

end ChaplyginBlowup.Acoustic
