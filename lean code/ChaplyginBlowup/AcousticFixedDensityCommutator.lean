import ChaplyginBlowup.AcousticFinitePressureCoherence
import ChaplyginBlowup.AcousticFixedPredecessorPressure
import ChaplyginBlowup.PiolaFixedSobolevBudget

/-! Fixed-order density commutators need pressure only at the preceding order. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev

/-- In the differentiated pressure source, bound the actual density commutator
by uniform coefficient bounds and the previous derivatives of the same raw
source and pressure. The two pressure constructions may use different density
extensions in time. -/
theorem AcousticFinitePressureSpatialData.norm_densityCommutator_le_of_fixed_predecessor
    {T κ κ' : ℝ} {n : ℕ} {ρ ρ' : ℝ → Space → ℝ}
    {hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space)}
    {hρ' : ∀ t, MemLp (ρ' t) ∞ (volume : Measure Space)}
    {A : ∀ l : List Space, l.length ≤ n+1 → MemLp (fun z : SpaceTime =>
      orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T)}
    {A' : ∀ l : List Space, l.length ≤ n → MemLp (fun z : SpaceTime =>
      orderedDerivative l (densityOperator (ρ' z.1)) z.2) ∞ (labelSlabMeasure T)}
    {S : Variables ℝ} {F F' : spaceFirstL2 T}
    (D : AcousticFinitePressureSpatialData T (n+1) κ ρ hρ A S F)
    (prev : AcousticFinitePressureSpatialData T n κ' ρ' hρ' A' S F')
    (hRaw : D.raw [] = prev.raw [])
    (hInv : MemLp (fun z : SpaceTime => densityOperator (fun x => (ρ z.1 x)⁻¹) z.2)
      ∞ (labelSlabMeasure T))
    {C Cinv : ℝ} (hC : 0 ≤ C) (hCinv : 0 ≤ Cinv)
    (hA : ∀ w : List (Fin 3), w ≠ [] → w.length ≤ n+1 → ∀ᵐ z ∂labelSlabMeasure T,
      ‖orderedDerivative (w.map axis) (densityOperator (ρ z.1)) z.2‖ ≤ C)
    (hAi : ∀ᵐ z ∂labelSlabMeasure T, ‖densityOperator (fun x => (ρ z.1 x)⁻¹) z.2‖ ≤ Cinv)
    (i : Fin (n+1) → Fin 3) :
    let w := (List.ofFn i).map axis
    ‖spaceFirstSlabMultiplier hInv
      (spatialWeakCommutator (piolaSlabMultiplierTo (n+1) A) (fun l => D.raw l-D.gradient l) w)‖ ≤
      Cinv*((2:ℝ)^(n+1)*C)*(labelTimeSobolevNorm prev.raw n+labelTimeSobolevNorm prev.gradient n) := by
  intro w
  let B := piolaSlabMultiplierTo (n+1) A
  let V := prev.raw-prev.gradient
  let M := labelTimeSobolevNorm prev.raw n+labelTimeSobolevNorm prev.gradient n
  have hM : 0 ≤ M := add_nonneg (labelTimeSobolevNorm_nonneg _ _) (labelTimeSobolevNorm_nonneg _ _)
  have boundMultiplier {a : SpaceTime → Space →L[ℝ] Space}
      (ha : MemLp a ∞ (labelSlabMeasure T)) {K : ℝ} (hK : 0 ≤ K)
      (h : ∀ᵐ z ∂labelSlabMeasure T, ‖a z‖ ≤ K) :
      ‖spaceFirstSlabMultiplier ha‖ ≤ K := by
    apply opNorm_le_bound _ hK
    intro u
    obtain ⟨v,rfl⟩ := (spaceFirstSlabEquiv T).surjective u
    simp only [spaceFirstSlabMultiplier_apply,LinearIsometryEquiv.norm_map]
    exact (boundedL2Multiplier ha).le_of_opNorm_le (boundedL2Multiplier_norm_le ha hK h) _
  have hB (l : List (Fin 3)) (hl : l ≠ []) (hlen : l.length ≤ n+1) :
      ‖B (l.map axis)‖ ≤ C := by
    have hlen' : (l.map axis).length ≤ n+1 := by simpa only [List.length_map] using hlen
    simpa only [B,piolaSlabMultiplierTo,dif_pos hlen'] using boundMultiplier (A _ hlen') hC (hA l hl hlen)
  have hV (j : ℕ) (hj : j ≤ n) : spatialWordMaximum V j ≤ M := by
    apply Finset.sup'_le
    intro k _
    let l := (List.ofFn k).map axis
    change ‖prev.raw l-prev.gradient l‖ ≤ M
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_weakWord_le_maximum prev.raw k).trans (spatialWordMaximum_le_labelTimeSobolevNorm _ hj))
      ((norm_weakWord_le_maximum prev.gradient k).trans (spatialWordMaximum_le_labelTimeSobolevNorm _ hj)))
  have hComm : ‖spatialWeakCommutator B V w‖ ≤ (2:ℝ)^(n+1)*C*M := by
    simpa only [w,List.length_ofFn] using norm_spatialWeakCommutator_le_of_operatorBound B V
      (List.ofFn i) hC hM (fun l hl hn => hB l hl (by simpa only [List.length_ofFn] using hn))
      (fun j hj => hV j (by simp only [List.length_ofFn] at hj; omega))
  have hw : w.length ≤ n+1 := by simp only [w,List.length_map,List.length_ofFn,le_refl]
  change ‖spaceFirstSlabMultiplier hInv
    (spatialWeakCommutator B (fun l => D.raw l-D.gradient l) w)‖ ≤ _
  rw [D.commutator_eq_of_predecessor prev hRaw B w hw hw]
  calc
    _ ≤ Cinv*‖spatialWeakCommutator B V w‖ :=
      (spaceFirstSlabMultiplier hInv).le_of_opNorm_le (boundMultiplier hInv hCinv hAi) _
    _ ≤ Cinv*((2:ℝ)^(n+1)*C*M) := mul_le_mul_of_nonneg_left hComm hCinv
    _ = _ := by simp only [M, mul_assoc]

set_option maxHeartbeats 20000000 in
/-- Bound the density term in the original acoustic equations through the fixed
base order. Construct the pressure bound from the actual predecessor and
the original external source, and use it in the current pressure equation. -/
theorem PhysicalInverseSpatialReadout.exists_fixedDensityBudget_from_original_source
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    (b a₀ : ℕ) :
    ∃ d : ℕ, ∀ {T P a R : ℝ} (hT : 0 < T), 2 ≤ P → 1 ≤ R → |a| ≤ (3:ℝ)/2 →
    Real.sqrt T ≤ P^a₀ → ∀ {n : ℕ}, n < b →
    ∀ {c f f' γ β : SpaceTime → ℝ} {v X F K : SpaceTime → Space}
      {G : MassSlabL2 T (fun z => (c z)⁻¹)}
      (J : OrdinaryJacobiSolution X v (fun z => (c z)⁻¹) β G)
      (Y : AcousticDriveSolution T hT c v f' K) (prev : PhysicalInverseSpatialReadout J Y n),
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    let ρ (t : ℝ) (x : Space) := (c (t,x))⁻¹
    ContinuousOn c (I ×ˢ (univ : Set Space)) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) →
    ∀ (Bg : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (b+4) (fun l => Bg l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (b+3) (fun l => Γ l t)) →
    (∀ t, (Bg [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    (3:ℝ)^(b+3)*weightedInverseBackgroundSobolevNorm (b+2) Bg Γ E ≤ P^a₀ →
    ∀ (src : List Space → TimeL2 T EnergySpace), HasTimeL2SpatialWeakDerivativesTo n src →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, src [] t x = energyPairMap
      (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x))) →
    let H (z : SpaceTime) := weightedPressureBase a R v J.velocity F γ z+
      weightedPressureOperator a R c v z (Y.state.p z,Y.state.q z)
    IsMassSource τ ρ H Y.source →
    ∀ {κ : ℝ} {hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space)}
      {A : ∀ l : List Space, l.length ≤ n+1 → MemLp (fun z : SpaceTime =>
        orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T)}
      {rawBase : spaceFirstL2 T} (D : AcousticFinitePressureSpatialData T (n+1) κ ρ hρ A Y.source rawBase),
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, (slabSpatialSlices T).symm (D.raw []) t x = H (t,x)) →
    ∀ (hInv : MemLp (fun z : SpaceTime => densityOperator (fun x => (ρ z.1 x)⁻¹) z.2)
      ∞ (labelSlabMeasure T)) (i : Fin (n+1) → Fin 3),
    let w := (List.ofFn i).map axis
    ‖spaceFirstSlabMultiplier hInv
      (spatialWeakCommutator (piolaSlabMultiplierTo (n+1) A) (fun l => D.raw l-D.gradient l) w)‖ ≤
      P^d*(weightedInverseSourceSobolevNorm src n+prev.sobolevSize n) := by
  obtain ⟨dP,hPressure⟩ := PhysicalInverseSpatialReadout.exists_fixed_predecessorPressure basis b a₀
  let Id := ContinuousLinearMap.id ℝ Space
  obtain ⟨C,hC,hCap⟩ := exists_soundPower_fixedDerivative_cap (EuclideanSpace.basisFun (Fin 3) ℝ) Id Id
  let e := Real.exp (8*((b:ℝ)+3)^3)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (‖Id‖+C*e) (by norm_num : (1:ℝ)<2)
  let dC := 4*(b+3)+a₀+k
  refine ⟨1+b+dC+1+dP,?_⟩
  intro T P a R hT hP hR ha hTime n hn c f f' γ β v X F K G J Y prev I τ ρ hCont hc hv hγ
    hRange Bg Γ E hBg hΓ hBg₀ hΓ₀ hLow src hSrc hSrc₀ H hMass κ hρ A rawBase D hRaw hInv i w
  have hP₀ : 0 < P := zero_lt_two.trans_le hP
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  let B := weightedInverseBackgroundSobolevNorm (b+2) Bg Γ E
  let N := (3:ℝ)^(b+2)*B
  let Q := P^(4*(b+3))*N
  have hBackground := pressureBackground_derivative_norms_of_SobolevTrace (b+2) Bg Γ E hBg hΓ
    hBg₀ hΓ₀ hv hc hγ
  have hN : 1 ≤ N := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hBackground.1
  have hNle : N ≤ P^a₀ :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))
      (zero_le_one.trans hBackground.1)).trans hLow
  have hQ₁ : 1 ≤ Q := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP₁) hN
  have hQbound : Q ≤ P^(4*(b+3)+a₀) :=
    (mul_le_mul_of_nonneg_left hNle (by positivity)).trans_eq (pow_add _ _ _).symm
  have hConst : ‖Id‖+C*e ≤ P^k := hk.le.trans (pow_le_pow_left₀ zero_le_two hP k)
  have hBound : ‖Id‖+C*(P^(4*(b+3))*e*N) ≤ P^dC := calc
    _ = ‖Id‖+Q*(C*e) := by dsimp only [Q]; ring
    _ ≤ Q*‖Id‖+Q*(C*e) := add_le_add (le_mul_of_one_le_left (norm_nonneg _) hQ₁) le_rfl
    _ = Q*(‖Id‖+C*e) := (mul_add _ _ _).symm
    _ ≤ P^(4*(b+3)+a₀)*P^k := mul_le_mul hQbound hConst (by positivity) (by positivity)
    _ = _ := by rw [← pow_add]
  have hSlab : ∀ᵐ z ∂labelSlabMeasure T, z.1 ∈ Ioo (0:ℝ) T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_timeInterior T)
  have hA (l : List (Fin 3)) (_ : l ≠ []) (hl : l.length ≤ n+1) :
      ∀ᵐ z ∂labelSlabMeasure T, ‖orderedDerivative (l.map axis) (densityOperator (ρ z.1)) z.2‖ ≤ P^dC := by
    filter_upwards [hSlab] with z hz
    let t : I := ⟨z.1,Ioo_subset_Icc_self hz⟩
    have hOp : densityOperator (ρ z.1) = fun x => Id+((c (t,x))^(-1:ℝ)-1) • Id := by
      funext x
      change (c (t,x))⁻¹ • Id = Id+((c (t,x))^(-1:ℝ)-1) • Id
      rw [Real.rpow_neg_one]
      let s : ℝ := (c (t,x))⁻¹
      let L := (ContinuousLinearMap.id ℝ ℝ).smulRight Id
      change L s = Id+L (s-1)
      rw [map_sub]
      have hOne : L 1 = Id := one_smul ℝ Id
      rw [hOne]
      abel
    rw [hOp]
    exact (hCap hP (p := (-1:ℝ)) (by norm_num) b _ (hc t) (hRange t) (zero_lt_one.trans_le hN)
      (hBackground.2 t).2.1 l (hl.trans (Nat.succ_le_of_lt hn)) z.2).trans hBound
  have hAi : ∀ᵐ z ∂labelSlabMeasure T, ‖densityOperator (fun x => (ρ z.1 x)⁻¹) z.2‖ ≤ P := by
    filter_upwards [hSlab] with z hz
    have h := hRange ⟨z.1,Ioo_subset_Icc_self hz⟩ z.2
    change ‖((c z)⁻¹)⁻¹ • (1:Space →L[ℝ] Space)‖ ≤ P
    rw [inv_inv,norm_smul,Real.norm_of_nonneg ((inv_nonneg.mpr hP₀.le).trans h.1),norm_one,mul_one]
    exact h.2
  obtain ⟨hρ₀,A₀,F₀,D₀,_,hD₀,hR₀,hG₀⟩ := hPressure hT hP hR ha hTime hn.le J Y prev
    hCont hc hv hγ hRange Bg Γ E hBg hΓ hBg₀ hΓ₀ hLow src hSrc hSrc₀ hMass
  have heq : D.raw [] = D₀.raw [] := D.raw_eq_of_same_source D₀ hRaw hD₀ [] (by simp) (by simp)
  let M := weightedInverseSourceSobolevNorm src n+prev.sobolevSize n
  have hM : 0 ≤ M := add_nonneg (weightedInverseSourceSobolevNorm_nonneg _ _)
    ((norm_nonneg _).trans (prev.traceNorms_le_sobolevSize n).1)
  have hMax : (2:ℝ)^(n+1) ≤ P^b := (pow_le_pow_left₀ zero_le_two hP _).trans
    (pow_le_pow_right₀ hP₁ (Nat.succ_le_of_lt hn))
  have hRsum : labelTimeSobolevNorm D₀.raw n+labelTimeSobolevNorm D₀.gradient n ≤ P*(P^dP*M) := by
    calc
      _ ≤ P^dP*M+P^dP*M := add_le_add hR₀ hG₀
      _ = 2*(P^dP*M) := (two_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hP (mul_nonneg (pow_nonneg hP₀.le _) hM)
  have hCost : P*((2:ℝ)^(n+1)*P^dC) ≤ P^(1+b+dC) := by
    rw [pow_add P (1+b) dC,pow_add P 1 b,pow_one]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hMax hP₀.le) (pow_nonneg hP₀.le dC)
  calc
    _ ≤ _ := D.norm_densityCommutator_le_of_fixed_predecessor D₀ heq hInv
      (pow_nonneg hP₀.le dC) hP₀.le hA hAi i
    _ ≤ P^(1+b+dC)*(P*(P^dP*M)) := mul_le_mul hCost hRsum
      (add_nonneg (labelTimeSobolevNorm_nonneg _ _) (labelTimeSobolevNorm_nonneg _ _)) (by positivity)
    _ = _ := by simp only [pow_add,pow_one]; ring

end ChaplyginBlowup.Acoustic
