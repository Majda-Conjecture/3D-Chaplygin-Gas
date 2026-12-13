import ChaplyginBlowup.AcousticBesselInputTimeBounds
import ChaplyginBlowup.AcousticFinitePressureData
import ChaplyginBlowup.PiolaFixedSobolevBudget

/-! Apply the Bessel divergence gain using the original pressure gradient
and the other momentum term at the same preceding order. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 15000000 in
theorem AcousticFinitePressureSpatialData.exists_pressureGradient_sub_timeJets
    {T κ M : ℝ} {n : ℕ} {ρ : ℝ → Space → ℝ}
    {hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space)}
    {D : ∀ l : List Space, l.length ≤ n → MemLp (fun z : SpaceTime =>
      orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T)}
    {S : Variables ℝ} {F : spaceFirstL2 T} (Y : AcousticFinitePressureSpatialData T n κ ρ hρ D S F)
    (B : List Space → TimeL2 T SpatialL2) (hB : HasTimeL2SpatialWeakDerivativesTo n B)
    (hNorm : ∀ w : List (Fin 3), w.length ≤ n → ‖B (w.map axis)‖ ≤ M) :
    ∃ Q : Fin 3 → List Space → TimeL2 T Sobolev.SpatialL2,
      (∀ i, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        Q i [] t x = (((S.q (t,x)-B [] t x) i : ℝ) : ℂ)) ∧
      (∀ i, HasTimeL2SpatialWeakDerivativesTo n (Q i)) ∧
      ∀ i (w : List (Fin 3)), w.length ≤ n →
        ‖Q i (w.map axis)‖ ≤ labelTimeSobolevNorm Y.gradient n+M := by
  let τ := timeMeasure T
  let U (l : List Space) := (slabSpatialSlices T).symm (Y.gradient l)
  have hU : HasTimeL2SpatialWeakDerivativesTo n U := by
    intro l e hl
    apply ae_isSpatialWeakDerivative_of_slabSpatialSlices
    simpa only [U,LinearIsometryEquiv.apply_symm_apply] using Y.gradient_spatial l e hl
  have hU₀ : ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), U [] t x = S.q (t,x) := by
    simpa only [U,Y.potential_base] using Y.gradient_represents []
  let W (l : List Space) := U l-B l
  have hW : HasTimeL2SpatialWeakDerivativesTo n W := hU.sub hB
  let L (i : Fin 3) := Complex.ofRealCLM.comp (EuclideanSpace.proj i : Space →L[ℝ] ℝ)
  let R (i : Fin 3) := (L i).compLpL 2 (volume : Measure Space)
  let Q (i : Fin 3) (l : List Space) := (R i).compLpL 2 τ (W l)
  have hL (i : Fin 3) : ‖L i‖ ≤ 1 := by
    apply (L i).opNorm_le_bound zero_le_one
    intro x
    change ‖(x i : ℂ)‖ ≤ 1*‖x‖
    simpa only [Complex.norm_real,one_mul] using PiLp.norm_apply_le x i
  have hQ (i : Fin 3) : HasTimeL2SpatialWeakDerivativesTo n (Q i) :=
    hW.map (R i) (fun _ _ _ h => h.compLpL (L i))
  have hQ₀ (i : Fin 3) : ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space),
      Q i [] t x = (((S.q (t,x)-B [] t x) i : ℝ) : ℂ) := by
    filter_upwards [(R i).coeFn_compLpL (W []),Lp.coeFn_sub (U []) (B []),hU₀] with t ht hs hu
    change Q i [] t = R i (W [] t) at ht
    change W [] t = U [] t-B [] t at hs
    rw [ht,hs]
    filter_upwards [(L i).coeFn_compLpL (U [] t-B [] t),Lp.coeFn_sub (U [] t) (B [] t),hu]
      with x hx hSub hVal
    change R i (U [] t-B [] t) x = L i ((U [] t-B [] t) x) at hx
    change (U [] t-B [] t) x = U [] t x-B [] t x at hSub
    rw [hx,hSub,hVal]
    rfl
  refine ⟨Q,hQ₀,hQ,?_⟩
  intro i j hj
  have hR : ‖(R i).compLpL 2 τ‖ ≤ 1 :=
    ((R i).norm_compLpL_le (p := 2) (μ := τ)).trans ((L i).norm_compLpL_le.trans (hL i))
  have hGrad : ‖Y.gradient (j.map axis)‖ ≤ labelTimeSobolevNorm Y.gradient n := by
    simpa only [List.ofFn_get] using
      (norm_weakWord_le_maximum Y.gradient j.get).trans (spatialWordMaximum_le_labelTimeSobolevNorm _ hj)
  calc
    _ ≤ 1*‖W (j.map axis)‖ := ((R i).compLpL 2 τ).le_of_opNorm_le hR _
    _ ≤ _ := by
      rw [one_mul]
      exact (norm_sub_le _ _).trans (add_le_add
        (((slabSpatialSlices T).symm.norm_map _).trans_le hGrad) (hNorm j hj))

set_option maxHeartbeats 15000000 in
theorem AcousticFinitePressureSpatialData.exists_besselDivergence_of_pressure_sub
    {T κ M : ℝ} {n : ℕ} {ρ : ℝ → Space → ℝ}
    {hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space)}
    {D : ∀ l : List Space, l.length ≤ n → MemLp (fun z : SpaceTime =>
      orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T)}
    {S : Variables ℝ} {F : spaceFirstL2 T} (Y : AcousticFinitePressureSpatialData T n κ ρ hρ D S F)
    (B : List Space → TimeL2 T SpatialL2) (hB : HasTimeL2SpatialWeakDerivativesTo n B)
    (hNorm : ∀ w : List (Fin 3), w.length ≤ n → ‖B (w.map axis)‖ ≤ M) :
    ∃ (H : Fin 3 → TimeL2 T Sobolev.SpatialL2) (Z : List Space → TimeL2 T Sobolev.SpatialL2),
      (∀ i, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        H i t x = (((S.q (t,x)-B [] t x) i : ℝ) : ℂ)) ∧
      (∀ᵐ t ∂timeMeasure T, Z [] t = Sobolev.besselDivergenceL2 (fun i => H i t)) ∧
      HasTimeL2SpatialWeakDerivativesTo (n+1) Z ∧
      ∀ w : List (Fin 3), w.length ≤ n+1 →
        ‖Z (w.map axis)‖ ≤ 9*(labelTimeSobolevNorm Y.gradient n+M) := by
  obtain ⟨Q,hQ₀,hQ,hQnorm⟩ := Y.exists_pressureGradient_sub_timeJets B hB hNorm
  obtain ⟨Z,hZ₀,hZ,hZnorm⟩ := Sobolev.exists_besselDivergence_timeL2_wordBound n Q hQ
  refine ⟨fun i => Q i [],Z,hQ₀,hZ₀,hZ,?_⟩
  intro w hw
  let j := w.drop (w.length-n)
  have hj : j.length ≤ n := by simp only [j,List.length_drop]; omega
  calc
    _ ≤ 3*∑ i, ‖Q i (j.map axis)‖ := hZnorm w hw
    _ ≤ 3*∑ _i : Fin 3, (labelTimeSobolevNorm Y.gradient n+M) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hQnorm i j hj) (by norm_num)
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]; ring

end ChaplyginBlowup.Acoustic
