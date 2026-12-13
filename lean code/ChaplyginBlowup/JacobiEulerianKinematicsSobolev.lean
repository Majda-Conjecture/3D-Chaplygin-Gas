import ChaplyginBlowup.JacobiMatrixTraceSobolev

/-! The two Sobolev norms of the physical velocity, material rate
and displacement are taken on the representatives of one solution. -/

noncomputable section

open Set Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Variational

private theorem labelTimeSobolevNorm_sq_sum {T : ℝ}
    (U : List Space → spaceFirstL2 T) (n : ℕ) :
    labelTimeSobolevNorm U n ^ 2 =
      ∑ k ∈ range (n+1), (n.choose k:ℝ)*∑ i : Fin k → Fin 3, ‖U ((List.ofFn i).map axis)‖^2 := by
  unfold labelTimeSobolevNorm
  rw [Real.sq_sqrt]
  exact sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

set_option maxHeartbeats 550000 in
/-- Integration in time of the same spatial Sobolev energy represented
by the continuous trace. -/
theorem labelTimeSobolevNorm_traceToLp_le {T : ℝ} (hT : 0 ≤ T)
    (U : List Space → Trace T SpatialL2) (n : ℕ) :
    labelTimeSobolevNorm (fun l => slabSpatialSlices T (traceToLp hT (U l))) n ≤
      Real.sqrt T*‖spatialSobolevTraceSize U n‖ := by
  let Q := spatialSobolevTraceSize U n
  let W (l : List Space) := slabSpatialSlices T (traceToLp hT (U l))
  let f (k : ℕ) (i : Fin k → Fin 3) (t : ℝ) :=
    ‖traceExtension hT (U ((List.ofFn i).map axis)) t‖^2
  have hf (k : ℕ) (i : Fin k → Fin 3) : Continuous (f k i) :=
    (((U ((List.ofFn i).map axis)).continuous.comp continuous_projIcc).norm.pow 2)
  have hEnergy (t : ℝ) : ‖traceExtension hT Q t‖^2 =
      ∑ k ∈ range (n+1), (n.choose k:ℝ)*∑ i : Fin k → Fin 3, f k i t := by
    change ‖Real.sqrt (∑ k ∈ range (n+1), (n.choose k:ℝ)*∑ i : Fin k → Fin 3, f k i t)‖^2 = _
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt]
    exact sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  let F (k : ℕ) (t : ℝ) := (n.choose k:ℝ)*∑ i : Fin k → Fin 3, f k i t
  have hF (k : ℕ) : IntervalIntegrable (F k) volume 0 T :=
    ((continuous_finsetSum univ fun i _ => hf k i).const_mul (n.choose k:ℝ)).intervalIntegrable 0 T
  have hInt : (∫ t in 0..T, ‖traceExtension hT Q t‖^2) =
      ∑ k ∈ range (n+1), (n.choose k:ℝ)*∑ i : Fin k → Fin 3, ∫ t in 0..T, f k i t := calc
    _ = ∫ t in 0..T, ∑ k ∈ range (n+1), F k t :=
      congrArg (fun g : ℝ → ℝ => ∫ t in 0..T, g t) (funext hEnergy)
    _ = ∑ k ∈ range (n+1), ∫ t in 0..T, F k t :=
      intervalIntegral.integral_finsetSum (f := F) (fun k _ => hF k)
    _ = _ := by
      apply sum_congr rfl
      intro k _
      have hInner : (∫ t in 0..T, ∑ i : Fin k → Fin 3, f k i t) =
          ∑ i : Fin k → Fin 3, ∫ t in 0..T, f k i t :=
        intervalIntegral.integral_finsetSum (f := f k) (fun i _ => (hf k i).intervalIntegrable 0 T)
      exact (intervalIntegral.integral_const_mul (n.choose k:ℝ)
        (fun t => ∑ i : Fin k → Fin 3, f k i t)).trans (congrArg ((n.choose k:ℝ) * ·) hInner)
  have hSq : labelTimeSobolevNorm W n ^ 2 = ‖traceToLp hT Q‖^2 := calc
    _ = ∑ k ∈ range (n+1), (n.choose k:ℝ)*∑ i : Fin k → Fin 3, ‖W ((List.ofFn i).map axis)‖^2 :=
      labelTimeSobolevNorm_sq_sum W n
    _ = ∑ k ∈ range (n+1), (n.choose k:ℝ)*∑ i : Fin k → Fin 3, ∫ t in 0..T, f k i t := by
      apply sum_congr rfl
      intro k _
      apply congrArg ((n.choose k:ℝ) * ·)
      apply sum_congr rfl
      intro i _
      rw [show ‖W ((List.ofFn i).map axis)‖ = ‖traceToLp hT (U ((List.ofFn i).map axis))‖
        from (slabSpatialSlices T).norm_map _]
      exact timeL2_norm_sq_of_ae hT (traceToLp_ae hT (U ((List.ofFn i).map axis)))
    _ = _ := hInt.symm.trans (timeL2_norm_sq_of_ae hT (traceToLp_ae hT Q)).symm
  apply (sq_le_sq₀ (labelTimeSobolevNorm_nonneg W n) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg Q))).mp
  change labelTimeSobolevNorm W n ^ 2 ≤ (Real.sqrt T*‖Q‖)^2
  rw [hSq,timeL2_norm_sq_of_ae hT (traceToLp_ae hT Q),mul_pow,Real.sq_sqrt hT]
  have hIntegrable : IntervalIntegrable (fun t => ‖traceExtension hT Q t‖^2) volume 0 T :=
    ((Q.continuous.comp continuous_projIcc).norm.pow 2).intervalIntegrable 0 T
  calc
    _ ≤ ∫ _ in 0..T, ‖Q‖^2 := intervalIntegral.integral_mono_on hT hIntegrable intervalIntegrable_const
      (fun t _ => pow_le_pow_left₀ (norm_nonneg _) (Q.norm_coe_le_norm (projIcc 0 T hT t)) 2)
    _ = T*‖Q‖^2 := by simp [intervalIntegral.integral_const,smul_eq_mul]

set_option maxHeartbeats 550000 in
/-- The Hilbert norm of the time-continuous primitive is controlled
by the same differentiated label velocity. -/
theorem norm_spatialSobolevTraceSize_le_labelTimeSobolevNorm_of_word_bounds
    {T K : ℝ} (hK : 0 ≤ K) (V : List Space → Trace T SpatialL2)
    (p : List Space → spaceFirstL2 T) (n : ℕ)
    (hV : ∀ l : List Space, l.length ≤ n → ‖V l‖ ≤ K*‖p l‖) :
    ‖spatialSobolevTraceSize V n‖ ≤ K*labelTimeSobolevNorm p n := by
  have hR := mul_nonneg hK (labelTimeSobolevNorm_nonneg p n)
  apply (ContinuousMap.norm_le _ hR).mpr
  intro t
  change ‖Real.sqrt (∑ k ∈ range (n+1), (n.choose k:ℝ)*
    ∑ i : Fin k → Fin 3, ‖V ((List.ofFn i).map axis) t‖^2)‖ ≤ _
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  apply (Real.sqrt_le_left hR).mpr
  rw [mul_pow,labelTimeSobolevNorm_sq_sum]
  calc
    _ ≤ ∑ k ∈ range (n+1), (n.choose k:ℝ)*
        ∑ i : Fin k → Fin 3, (K*‖p ((List.ofFn i).map axis)‖)^2 := by
      apply sum_le_sum
      intro k hk
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply sum_le_sum
      intro i _
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      exact ((V ((List.ofFn i).map axis)).norm_coe_le_norm t).trans
        (hV _ (by simpa only [List.length_map,List.length_ofFn] using Nat.le_of_lt_succ (mem_range.mp hk)))
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      simp only [mul_pow,← mul_sum]
      ring

set_option maxHeartbeats 1500000 in
/-- The velocity trace and the two integrated norms in (3.74) use
the same Eulerian velocity and displacement. The rate is Dξ, obtained
from the normalized rate (D+γ)ξ of the variational solution. -/
theorem exists_eulerianRateDisplacement_physicalSobolev :
    ∃ K : ℝ, 0 < K ∧
    ∀ {T C : ℝ} (hT : 0 < T) {b m : ℕ}, 4 ≤ b → b ≤ m →
    ∀ {X v : SpaceTime → Space} {ρ β : SpaceTime → ℝ} {G : MassSlabL2 T ρ}
      (S : OrdinaryJacobiSolution X v ρ β G),
    slabVolume T ≤ ENNReal.ofReal C • slabMassMeasure T ρ →
    ∀ (U Ξ : List Space → Trace T SpatialL2),
    (∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t)) →
    (∀ t, HasSpatialWeakDerivativesTo m (fun l => Ξ l t)) →
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), traceToLp hT.le (U []) t x = S.velocity (t,x)) →
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), traceToLp hT.le (Ξ []) t x = S.kinematics.ξ (t,x)) →
    let γ := relativeMassResidual ρ v
    let A (t : Icc (0:ℝ) T) (x : Space) :=
      velocityJacobian v (t,x)-γ (t,x) • (1 : Space →L[ℝ] Space)
    ∀ (hA : ∀ t, ContDiff ℝ ∞ (A t)) (s : List Space → ℝ)
      (hs : ∀ t l x, ‖orderedDerivative l (A t) x‖ ≤ s l),
    (∀ l : List Space, l.length ≤ m → Continuous (fun t => spatialOrderedMultiplier (hA t) s (hs t) l)) →
    let E := EuclideanSpace.basisFun (Fin 3) ℝ
    let a (t : Icc (0:ℝ) T) (l : List Space) :=
      orderedDerivative l (fun x => hilbertOperatorEntries E (A t x))
    (∀ t l, l.length ≤ m → MemLp (a t l) 2 (volume : Measure Space)) →
    ∀ {B₀ A₀ A₁ : ℝ}, 0 ≤ B₀ → 0 < A₀ → 0 ≤ A₁ →
    (∀ I : List (Fin 3), I.length ≤ b → s (I.map axis) ≤ B₀) →
    (∀ t (I : List (Fin 3)), I.length ≤ b → lpNorm (a t (I.map axis)) 2 volume ≤ A₀) →
    (∀ t (I : List (Fin 3)), I.length ≤ m → lpNorm (a t (I.map axis)) 2 volume ≤ A₁) →
    let V (j : ℕ) := ‖spatialSobolevTraceSize U j‖
    let W (j : ℕ) := ‖spatialSobolevTraceSize Ξ j‖
    let L₀ := (2:ℝ)^b*((1+(2:ℝ)^b)*B₀*W b)
    let L₁ := (2:ℝ)^m*((2+(2:ℝ)^b)*B₀*W m+(2:ℝ)^m*K*(A₁*W b+A₀*W m))
    let r := ∫ t, lpNorm (fun x => γ (t,x)) ∞ (volume : Measure Space) ∂timeMeasure T
    let ell := Real.pi/T*Real.exp (-r/2)
    ∃ D Ψ : List Space → spaceFirstL2 T,
      HasSpatialWeakDerivativesTo m D ∧ HasSpatialWeakDerivativesTo m Ψ ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        (slabSpatialSlices T).symm (D []) t x =
          S.kinematics.Dξ (t,x)-γ (t,x) • S.kinematics.ξ (t,x) ∧
        (slabSpatialSlices T).symm (Ψ []) t x = S.kinematics.ξ (t,x)) ∧
      V b+labelTimeSobolevNorm D b+ell*labelTimeSobolevNorm Ψ b ≤
        V b+Real.sqrt T*((2:ℝ)^b*(V b+L₀)+ell*W b) ∧
      V m+labelTimeSobolevNorm D m+ell*labelTimeSobolevNorm Ψ m ≤
        V m+Real.sqrt T*((2:ℝ)^m*(V m+L₁)+ell*W m) := by
  obtain ⟨K,hK,hMatrix⟩ := exists_jacobiMatrixTrace_Sobolev_twoOrders
  refine ⟨K,hK,?_⟩
  intro T C hT b m hb hbm X v ρ β G S hLower U Ξ hU hΞ hU₀ hΞ₀ γ A hA s hs hCont E a hMem
    B₀ A₀ A₁ hB₀ hA₀ hA₁ hCap hLow hHigh V W L₀ L₁ r ell
  obtain ⟨R,hR,hR₀,hEq⟩ := S.exists_materialRate_traceJets_of_eulerian hT.le hLower
    m U Ξ hU hΞ hU₀ hΞ₀ hA s hs hCont
  let Q (l : List Space) := R l-U l
  have hProduct (l : List Space) (hl : l.length ≤ m) (t : Icc (0:ℝ) T) :
      let M := spatialOrderedMultiplier (hA t) s (hs t)
      Q l t = M [] (Ξ l t)+spatialWeakCommutator M (fun j => Ξ j t) l := by
    intro M
    change R l t-U l t = _
    rw [hEq l hl t]
    abel
  have hMult := hMatrix hT.le hb hbm A hA 0 s hs Ξ Q hΞ hProduct
    (by simpa only [sub_zero] using hMem) hB₀ hA₀ hA₁ hCap
    (by simpa only [sub_zero] using hLow) (by simpa only [sub_zero] using hHigh)
  let L (j : ℕ) := ‖spatialSobolevTraceSize Q j‖
  have hSum (j : ℕ) : ‖spatialSobolevTraceSize R j‖ ≤ (2:ℝ)^j*(V j+L j) := by
    apply spatialSobolevTraceSize_le_of_wordBounds j R (add_nonneg (norm_nonneg _) (norm_nonneg _))
    intro k hk I
    let l := (List.ofFn I).map axis
    change ‖R l‖ ≤ _
    have he : R l = U l+Q l := by dsimp only [Q]; abel
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add (norm_coordinate_traceWord_le_sobolevTraceSize U hk I)
      (norm_coordinate_traceWord_le_sobolevTraceSize Q hk I))
  let D (l : List Space) := slabSpatialSlices T (traceToLp hT.le (R l))
  let Ψ (l : List Space) := slabSpatialSlices T (traceToLp hT.le (Ξ l))
  have hD := hasSpatialWeakDerivativesTo_slabTrace hT.le m R hR
  have hΨ := hasSpatialWeakDerivativesTo_slabTrace hT.le m Ξ hΞ
  have hEll : 0 ≤ ell := by dsimp only [ell]; positivity
  have hResult (j : ℕ) {J : ℝ} (hJ : L j ≤ J) :
      V j+labelTimeSobolevNorm D j+ell*labelTimeSobolevNorm Ψ j ≤
        V j+Real.sqrt T*((2:ℝ)^j*(V j+J)+ell*W j) := by
    have hAdd : V j+L j ≤ V j+J := add_le_add (le_refl (V j)) hJ
    have hPow : 0 ≤ (2:ℝ)^j := pow_nonneg (by norm_num) j
    have hRbound : ‖spatialSobolevTraceSize R j‖ ≤ (2:ℝ)^j*(V j+J) :=
      (hSum j).trans (mul_le_mul_of_nonneg_left hAdd hPow)
    have hRj : labelTimeSobolevNorm D j ≤ Real.sqrt T*((2:ℝ)^j*(V j+J)) :=
      (labelTimeSobolevNorm_traceToLp_le hT.le R j).trans
        (mul_le_mul_of_nonneg_left hRbound (Real.sqrt_nonneg T))
    have hΞj : labelTimeSobolevNorm Ψ j ≤ Real.sqrt T*W j :=
      labelTimeSobolevNorm_traceToLp_le hT.le Ξ j
    calc
      _ ≤ V j+Real.sqrt T*((2:ℝ)^j*(V j+J))+ell*(Real.sqrt T*W j) :=
        add_le_add (add_le_add (le_refl (V j)) hRj) (mul_le_mul_of_nonneg_left hΞj hEll)
      _ = _ := by
        rw [mul_add (Real.sqrt T) ((2:ℝ)^j*(V j+J)) (ell*W j),add_assoc,
          mul_left_comm ell (Real.sqrt T) (W j)]
  refine ⟨D,Ψ,hD,hΨ,?_,hResult b hMult.1,hResult m hMult.2⟩
  rw [show (slabSpatialSlices T).symm (D []) = traceToLp hT.le (R []) from
        (slabSpatialSlices T).symm_apply_apply _,
      show (slabSpatialSlices T).symm (Ψ []) = traceToLp hT.le (Ξ []) from
        (slabSpatialSlices T).symm_apply_apply _]
  filter_upwards [hR₀,hΞ₀] with t hr hξ
  exact hr.and hξ

end ChaplyginBlowup.Acoustic
