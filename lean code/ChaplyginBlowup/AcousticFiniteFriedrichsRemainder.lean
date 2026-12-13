import ChaplyginBlowup.AcousticFiniteFriedrichsCommutatorLimit

/-! The differentiated principal and lower remainders and the original
forcing pass together through the outer Friedrichs mollifier. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 11000000 in
/-- The limit of the actual differentiated right-hand side, with the
undifferentiated symmetric generator kept on the left. -/
theorem exists_acousticFinite_friedrichsRemainder_weakLimit {T : ℝ} (hT : 0 ≤ T) {m : ℕ}
    (S : SymmetricSlabCoefficients T AcousticFibre)
    (A : Icc (0:ℝ) T → Fin 3 → ∀ l : List Space, l.length ≤ m → EnergySpace →L[ℝ] EnergySpace)
    (hAc : ∀ i l hl, Continuous (fun t => A t i l hl)) (a : AcousticCoordinateWord m)
    (J : ℕ → List Space → ℝ → EnergySpace)
    (hJw : ∀ n (t : Icc (0:ℝ) T), HasSpatialWeakDerivativesTo m (fun l => J n l t))
    (U₂ : ℕ → AcousticCoordinateWord m → TimeL2 T EnergySpace)
    (hU₂ : ∀ n b, (U₂ n b : ℝ → EnergySpace) =ᵐ[timeMeasure T] J n b.directions)
    {l : Filter ℕ} (hle : l ≤ atTop) (U : AcousticCoordinateWord m → TimeL2 T EnergySpace)
    {C : ℝ} (hC : ∀ n b, ‖U₂ n b‖ ≤ C)
    (hU : ∀ b φ, Tendsto (fun n => ⟪U₂ n b,φ⟫) l (𝓝 ⟪U b,φ⟫))
    (v g : ℕ → ℝ → EnergySpace) (V₂ F₂ : ℕ → TimeL2 T EnergySpace) (D F : TimeL2 T EnergySpace)
    (hVr : ∀ n, (V₂ n : ℝ → EnergySpace) =ᵐ[timeMeasure T] v n)
    (hFr : ∀ n, (F₂ n : ℝ → EnergySpace) =ᵐ[timeMeasure T] g n)
    {Bv Bf : ℝ} (hVb : ∀ n, ‖V₂ n‖ ≤ Bv) (hFb : ∀ n, ‖F₂ n‖ ≤ Bf)
    (hV : ∀ φ, Tendsto (fun n => ⟪V₂ n,φ⟫) l (𝓝 ⟪D,φ⟫))
    (hF : ∀ φ, Tendsto (fun n => ⟪F₂ n,φ⟫) l (𝓝 ⟪F,φ⟫)) :
    let w := List.ofFn a.2
    let hw : w.length ≤ m := by simpa only [w,List.length_ofFn] using Nat.lt_succ_iff.mp a.1.isLt
    ∃ (R₂ : ℕ → TimeL2 T EnergySpace) (R : TimeL2 T EnergySpace),
      (∀ n, (R₂ n : ℝ → EnergySpace) =ᵐ[timeMeasure T] fun t => spatialMollifier n
        ((∑ i, finiteOrderedJetCommutator (A (projIcc 0 T hT t) i)
          (fun k => spatialMollifierDerivative n (axis i) (J n k t)) a.directions
          (by simpa only [AcousticCoordinateWord.directions,List.length_map,w] using hw)) +
          (v n t - S.lower t (spatialMollifier n (J n a.directions t))) + g n t)) ∧
      ((R : ℝ → EnergySpace) =ᵐ[timeMeasure T] fun t =>
        (∑ i, acousticFinitePrincipalCommutator (A (projIcc 0 T hT t) i) (fun b => U b t) i w hw) +
          (D t - S.lower t (U a t)) + F t) ∧
      ∀ φ, Tendsto (fun n => ⟪R₂ n,φ⟫) l (𝓝 ⟪R,φ⟫) := by
  classical
  intro w hw
  choose P₂ P B hP₂r hPr hPb hP using fun i : Fin 3 =>
    exists_acousticFinite_principalCommutator_weakLimit hT (fun t => A t i) (hAc i) i w hw
      J hJw U₂ hU₂ hle U hC hU
  obtain ⟨Q,hQ⟩ := exists_timeOperator_action S.lower S.lowerContinuous
  let X (n : ℕ) := timeL2_spatialMollifier T n (U₂ n a)
  let Y (n : ℕ) := (∑ i, P₂ i n) + (V₂ n-Q (X n)) + F₂ n
  let R := (∑ i, P i) + (D-Q (U a)) + F
  let μ := timeMeasure T
  have hQ₂ (n : ℕ) : (Q (X n) : ℝ → EnergySpace) =ᵐ[μ] fun t =>
      S.lower t (spatialMollifier n (J n a.directions t)) := by
    filter_upwards [hQ (X n),(spatialMollifier n).coeFn_compLpL (μ := μ) (U₂ n a),hU₂ n a] with t h₁ h₂ h₃
    change X n t = spatialMollifier n (U₂ n a t) at h₂
    change U₂ n a t = J n a.directions t at h₃
    rw [h₁,h₂,h₃]
  have hQr (φ : TimeL2 T EnergySpace) : Tendsto (fun n => ⟪Q (X n),φ⟫) l (𝓝 ⟪Q (U a),φ⟫) := by
    simpa only [X,adjoint_inner_right] using
      tendsto_inner_timeL2_spatialMollifier_of_weak hle (fun n => hC n a) (hU a) (Q.adjoint φ)
  have hYb (n : ℕ) : ‖Y n‖ ≤ (∑ i, B i) + (Bv+‖Q‖*C) + Bf := by
    have hQb := (Q.le_opNorm (X n)).trans (mul_le_mul_of_nonneg_left
      ((norm_timeL2_spatialMollifier_apply_le T n _).trans (hC n a)) (norm_nonneg _))
    have hPb' : ‖∑ i, P₂ i n‖ ≤ ∑ i, B i := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hPb i n)
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add hPb' ((norm_sub_le _ _).trans (add_le_add (hVb n) hQb)))) (hFb n))
  have hY (φ : TimeL2 T EnergySpace) : Tendsto (fun n => ⟪Y n,φ⟫) l (𝓝 ⟪R,φ⟫) := by
    have hSum := tendsto_finsetSum (Finset.univ : Finset (Fin 3)) (fun i _ => hP i φ)
    simpa only [Y,R,inner_add_left,inner_sub_left,sum_inner] using ((hSum.add ((hV φ).sub (hQr φ))).add (hF φ))
  refine ⟨fun n => timeL2_spatialMollifier T n (Y n),R,?_,?_,
    fun φ => tendsto_inner_timeL2_spatialMollifier_of_weak hle hYb hY φ⟩
  · intro n
    let Pn := ∑ i, P₂ i n
    have hPRep := ae_all_iff.mpr (fun i => hP₂r i n)
    filter_upwards [(spatialMollifier n).coeFn_compLpL (μ := μ) (Y n),Lp.coeFn_add (Pn+(V₂ n-Q (X n))) (F₂ n),
      Lp.coeFn_add Pn (V₂ n-Q (X n)),Lp.coeFn_sub (V₂ n) (Q (X n)),
      Lp.coeFn_finsetSum Finset.univ (fun i => P₂ i n),hPRep,hQ₂ n,hVr n,hFr n]
      with t h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
    change timeL2_spatialMollifier T n (Y n) t = spatialMollifier n (Y n t) at h₁
    change Y n t = (Pn+(V₂ n-Q (X n))) t+F₂ n t at h₂
    change (Pn+(V₂ n-Q (X n))) t = Pn t+(V₂ n-Q (X n)) t at h₃
    change (V₂ n-Q (X n)) t = V₂ n t-Q (X n) t at h₄
    change Pn t = ∑ i, P₂ i n t at h₅
    rw [h₁,h₂,h₃,h₄,h₅,h₇,h₈,h₉]
    simp only [h₆,w,AcousticCoordinateWord.directions]
  · let P₀ := ∑ i, P i
    have hPRep := ae_all_iff.mpr hPr
    filter_upwards [Lp.coeFn_add (P₀+(D-Q (U a))) F,Lp.coeFn_add P₀ (D-Q (U a)),
      Lp.coeFn_sub D (Q (U a)),Lp.coeFn_finsetSum Finset.univ P,hPRep,hQ (U a)] with t h₁ h₂ h₃ h₄ h₅ h₆
    change R t = (P₀+(D-Q (U a))) t+F t at h₁
    change (P₀+(D-Q (U a))) t = P₀ t+(D-Q (U a)) t at h₂
    change (D-Q (U a)) t = D t-Q (U a) t at h₃
    change P₀ t = ∑ i, P i t at h₄
    rw [h₁,h₂,h₃,h₄,h₆]
    simp only [h₅]

end ChaplyginBlowup.Acoustic
