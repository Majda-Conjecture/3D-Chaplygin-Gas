import ChaplyginBlowup.PreparedPacketNewtonInputReadouts
import ChaplyginBlowup.FiniteFlowJacobianBoundsFromSuprema

/-! The general packet lift uses the parent maps and the transported
phase of the profile construction. -/

noncomputable section

open Set InnerProductSpace
open scoped ContDiff NNReal

namespace ChaplyginBlowup.Acoustic

/-- Use the actual parent diffeomorphisms to read the phase and physical phase
normal, and the original closed profile words to pay for the lifted flow.
The inverse spatial Hessian bound is in physical coordinates. Composing
the inverse differential with the parent map gives the label bound. -/
def PreparedPacketPhaseFlowData.of_parent_maps
    {T freq : ℝ} (hT : 0 < T) {N : ℕ} {v : SpaceTime → Space}
    (Φ : ℝ → Space ≃ₜ Space) (m₀ : Space) (V : ℕ → SoundProfile)
    (J H B₁ B₃ : ℝ≥0) (hm₀ : ‖m₀‖ ≤ 1) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let X (z : SpaceTime) := Φ z.1 z.2
    let Y (z : SpaceTime) := (Φ z.1).symm z.2
    let φ (z : SpaceTime) := innerSL ℝ m₀ (Y z)
    let m (z : SpaceTime) := (velocityJacobian Y z).adjoint m₀
    let Q := H*J
    let D := Q+J*max 1 J
    let slice j i (t : I) (y : Space × ℝ) :=
      iteratedDerivWithin i (fun s => V j ((s,y.1),y.2)) I (t:ℝ)
    ClosedSlabFlowRegularity T X v →
    (∀ y, Φ 0 y = y) →
    ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ Y S →
    (∀ t ∈ I, LipschitzWith J (Φ t : Space → Space) ∧
      LipschitzWith J ((Φ t).symm : Space → Space)) →
    (∀ (t : I) x, ‖iteratedFDeriv ℝ 2 ((Φ t).symm : Space → Space) x‖ ≤ H) →
    (∀ (t : I) x θ, inner ℝ (m (t,x)) (V 1 ((t,x),θ)).fst = 0) →
    (∀ j ∈ Finset.Icc 1 N, ContDiffOn ℝ ∞ (V j) Ω) →
    (∀ j ∈ Finset.Icc 1 N, ∀ (t : I) (y : Space × ℝ),
      let B := if j ≤ 2 then B₁ else B₃
      ‖slice j 0 t y‖ ≤ B ∧ ‖slice j 1 t y‖ ≤ B ∧
        ‖orderedDerivative [(0,1)] (slice j 0 t) y‖ ≤ B ∧
        ∀ i : Fin 3, ‖orderedDerivative [(axis i,0)] (slice j 0 t) y‖ ≤ B) →
    T*(2*((D*(5*B₁):ℝ≥0):ℝ)+((Finset.Icc 3 N).card:ℝ)*((D*(5*B₃):ℝ≥0):ℝ)) ≤ freq →
    PreparedPacketPhaseFlowData T freq N v φ V := by
  intro I S Ω X Y φ m Q D slice flow hInit hX hY hDist hSecond hPerp hV hWords hFreq
  have hXs (t : ℝ) (ht : t ∈ I) : Differentiable ℝ (Φ t : Space → Space) :=
    (contDiffOn_univ.mp (hX.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ => ⟨ht,mem_univ _⟩))).differentiable (by simp : (∞:ℕ∞ω) ≠ 0)
  have hYslice (t : ℝ) (ht : t ∈ I) : ContDiff ℝ ∞ ((Φ t).symm : Space → Space) :=
    contDiffOn_univ.mp (hY.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ => ⟨ht,mem_univ _⟩))
  have hYs (t : ℝ) (ht : t ∈ I) : Differentiable ℝ ((Φ t).symm : Space → Space) :=
    (hYslice t ht).differentiable (by simp)
  have hLip (t : ℝ) (ht : t ∈ I) : LipschitzWith H (fun x => velocityJacobian Y (t,x)) := by
    change LipschitzWith H (fderiv ℝ ((Φ t).symm : Space → Space))
    apply lipschitzWith_of_nnnorm_fderiv_le
      (((hYslice t ht).fderiv_right (m := ∞) (by simp)).differentiable (by simp))
    intro x
    apply NNReal.coe_le_coe.mp
    change ‖fderiv ℝ (fderiv ℝ ((Φ t).symm : Space → Space)) x‖ ≤ (H:ℝ)
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv (n := 1)]
    exact hSecond ⟨t,ht⟩ x
  have hJac (t : ℝ) (ht : t ∈ I) (x : Space) :
      inverseFlowJacobian X (t,x) = velocityJacobian Y (t,Φ t x) :=
    inverseFlowJacobian_eq_fderiv_symm Φ t x (hXs t ht) (hYs t ht)
  refine
    { maps := Φ
      l := innerSL ℝ m₀
      m := m
      J := J
      Q := Q
      C₁ := 5*B₁
      C₃ := 5*B₃
      labelNorm := (innerSL_apply_norm ℝ m₀).trans_le hm₀
      regularity := flow
      initial := hInit
      differentiableForward := hXs
      phase := ?_
      phaseDerivative := ?_
      transverse := fun t ht => hPerp ⟨t,ht⟩
      distortion := hDist
      inverseBound := ?_
      inverseLipschitz := ?_
      profileBound := preparedPacket_profileBound_of_closed_words hT V B₁ B₃ hV hWords
      frequency := hFreq }
  · intro t _ y
    exact congrArg (innerSL ℝ m₀) ((Φ t).symm_apply_apply y)
  · intro t ht x
    have hd := (innerSL ℝ m₀).hasFDerivAt.comp x ((hYs t ht) x).hasFDerivAt
    change HasFDerivAt (fun y => φ (t,y))
      ((innerSL ℝ m₀).comp (velocityJacobian Y (t,x))) x at hd
    have he : (innerSL ℝ m₀).comp (velocityJacobian Y (t,x)) = innerSL ℝ (m (t,x)) := by
      ext a
      exact (ContinuousLinearMap.adjoint_inner_left (velocityJacobian Y (t,x)) a m₀).symm
    rwa [he] at hd
  · intro t ht x
    change ‖inverseFlowJacobian X (t,x)‖ ≤ (J:ℝ)
    rw [hJac t ht x]
    exact norm_fderiv_le_of_lipschitz ℝ (hDist t ht).2
  · intro t ht
    change LipschitzWith Q (fun x => inverseFlowJacobian X (t,x))
    simpa only [hJac t ht, Q, Function.comp_def] using (hLip t ht).comp (hDist t ht).1

/-- Read a fixed low-order word of the full profile from its actual mean
and oscillatory parts. The normalization multiplies the differentiated
oscillatory profile at the chosen time, including at either endpoint. -/
theorem preparedPacket_closed_word_le_of_split
    {T : ℝ} (hT : 0 < T) {V M U : SoundProfile} :
    let I := Icc (0:ℝ) T
    let Ω := (I ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
    let slice (F : SoundProfile) (k : ℕ) (t : I) (y : Space × ℝ) :=
      iteratedDerivWithin k (fun s => F ((s,y.1),y.2)) I (t:ℝ)
    EqOn V (M+U) Ω → ContDiffOn ℝ ∞ M Ω → ContDiffOn ℝ ∞ U Ω →
    ∀ (t : I) (k : ℕ) (ds : List (Space × ℝ)), k+ds.length ≤ 1 →
    ∀ (y : Space × ℝ) {w A Cmean Cosc : ℝ},
      0 < w → w ≤ A → 0 ≤ Cosc →
      ‖orderedDerivative ds (slice M k t) y‖ ≤ Cmean →
      ‖w⁻¹ • orderedDerivative ds (slice U k t) y‖ ≤ Cosc →
      ‖orderedDerivative ds (slice V k t) y‖ ≤ Cmean+A*Cosc := by
  intro I Ω slice hEq hM hU t k ds hOrder y w A Cmean Cosc hw hA hC hMean hOsc
  have hRestrict (F : SoundProfile) (hF : ContDiffOn ℝ ∞ F Ω) (q : Space × ℝ) :
      ContDiffOn ℝ ∞ (fun s => F ((s,q.1),q.2)) I :=
    hF.comp ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const).contDiffOn
      (fun _ hs => ⟨⟨hs,mem_univ _⟩,mem_univ _⟩)
  have hSlice : slice V k t = slice M k t + slice U k t := by
    funext q
    change slice V k t q = slice M k t q + slice U k t q
    calc
      _ = slice (M+U) k t q :=
        iteratedDerivWithin_congr (fun _ hs => hEq ⟨⟨hs,mem_univ _⟩,mem_univ _⟩) t.property
      _ = _ := iteratedDerivWithin_add t.property (uniqueDiffOn_Icc hT)
        ((hRestrict M hM q).contDiffWithinAt t.property |>.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl k))
        ((hRestrict U hU q).contDiffWithinAt t.property |>.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl k))
  have hAdd : orderedDerivative ds (slice V k t) y =
      orderedDerivative ds (slice M k t) y + orderedDerivative ds (slice U k t) y := by
    rw [hSlice]
    cases k with
    | zero =>
      have hSmooth (F : SoundProfile) (hF : ContDiffOn ℝ ∞ F Ω) :
          ContDiffOn ℝ ∞ (slice F 0 t) univ := by
        simp only [slice,iteratedDerivWithin_zero]
        change ContDiffOn ℝ ∞ (F ∘ fun y : Space × ℝ => (((t:ℝ),y.1),y.2)) univ
        exact hF.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd).contDiffOn
          (fun _ _ => ⟨⟨t.property,mem_univ _⟩,mem_univ _⟩)
      exact orderedDerivative_add isOpen_univ ds (hSmooth M hM) (hSmooth U hU) (mem_univ _)
    | succ k =>
      have hds : ds = [] := List.length_eq_zero_iff.mp (by omega)
      subst ds
      rfl
  have hUnscaled : ‖orderedDerivative ds (slice U k t) y‖ ≤ A*Cosc := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hw)] at hOsc
    exact ((inv_mul_le_iff₀ hw).mp hOsc).trans (mul_le_mul_of_nonneg_right hA hC)
  rw [hAdd]
  exact (norm_add_le _ _).trans (add_le_add hMean hUnscaled)

end ChaplyginBlowup.Acoustic
