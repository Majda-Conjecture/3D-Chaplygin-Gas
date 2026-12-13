import ChaplyginBlowup.AcousticBesselProductTime
import ChaplyginBlowup.AcousticFixedCoefficientTimeBound
import ChaplyginBlowup.AcousticMaterialResidualTimeBound

/-! The lower-order mass input in the Bessel splitting uses the physical
mass source, sound gradient, and the two velocity components. Splitting
off the constant and fixed spatial factors retains one high norm. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev
open Sobolev (boundedSobolevCoefficient exists_complexShiftedCoefficient_timeJets_bound
  exists_boundedComplexCoefficient_timeJets_norm scalarCoefficientL2 scalarCoefficientL2_ae)

local notation "L²c" => Sobolev.SpatialL2

set_option maxHeartbeats 19000000 in
theorem exists_weightedMaterialMass_timeJets_of_tame_products :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T : ℝ} (b n : ℕ), 5 ≤ b → b ≤ n →
    ∀ (a R : ℝ) (c γ f : SpaceTime → ℝ) (v u q : SpaceTime → Space)
      (z : SpaceTime → ℝ) (r : TimeL2 T L²c),
    let g (w : SpaceTime) := conjugatingLogGradient a R w.2
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), r t x =
      (((c (t,x))⁻¹*conjugatingWeight a R x*f (t,x)-⟪g (t,x),u (t,x)⟫-
        ⟪g (t,x),q (t,x)⟫-((c (t,x))⁻¹)*⟪spatialGradient c (t,x),q (t,x)⟫+
        (⟪v (t,x),g (t,x)⟫+γ (t,x))*z (t,x)):ℝ)) →
    ∀ (F Z : List Space → TimeL2 T L²c) (Q U : Fin 3 → List Space → TimeL2 T L²c),
    HasTimeL2SpatialWeakDerivativesTo n F → HasTimeL2SpatialWeakDerivativesTo n Z →
    (∀ i, HasTimeL2SpatialWeakDerivativesTo n (Q i)) →
    (∀ i, HasTimeL2SpatialWeakDerivativesTo n (U i)) →
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      F [] t x = (conjugatingWeight a R x*f (t,x):ℝ)) →
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), Z [] t x = (z (t,x):ℂ)) →
    (∀ i, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), Q i [] t x = (q (t,x) i:ℂ)) →
    (∀ i, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), U i [] t x = (u (t,x) i:ℂ)) →
    let A (j : Fin 3 ⊕ Bool) (t : ℝ) (x : Space) : ℂ :=
      match j with
      | .inl i => (-((c (t,x))⁻¹)*(spatialGradient c (t,x) i):ℝ)
      | .inr false => ((c (t,x))⁻¹-1:ℝ)
      | .inr true => (⟪v (t,x),g (t,x)⟫+γ (t,x):ℝ)
    let H (j : Fin 3 ⊕ Bool) :=
      match j with
      | .inl i => Q i
      | .inr false => F
      | .inr true => Z
    let B (i : Fin 3) (_ : ℝ) (x : Space) : ℂ := (-(conjugatingLogGradient a R x i):ℝ)
    (∀ j t, ContDiff ℝ ∞ (A j t)) → (∀ i t, ContDiff ℝ ∞ (B i t)) →
    (∀ j t, MemLp (A j t) ⊤ (volume : Measure Space)) →
    (∀ i t, MemLp (B i t) ⊤ (volume : Measure Space)) →
    ∀ (d : (Fin 3 ⊕ Bool) → List Space → ℝ) (e : Fin 3 → List Space → ℝ),
    (∀ j t l x, ‖orderedDerivative l (A j t) x‖ ≤ d j l) →
    (∀ i t l x, ‖orderedDerivative l (B i t) x‖ ≤ e i l) →
    (∀ j l, AEStronglyMeasurable (fun w : SpaceTime => orderedDerivative l (A j w.1) w.2)
      ((timeMeasure T).prod (volume : Measure Space))) →
    (∀ i l, AEStronglyMeasurable (fun w : SpaceTime => orderedDerivative l (B i w.1) w.2)
      ((timeMeasure T).prod (volume : Measure Space))) →
    ∀ (E : (Fin 3 ⊕ Bool) → ℝ → List Space → L²c) {A₀ A₁ H₀ H₁ B₀ M : ℝ},
    0 < A₀ → 0 ≤ A₁ → 0 ≤ B₀ → 0 ≤ M →
    (∀ j, ∀ᵐ t ∂timeMeasure T,
      (∀ l : List Space, l.length ≤ n → (E j t l : Space → ℂ) =ᵐ[volume] orderedDerivative l (A j t)) ∧
      HasSpatialWeakDerivativesTo n (E j t) ∧
      (∀ k ≤ b, spatialWordMaximum (E j t) k ≤ A₀) ∧
      (∀ k ≤ n, spatialWordMaximum (E j t) k ≤ A₁)) →
    (∀ j, ‖timeSpatialWordControl (H j) b‖ ≤ H₀) →
    (∀ j, ‖timeSpatialWordControl (H j) n‖ ≤ H₁) →
    (∀ i (J : List (Fin 3)), J.length ≤ n → e i (J.map axis) ≤ B₀) →
    (∀ i (J : List (Fin 3)), J.length ≤ n → ‖(Q i+U i) (J.map axis)‖ ≤ M) →
    ∃ V : List Space → TimeL2 T L²c,
      V [] = r ∧ HasTimeL2SpatialWeakDerivativesTo n V ∧
      ∀ I : List (Fin 3), I.length ≤ n →
        ‖V (I.map axis)‖ ≤ ‖F (I.map axis)‖+(2:ℝ)^I.length*C*(A₁*H₀+A₀*H₁)+
          ((2:ℝ)^I.length*(3:ℝ)^(I.length+2))*(B₀*M) := by
  obtain ⟨C,hC,hMul⟩ := exists_complexShiftedCoefficient_timeJets_bound
  refine ⟨5*C,by positivity,?_⟩
  intro T b n hb hbn a R c γ f v u q z r g hr F Z Q U hF hZ hQ hU hF₀ hZ₀ hQ₀ hU₀
    A H B hA hB hMA hMB d e hd he hdMeas heMeas E A₀ A₁ H₀ H₁ B₀ M hA₀ hA₁ hB₀ hM hE hH₀ hH₁ hd₀ hM₀
  have hH (j : Fin 3 ⊕ Bool) : HasTimeL2SpatialWeakDerivativesTo n (H j) := by
    rcases j with j | j
    · exact hQ j
    · cases j
      · exact hF
      · exact hZ
  choose P hP₀ hP hPN using fun j : Fin 3 ⊕ Bool =>
    hMul (A j) (hA j) [] b n n hb hbn le_rfl (d j) (hd j) (hdMeas j) (hMA j)
      (E j) (H j) (hH j) hA₀ hA₁ (hE j)
  choose S hS₀ hS hSN using fun i : Fin 3 =>
    exists_boundedComplexCoefficient_timeJets_norm n (B i) (hB i) (e i) (he i) (heMeas i)
      (hMB i) (Q i+U i) ((hQ i).add (hU i)) hB₀ hM (hd₀ i) (hM₀ i)
  let L (l : List Space) := ∑ j,P j l
  let D (l : List Space) := ∑ i,S i l
  let V := F+L+D
  have hL : HasTimeL2SpatialWeakDerivativesTo n L :=
    HasTimeL2SpatialWeakDerivativesTo.finsetSum Finset.univ P (fun j _ => hP j)
  have hD : HasTimeL2SpatialWeakDerivativesTo n D :=
    HasTimeL2SpatialWeakDerivativesTo.finsetSum Finset.univ S (fun i _ => hS i)
  refine ⟨V,?_,(hF.add hL).add hD,?_⟩
  · apply Lp.ext
    have hQU (i : Fin 3) : ∀ᵐ t ∂timeMeasure T, (Q i+U i) [] t = Q i [] t+U i [] t :=
      Lp.coeFn_add (Q i []) (U i [])
    filter_upwards [hr,hF₀,hZ₀,ae_all_iff.mpr hQ₀,ae_all_iff.mpr hU₀,ae_all_iff.mpr hP₀,ae_all_iff.mpr hS₀,
      Lp.coeFn_fun_finsetSum Finset.univ (fun j => P j []),Lp.coeFn_fun_finsetSum Finset.univ (fun i => S i []),
      Lp.coeFn_add (F []) (L []),Lp.coeFn_add (F []+L []) (D []),ae_all_iff.mpr hQU]
      with t hrt hf hz hq hu hp hs hLt hDt h₁ h₂ hQUt
    change (F []+L []+D []) t = r t
    rw [show (F []+L []+D []) t = (F []+L []) t+D [] t from h₂,
      show (F []+L []) t = F [] t+L [] t from h₁,
      show L [] t = ∑ j,P j [] t from hLt,show D [] t = ∑ i,S i [] t from hDt]
    have hP' (j : Fin 3 ⊕ Bool) : ∀ᵐ x ∂(volume : Measure Space),
        P j [] t x = A j t x*H j [] t x := by
      rw [hp j]
      exact scalarCoefficientL2_ae (hMA j t) (H j [] t)
    have hS' (i : Fin 3) : ∀ᵐ x ∂(volume : Measure Space),
        S i [] t x = B i t x*(Q i [] t x+U i [] t x) := by
      rw [hs i,hQUt i]
      filter_upwards [scalarCoefficientL2_ae (hMB i t) (Q i [] t+U i [] t),
        Lp.coeFn_add (Q i [] t) (U i [] t)] with x hx hSum
      rw [hx,show (Q i [] t+U i [] t) x = Q i [] t x+U i [] t x from hSum]
    apply Lp.ext
    filter_upwards [hrt,hf,hz,ae_all_iff.mpr hq,ae_all_iff.mpr hu,ae_all_iff.mpr hP',ae_all_iff.mpr hS',
      Lp.coeFn_fun_finsetSum Finset.univ (fun j => P j [] t),Lp.coeFn_fun_finsetSum Finset.univ (fun i => S i [] t),
      Lp.coeFn_add (F [] t) (∑ j,P j [] t),Lp.coeFn_add (F [] t+∑ j,P j [] t) (∑ i,S i [] t)]
      with x hx hFx hZx hQx hUx hPx hSx hLx hDx h₃ h₄
    rw [show (F [] t+∑ j,P j [] t+∑ i,S i [] t) x = (F [] t+∑ j,P j [] t) x+(∑ i,S i [] t) x from h₄,
      show (F [] t+∑ j,P j [] t) x = F [] t x+(∑ j,P j [] t) x from h₃,
      show (∑ j,P j [] t) x = ∑ j,P j [] t x from hLx,
      show (∑ i,S i [] t) x = ∑ i,S i [] t x from hDx,hx,hFx]
    simp only [hPx,hSx,Fintype.sum_sum_type,Fintype.sum_bool,A,H,B,hQx,hUx,hZx,hFx,
      PiLp.inner_apply,Real.inner_apply]
    push_cast
    simp only [Finset.mul_sum,Finset.sum_add_distrib,mul_add,mul_assoc,neg_mul,Finset.sum_neg_distrib]
    ring
  · intro I hI
    let l := I.map axis
    have hPL (j : Fin 3 ⊕ Bool) : ‖P j l‖ ≤ (2:ℝ)^I.length*C*(A₁*H₀+A₀*H₁) := by
      refine (hPN j I hI (by simp only [List.length_nil,add_zero]; omega)
        (by simpa only [List.length_nil,add_zero] using hI)).trans ?_
      exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (hH₀ j) hA₁)
        (mul_le_mul_of_nonneg_left (hH₁ j) hA₀.le)) (by positivity)
    have hNL : ‖L l‖ ≤ (2:ℝ)^I.length*(5*C)*(A₁*H₀+A₀*H₁) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hPL j).trans_eq ?_)
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_sum,Fintype.card_fin,Fintype.card_bool,
        nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat]
      ring
    have hND : ‖D l‖ ≤ ((2:ℝ)^I.length*(3:ℝ)^(I.length+2))*(B₀*M) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hSN i I hI).trans_eq ?_)
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
        show I.length+2 = I.length+1+1 by omega,pow_succ]
      ring
    change ‖F l+L l+D l‖ ≤ _
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl hNL)) hND)

end ChaplyginBlowup.Acoustic
