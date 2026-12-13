import ChaplyginBlowup.AcousticFiniteComplexTimeProduct

/-! The mass residual used inside the gradient Bessel remainder at
fixed order. The coefficient families keep the original weighted force,
sound gradient, and the two velocity fields. -/

noncomputable section

open Set Filter Finset MeasureTheory
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev
open Sobolev (exists_complexCoefficient_timeJets_of_finiteTrace scalarCoefficientL2_ae)

local notation "L²c" => Sobolev.SpatialL2

set_option maxHeartbeats 30000000 in
theorem exists_fixed_weightedMaterialMass_timeJets_of_spatialGradient {T C M : ℝ} (hT : 0 < T) (n : ℕ)
    (a R : ℝ) (c γ f : SpaceTime → ℝ) (v u q : SpaceTime → Space) (z : SpaceTime → ℝ) (Dc : SpaceTime → Space) (r : TimeL2 T L²c) :
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    let g (x : Space) := conjugatingLogGradient a R x
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), r t x =
      (((c (t,x))⁻¹*conjugatingWeight a R x*f (t,x)-⟪g x,u (t,x)⟫-
        ⟪g x,q (t,x)⟫-((c (t,x))⁻¹)*⟪Dc (t,x),q (t,x)⟫+
        (⟪v (t,x),g x⟫+γ (t,x))*z (t,x)):ℝ)) →
    ∀ (F Z : List Space → TimeL2 T L²c) (Q U : Fin 3 → List Space → TimeL2 T L²c),
    HasTimeL2SpatialWeakDerivativesTo n F → HasTimeL2SpatialWeakDerivativesTo n Z →
    (∀ i, HasTimeL2SpatialWeakDerivativesTo n (Q i)) → (∀ i, HasTimeL2SpatialWeakDerivativesTo n (U i)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), F [] t x = (conjugatingWeight a R x*f (t,x):ℝ)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), Z [] t x = (z (t,x):ℂ)) →
    (∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), Q i [] t x = (q (t,x) i:ℂ)) →
    (∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), U i [] t x = (u (t,x) i:ℂ)) →
    let A (j : Fin 3 ⊕ Bool) (t : I) (x : Space) : ℂ :=
      match j with
      | .inl i => (-((c (t,x))⁻¹)*(Dc (t,x) i):ℝ)
      | .inr false => ((c (t,x))⁻¹-1:ℝ)
      | .inr true => (⟪v (t,x),g x⟫+γ (t,x):ℝ)
    let H (j : Fin 3 ⊕ Bool) : List Space → TimeL2 T L²c :=
      match j with
      | .inl i => Q i
      | .inr false => F
      | .inr true => Z
    let B (i : Fin 3) (_ : I) (x : Space) : ℂ := (-(g x i):ℝ)
    (∀ j t, ContDiff ℝ ∞ (A j t)) → (∀ i t, ContDiff ℝ ∞ (B i t)) →
    (∀ j, HasContinuousBoundedSpatialDerivativesTo n (A j)) → (∀ i, HasContinuousBoundedSpatialDerivativesTo n (B i)) →
    (∀ j t, MemLp (A j t) ⊤ (volume : Measure Space)) → (∀ i t, MemLp (B i t) ⊤ (volume : Measure Space)) →
    0 ≤ C → 0 ≤ M →
    (∀ j (w : List (Fin 3)), w.length ≤ n → ∀ t x, ‖orderedDerivative (w.map axis) (A j t) x‖ ≤ C) →
    (∀ i (w : List (Fin 3)), w.length ≤ n → ∀ t x, ‖orderedDerivative (w.map axis) (B i t) x‖ ≤ C) →
    (∀ j (w : List (Fin 3)), w.length ≤ n → ‖H j (w.map axis)‖ ≤ M) →
    (∀ i (w : List (Fin 3)), w.length ≤ n → ‖(Q i+U i) (w.map axis)‖ ≤ M) →
    ∃ V : List Space → TimeL2 T L²c,
      V [] = r ∧ HasTimeL2SpatialWeakDerivativesTo n V ∧
      ∀ w : List (Fin 3), w.length ≤ n → ‖V (w.map axis)‖ ≤
        ‖F (w.map axis)‖+8*((2:ℝ)^w.length*(3:ℝ)^(w.length+1))*(C*M) := by
  intro I τ g hr F Z Q U hF hZ hQ hU hF₀ hZ₀ hQ₀ hU₀ A H B hA hB hAjet hBjet hMA hMB hC hM hAcap hBcap hHnorm hQUnorm
  have hH (j : Fin 3 ⊕ Bool) : HasTimeL2SpatialWeakDerivativesTo n (H j) := by
    rcases j with j | flag
    · exact hQ j
    · cases flag
      · exact hF
      · exact hZ
  choose P hP₀ hP hPN using fun j => exists_complexCoefficient_timeJets_of_finiteTrace hT.le n (A j)
    (hA j) (hAjet j) (hMA j) (H j) (hH j) hC hM (hAcap j) (hHnorm j)
  choose S hS₀ hS hSN using fun i => exists_complexCoefficient_timeJets_of_finiteTrace hT.le n (B i)
    (hB i) (hBjet i) (hMB i) (Q i+U i) ((hQ i).add (hU i)) hC hM (hBcap i) (hQUnorm i)
  let L (l : List Space) := ∑ j,P j l
  let D (l : List Space) := ∑ i,S i l
  let V := F+L+D
  have hL : HasTimeL2SpatialWeakDerivativesTo n L := HasTimeL2SpatialWeakDerivativesTo.finsetSum univ P (fun j _ => hP j)
  have hD : HasTimeL2SpatialWeakDerivativesTo n D := HasTimeL2SpatialWeakDerivativesTo.finsetSum univ S (fun i _ => hS i)
  refine ⟨V,?_,(hF.add hL).add hD,?_⟩
  · apply Lp.ext
    have hQU (i : Fin 3) : ∀ᵐ t ∂τ, (Q i+U i) [] t = Q i [] t+U i [] t := Lp.coeFn_add (Q i []) (U i [])
    filter_upwards [hr,hF₀,hZ₀,ae_all_iff.mpr hQ₀,ae_all_iff.mpr hU₀,ae_all_iff.mpr hP₀,ae_all_iff.mpr hS₀,
      Lp.coeFn_fun_finsetSum univ (fun j => P j []),Lp.coeFn_fun_finsetSum univ (fun i => S i []),
      Lp.coeFn_add (F []) (L []),Lp.coeFn_add (F []+L []) (D []),ae_all_iff.mpr hQU,ae_timeInterior T]
      with t hrt hf hz hq hu hp hs hLt hDt h₁ h₂ hQUt ht
    let s : I := ⟨t,Ioo_subset_Icc_self ht⟩
    have hs' : projIcc 0 T hT.le t = s := projIcc_of_mem hT.le s.property
    change (F []+L []+D []) t = r t
    rw [show (F []+L []+D []) t = (F []+L []) t+D [] t from h₂,
      show (F []+L []) t = F [] t+L [] t from h₁,
      show L [] t = ∑ j,P j [] t from hLt,show D [] t = ∑ i,S i [] t from hDt]
    have hP' (j : Fin 3 ⊕ Bool) : ∀ᵐ x ∂(volume : Measure Space), P j [] t x = A j s x*H j [] t x := by
      rw [hp j,hs']
      exact scalarCoefficientL2_ae (hMA j s) (H j [] t)
    have hS' (i : Fin 3) : ∀ᵐ x ∂(volume : Measure Space), S i [] t x = B i s x*(Q i [] t x+U i [] t x) := by
      rw [hs i,hs',hQUt i]
      filter_upwards [scalarCoefficientL2_ae (hMB i s) (Q i [] t+U i [] t),
        Lp.coeFn_add (Q i [] t) (U i [] t)] with x hx hSum
      rw [hx,show (Q i [] t+U i [] t) x = Q i [] t x+U i [] t x from hSum]
    apply Lp.ext
    filter_upwards [hrt,hf,hz,ae_all_iff.mpr hq,ae_all_iff.mpr hu,ae_all_iff.mpr hP',ae_all_iff.mpr hS',
      Lp.coeFn_fun_finsetSum univ (fun j => P j [] t),Lp.coeFn_fun_finsetSum univ (fun i => S i [] t),
      Lp.coeFn_add (F [] t) (∑ j,P j [] t),Lp.coeFn_add (F [] t+∑ j,P j [] t) (∑ i,S i [] t)]
      with x hx hFx hZx hQx hUx hPx hSx hLx hDx h₃ h₄
    rw [show (F [] t+∑ j,P j [] t+∑ i,S i [] t) x = (F [] t+∑ j,P j [] t) x+(∑ i,S i [] t) x from h₄,
      show (F [] t+∑ j,P j [] t) x = F [] t x+(∑ j,P j [] t) x from h₃,
      show (∑ j,P j [] t) x = ∑ j,P j [] t x from hLx,
      show (∑ i,S i [] t) x = ∑ i,S i [] t x from hDx,hx,hFx]
    simp only [hPx,hSx,Fintype.sum_sum_type,Fintype.sum_bool,A,H,B,hQx,hUx,hZx,hFx,s,
      PiLp.inner_apply,Real.inner_apply]
    push_cast
    simp only [Finset.mul_sum,Finset.sum_add_distrib,mul_add,mul_assoc,neg_mul,Finset.sum_neg_distrib]
    ring
  · intro w hw
    let l := w.map axis
    let K := ((2:ℝ)^w.length*(3:ℝ)^(w.length+1))*(C*M)
    have hNL : ‖L l‖ ≤ 5*K := by
      refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hPN j w hw)).trans_eq ?_
      simp only [sum_const,card_univ,Fintype.card_sum,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul]
      rfl
    have hND : ‖D l‖ ≤ 3*K := by
      refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hSN i w hw)).trans_eq ?_
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      rfl
    change ‖F l+L l+D l‖ ≤ _
    exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl hNL)) hND)).trans_eq
      (by dsimp only [K]; ring)

set_option maxHeartbeats 30000000 in
theorem exists_fixed_weightedMaterialMass_timeJets {T C M : ℝ} (hT : 0 < T) (n : ℕ)
    (a R : ℝ) (c γ f : SpaceTime → ℝ) (v u q : SpaceTime → Space) (z : SpaceTime → ℝ) (r : TimeL2 T L²c) :
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    let g (x : Space) := conjugatingLogGradient a R x
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), r t x =
      (((c (t,x))⁻¹*conjugatingWeight a R x*f (t,x)-⟪g x,u (t,x)⟫-
        ⟪g x,q (t,x)⟫-((c (t,x))⁻¹)*⟪spatialGradient c (t,x),q (t,x)⟫+
        (⟪v (t,x),g x⟫+γ (t,x))*z (t,x)):ℝ)) →
    ∀ (F Z : List Space → TimeL2 T L²c) (Q U : Fin 3 → List Space → TimeL2 T L²c),
    HasTimeL2SpatialWeakDerivativesTo n F → HasTimeL2SpatialWeakDerivativesTo n Z →
    (∀ i, HasTimeL2SpatialWeakDerivativesTo n (Q i)) → (∀ i, HasTimeL2SpatialWeakDerivativesTo n (U i)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), F [] t x = (conjugatingWeight a R x*f (t,x):ℝ)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), Z [] t x = (z (t,x):ℂ)) →
    (∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), Q i [] t x = (q (t,x) i:ℂ)) →
    (∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), U i [] t x = (u (t,x) i:ℂ)) →
    let A (j : Fin 3 ⊕ Bool) (t : I) (x : Space) : ℂ :=
      match j with
      | .inl i => (-((c (t,x))⁻¹)*(spatialGradient c (t,x) i):ℝ)
      | .inr false => ((c (t,x))⁻¹-1:ℝ)
      | .inr true => (⟪v (t,x),g x⟫+γ (t,x):ℝ)
    let H (j : Fin 3 ⊕ Bool) : List Space → TimeL2 T L²c :=
      match j with
      | .inl i => Q i
      | .inr false => F
      | .inr true => Z
    let B (i : Fin 3) (_ : I) (x : Space) : ℂ := (-(g x i):ℝ)
    (∀ j t, ContDiff ℝ ∞ (A j t)) → (∀ i t, ContDiff ℝ ∞ (B i t)) →
    (∀ j, HasContinuousBoundedSpatialDerivativesTo n (A j)) → (∀ i, HasContinuousBoundedSpatialDerivativesTo n (B i)) →
    (∀ j t, MemLp (A j t) ⊤ (volume : Measure Space)) → (∀ i t, MemLp (B i t) ⊤ (volume : Measure Space)) →
    0 ≤ C → 0 ≤ M →
    (∀ j (w : List (Fin 3)), w.length ≤ n → ∀ t x, ‖orderedDerivative (w.map axis) (A j t) x‖ ≤ C) →
    (∀ i (w : List (Fin 3)), w.length ≤ n → ∀ t x, ‖orderedDerivative (w.map axis) (B i t) x‖ ≤ C) →
    (∀ j (w : List (Fin 3)), w.length ≤ n → ‖H j (w.map axis)‖ ≤ M) →
    (∀ i (w : List (Fin 3)), w.length ≤ n → ‖(Q i+U i) (w.map axis)‖ ≤ M) →
    ∃ V : List Space → TimeL2 T L²c,
      V [] = r ∧ HasTimeL2SpatialWeakDerivativesTo n V ∧
      ∀ w : List (Fin 3), w.length ≤ n → ‖V (w.map axis)‖ ≤
        ‖F (w.map axis)‖+8*((2:ℝ)^w.length*(3:ℝ)^(w.length+1))*(C*M) := by
  exact exists_fixed_weightedMaterialMass_timeJets_of_spatialGradient hT n a R c γ f v u q z (spatialGradient c) r

end ChaplyginBlowup.Acoustic
