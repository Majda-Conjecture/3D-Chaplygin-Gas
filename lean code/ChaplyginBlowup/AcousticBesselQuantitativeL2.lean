import ChaplyginBlowup.AcousticBesselRemainderL2

/-! Plancherel and the actual distributional Bessel formulas give the
base-order norms needed when the weighted Jacobi source is differentiated. -/

noncomputable section

open MeasureTheory ContinuousLinearMap FourierTransform
open scoped ENNReal FourierTransform

namespace ChaplyginBlowup.Sobolev

theorem norm_le_of_weightedTransform {s : ℝ} (hs : 0 ≤ s) {f g : SpatialL2}
    (h : IsWeightedTransform s f g) : ‖f‖ ≤ ‖g‖ := by
  rw [← Lp.norm_fourier_eq f]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [h] with ξ hξ
  have hw : 1 ≤ weight s ξ := Real.one_le_rpow
    (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
  rw [hξ,norm_smul,Real.norm_of_nonneg (zero_le_one.trans hw)]
  exact le_mul_of_one_le_left (norm_nonneg _) hw

theorem norm_besselL2_le : ‖besselL2‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro f
  have hf : IsWeightedTransform 0 f (𝓕 f) :=
    Filter.Eventually.of_forall fun ξ => by simp [weight]
  have h := norm_le_of_weightedTransform (by norm_num : 0 ≤ (0:ℝ)+2) (besselL2_gain hf)
  simpa only [Lp.norm_fourier_eq,one_mul] using h

theorem norm_besselGradientL2_le (i : Fin 3) : ‖besselGradientL2 i‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro f
  have hf : IsWeightedTransform 0 f (𝓕 f) :=
    Filter.Eventually.of_forall fun ξ => by simp [weight]
  obtain ⟨g,hg,hNorm⟩ := besselGradientL2_gain i hf
  have h := (norm_le_of_weightedTransform (by norm_num : 0 ≤ (0:ℝ)+1) hg).trans hNorm
  simpa only [Lp.norm_fourier_eq,one_mul] using h

private theorem norm_scalarCoefficientL2_le {a : Space → ℂ}
    (ha : MemLp a ⊤ (volume : Measure Space)) {K : ℝ} (hK : 0 ≤ K)
    (hB : ∀ᵐ x ∂(volume : Measure Space), ‖a x‖ ≤ K) (u : SpatialL2) :
    ‖scalarCoefficientL2 ha u‖ ≤ K*‖u‖ := by
  have h : ‖scalarCoefficientL2 ha u‖ ≤ ‖K • u‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [scalarCoefficientL2_ae ha u,Lp.coeFn_smul K u,hB] with x hx hu hAx
    change (K • u) x = K • u x at hu
    rw [hx,hu,norm_mul,norm_smul,Real.norm_of_nonneg hK]
    exact mul_le_mul_of_nonneg_right hAx (norm_nonneg _)
  simpa only [norm_smul,Real.norm_of_nonneg hK] using h

private theorem norm_besselAdvectionProductL2_le (v : Fin 3 → Space → ℂ)
    (hv : ∀ j, boundedSobolevCoefficient 3 (v j)) (l : List (Fin 3)) (hl : l.length ≤ 3)
    {K M : ℝ} (hK : 0 ≤ K)
    (hCoef : ∀ j, ∀ᵐ x ∂(volume : Measure Space), ‖spatialCoefficientJet l (v j) x‖ ≤ K)
    (u : Fin 3 → SpatialL2) (hU : ∀ j, ‖u j‖ ≤ M) :
    ‖besselAdvectionProductL2 v hv l hl u‖ ≤ 3*K*M := by
  let A (j : Fin 3) := scalarCoefficientL2 (hv j l hl).2 (u j)
  change ‖∑ j,A j‖ ≤ _
  calc
    _ ≤ ∑ j,‖A j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin 3,K*M := Finset.sum_le_sum fun j _ =>
      (norm_scalarCoefficientL2_le (hv j l hl).2 hK (hCoef j) (u j)).trans
        (mul_le_mul_of_nonneg_left (hU j) hK)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      ring

set_option maxHeartbeats 9800000 in
theorem norm_gradientBesselRemainderL2_le (v : Fin 3 → Space → ℂ)
    (hv : ∀ j, boundedSobolevCoefficient 3 (v j)) {K : ℝ} (hK : 0 ≤ K)
    (hB : ∀ l : List (Fin 3), 1 ≤ l.length → l.length ≤ 2 → ∀ j,
      ∀ᵐ x ∂(volume : Measure Space), ‖spatialCoefficientJet l (v j) x‖ ≤ K)
    (z r : SpatialL2) (q : Fin 3 → SpatialL2) (d : Fin 3) :
    ‖gradientBesselRemainderL2 v hv z r q d‖ ≤ ‖q d‖+‖r‖+30*K*‖z‖ := by
  let A := besselAdvectionProductL2 v hv
  let H (i : Fin 3) := (2:ℂ) • A [i] (by simp) (fun j => besselHessianL2 j i z) +
    A [i,i] (by simp) (fun j => besselGradientL2 j z)
  have hGrad (j : Fin 3) (y : SpatialL2) : ‖besselGradientL2 j y‖ ≤ ‖y‖ := by
    simpa only [one_mul] using (besselGradientL2 j).le_of_opNorm_le (norm_besselGradientL2_le j) y
  have hHess (i j : Fin 3) : ‖besselHessianL2 i j z‖ ≤ ‖z‖ := by
    simpa only [one_mul] using (besselHessianL2 i j).le_of_opNorm_le (norm_besselHessianL2_le i j) z
  have hOne : ‖besselL2 (q d)‖ ≤ ‖q d‖ := by
    simpa only [one_mul] using besselL2.le_of_opNorm_le norm_besselL2_le (q d)
  have hA (l : List (Fin 3)) (hl : 1 ≤ l.length) (hl' : l.length ≤ 2) (u : Fin 3 → SpatialL2)
      (hu : ∀ j, ‖u j‖ ≤ ‖z‖) : ‖A l (hl'.trans (by decide)) u‖ ≤ 3*K*‖z‖ :=
    norm_besselAdvectionProductL2_le v hv l _ hK (hB l hl hl') u hu
  have hH (i : Fin 3) : ‖H i‖ ≤ 9*K*‖z‖ := by
    unfold H
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Complex.norm_ofNat]
    have h₁ := hA [i] (by simp) (by simp) (fun j => besselHessianL2 j i z) (fun j => hHess j i)
    have h₂ := hA [i,i] (by simp) (by simp) (fun j => besselGradientL2 j z) (fun j => hGrad j z)
    nlinarith only [h₁,h₂]
  have hSum : ‖∑ i, H i‖ ≤ 27*K*‖z‖ := by
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hH i)).trans_eq ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    ring
  change ‖besselL2 (q d)-A [d] (by simp) (fun j => besselGradientL2 j z)+
    besselGradientL2 d (r-∑ i, H i)‖ ≤ _
  refine (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) ((hGrad d _).trans (norm_sub_le _ _))) |>.trans ?_
  have hFirst := hA [d] (by simp) (by simp) (fun j => besselGradientL2 j z) (fun j => hGrad j z)
  nlinarith only [hOne,hFirst,hSum]

set_option maxHeartbeats 12400000 in
theorem norm_divergenceBesselRemainderL2_le (v : Fin 3 → Space → ℂ)
    (hv : ∀ j, boundedSobolevCoefficient 3 (v j)) {K : ℝ} (hK : 0 ≤ K)
    (hB : ∀ l : List (Fin 3), 1 ≤ l.length → l.length ≤ 3 → ∀ j,
      ∀ᵐ x ∂(volume : Measure Space), ‖spatialCoefficientJet l (v j) x‖ ≤ K)
    (y : SpatialL2) (q H : Fin 3 → SpatialL2) :
    ‖divergenceBesselRemainderL2 v hv y q H‖ ≤ ‖y‖+60*K*(∑ i, ‖q i‖)+∑ i, ‖H i‖ := by
  let A := besselAdvectionProductL2 v hv
  let Q₁ (k j : Fin 3) := besselGradientL2 j (q k)
  let Q₂ (i k j : Fin 3) := besselHessianL2 j i (q k)
  let L (i k : Fin 3) :=
    (2:ℂ) • (besselGradientL2 k (A [i] (by simp) (Q₂ i k)) -
      besselL2 (A [i,k] (by simp) (Q₂ i k))) +
    (besselGradientL2 k (A [i,i] (by simp) (Q₁ k)) -
      besselL2 (A [i,i,k] (by simp) (Q₁ k)))
  let N (i j : Fin 3) :=
    besselGradientL2 j (scalarCoefficientL2 (hv j [i] (by simp)).2 (q i)) -
      besselL2 (scalarCoefficientL2 (hv j [i,j] (by simp)).2 (q i))
  have hGrad (j : Fin 3) (z : SpatialL2) : ‖besselGradientL2 j z‖ ≤ ‖z‖ := by
    simpa only [one_mul] using (besselGradientL2 j).le_of_opNorm_le (norm_besselGradientL2_le j) z
  have hHess (i j : Fin 3) (z : SpatialL2) : ‖besselHessianL2 i j z‖ ≤ ‖z‖ := by
    simpa only [one_mul] using (besselHessianL2 i j).le_of_opNorm_le (norm_besselHessianL2_le i j) z
  have hVal (z : SpatialL2) : ‖besselL2 z‖ ≤ ‖z‖ := by
    simpa only [one_mul] using besselL2.le_of_opNorm_le norm_besselL2_le z
  have hPair (k : Fin 3) (l m : List (Fin 3)) (hl : 1 ≤ l.length) (hm : 1 ≤ m.length)
      (hl' : l.length ≤ 3) (hm' : m.length ≤ 3) (u : Fin 3 → SpatialL2)
      (hU : ∀ j, ‖u j‖ ≤ ‖q k‖) :
      ‖besselGradientL2 k (A l hl' u)-besselL2 (A m hm' u)‖ ≤ 6*K*‖q k‖ := by
    have hlBd := norm_besselAdvectionProductL2_le v hv l hl' hK (hB l hl hl') u hU
    have hmBd := norm_besselAdvectionProductL2_le v hv m hm' hK (hB m hm hm') u hU
    refine (norm_sub_le _ _).trans
      (add_le_add ((hGrad k (A l hl' u)).trans hlBd) ((hVal (A m hm' u)).trans hmBd)) |>.trans_eq ?_
    ring
  have hL (i k : Fin 3) : ‖L i k‖ ≤ 18*K*‖q k‖ := by
    unfold L
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Complex.norm_ofNat]
    have h₁ := hPair k [i] [i,k] (by simp) (by simp) (by simp) (by simp)
      (Q₂ i k) (fun j => hHess j i (q k))
    have h₂ := hPair k [i,i] [i,i,k] (by simp) (by simp) (by simp) (by simp)
      (Q₁ k) (fun j => hGrad j (q k))
    nlinarith only [h₁,h₂]
  have hN (i j : Fin 3) : ‖N i j‖ ≤ 2*K*‖q i‖ := by
    let S := scalarCoefficientL2 (hv j [i] (by simp)).2 (q i)
    let D := scalarCoefficientL2 (hv j [i,j] (by simp)).2 (q i)
    have hS : ‖S‖ ≤ K*‖q i‖ :=
      norm_scalarCoefficientL2_le (hv j [i] (by simp)).2 hK (hB [i] (by simp) (by simp) j) (q i)
    have hD : ‖D‖ ≤ K*‖q i‖ :=
      norm_scalarCoefficientL2_le (hv j [i,j] (by simp)).2 hK (hB [i,j] (by simp) (by simp) j) (q i)
    change ‖besselGradientL2 j S-besselL2 D‖ ≤ _
    refine (norm_sub_le _ _).trans (add_le_add ((hGrad j S).trans hS) ((hVal D).trans hD)) |>.trans_eq ?_
    ring
  have hLsum : ‖∑ i, ∑ k, L i k‖ ≤ 54*K*(∑ k, ‖q k‖) := by
    calc
      _ ≤ ∑ i : Fin 3, ∑ k : Fin 3, 18*K*‖q k‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hL i k))
      _ = _ := by
        simp only [← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
        ring
  have hNsum : ‖∑ i, ∑ j, N i j‖ ≤ 6*K*(∑ i, ‖q i‖) := by
    calc
      _ ≤ ∑ i : Fin 3, ∑ _j : Fin 3, 2*K*‖q i‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hN i j))
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
          mul_assoc,← Finset.mul_sum]
        ring
  have hH : ‖∑ i, besselGradientL2 i (H i)‖ ≤ ∑ i, ‖H i‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hGrad i (H i))
  change ‖besselL2 y-(∑ i, ∑ k, L i k)-(∑ i, ∑ j, N i j)+∑ i, besselGradientL2 i (H i)‖ ≤ _
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add (hVal y) hLsum)) hNsum)) hH) |>.trans_eq ?_
  ring

set_option maxHeartbeats 12500000 in
theorem norm_weightedJacobiRegularSourceL2_le (v : Fin 3 → Space → ℂ)
    (hv : ∀ j, boundedSobolevCoefficient 3 (v j)) {K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hB : ∀ l : List (Fin 3), 1 ≤ l.length → l.length ≤ 3 → ∀ j,
      ∀ᵐ x ∂(volume : Measure Space), ‖spatialCoefficientJet l (v j) x‖ ≤ K)
    {C DC : Fin 3 → Fin 3 → Space → ℂ} {g Dg : Fin 3 → Space → ℂ}
    (hC : ∀ i j, boundedSobolevCoefficient 0 (C i j))
    (hDC : ∀ i j, boundedSobolevCoefficient 0 (DC i j))
    (hg : ∀ i, boundedSobolevCoefficient 0 (g i))
    (hDg : ∀ i, boundedSobolevCoefficient 0 (Dg i))
    (z r y : SpatialL2) (q F H : Fin 3 → SpatialL2) (i : Fin 3)
    (hCb : ∀ j, ∀ᵐ x ∂(volume : Measure Space), ‖C i j x‖ ≤ L ∧ ‖DC i j x‖ ≤ L)
    (hgb : ∀ᵐ x ∂(volume : Measure Space), ‖g i x‖ ≤ L ∧ ‖Dg i x‖ ≤ L) :
    ‖weightedJacobiRegularSourceL2 v hv hC hDC hg hDg z r y q F H i‖ ≤
      ‖F i‖+L*((3+90*K)*‖z‖+3*‖r‖+‖y‖+(2+60*K)*(∑ j, ‖q j‖)+∑ j, ‖H j‖) := by
  let B (j : Fin 3) := scalarCoefficientL2 (hDC i j [] (by decide)).2 (besselGradientL2 j z) +
    scalarCoefficientL2 (hC i j [] (by decide)).2 (gradientBesselRemainderL2 v hv z r q j)
  let E := scalarCoefficientL2 (hDg i [] (by decide)).2 (besselDivergenceL2 q) +
    scalarCoefficientL2 (hg i [] (by decide)).2 (divergenceBesselRemainderL2 v hv y q H)
  have hGrad (j : Fin 3) (u : SpatialL2) : ‖besselGradientL2 j u‖ ≤ ‖u‖ := by
    simpa only [one_mul] using (besselGradientL2 j).le_of_opNorm_le (norm_besselGradientL2_le j) u
  have hPart (j : Fin 3) : ‖B j‖ ≤ L*((1+30*K)*‖z‖+‖r‖+‖q j‖) := by
    have h₁ := norm_scalarCoefficientL2_le (hDC i j [] (by decide)).2 hL
      ((hCb j).mono fun _ hx => hx.2) (besselGradientL2 j z)
    have h₂ := norm_scalarCoefficientL2_le (hC i j [] (by decide)).2 hL
      ((hCb j).mono fun _ hx => hx.1) (gradientBesselRemainderL2 v hv z r q j)
    have h₃ := norm_gradientBesselRemainderL2_le v hv hK
      (fun l h₁ h₂ => hB l h₁ (h₂.trans (by decide))) z r q j
    calc
      ‖B j‖ ≤ L*‖besselGradientL2 j z‖+L*‖gradientBesselRemainderL2 v hv z r q j‖ :=
        (norm_add_le _ _).trans (add_le_add h₁ h₂)
      _ ≤ L*‖z‖+L*(‖q j‖+‖r‖+30*K*‖z‖) :=
        add_le_add (mul_le_mul_of_nonneg_left (hGrad j z) hL) (mul_le_mul_of_nonneg_left h₃ hL)
      _ = _ := by ring
  have hSum : ‖∑ j, B j‖ ≤ L*((3+90*K)*‖z‖+3*‖r‖+∑ j, ‖q j‖) := by
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hPart j)).trans_eq ?_
    rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    simp only [nsmul_eq_mul,Nat.cast_ofNat]
    ring
  have hDiv : ‖besselDivergenceL2 q‖ ≤ ∑ j, ‖q j‖ := by
    unfold besselDivergenceL2
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hGrad j (q j))
  have hE : ‖E‖ ≤ L*(‖y‖+(1+60*K)*(∑ j, ‖q j‖)+∑ j, ‖H j‖) := by
    have h₁ := norm_scalarCoefficientL2_le (hDg i [] (by decide)).2 hL
      (hgb.mono fun _ hx => hx.2) (besselDivergenceL2 q)
    have h₂ := norm_scalarCoefficientL2_le (hg i [] (by decide)).2 hL
      (hgb.mono fun _ hx => hx.1) (divergenceBesselRemainderL2 v hv y q H)
    have h₃ := norm_divergenceBesselRemainderL2_le v hv hK hB y q H
    calc
      ‖E‖ ≤ L*‖besselDivergenceL2 q‖+L*‖divergenceBesselRemainderL2 v hv y q H‖ :=
        (norm_add_le _ _).trans (add_le_add h₁ h₂)
      _ ≤ L*(∑ j, ‖q j‖)+L*(‖y‖+60*K*(∑ j, ‖q j‖)+∑ j, ‖H j‖) :=
        add_le_add (mul_le_mul_of_nonneg_left hDiv hL) (mul_le_mul_of_nonneg_left h₃ hL)
      _ = _ := by ring
  change ‖F i-(∑ j, B j)-E‖ ≤ _
  refine ((norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add le_rfl hSum)) hE)).trans_eq ?_
  ring

end ChaplyginBlowup.Sobolev
