import ChaplyginBlowup.CorrectedMaterialMatrixTame
import ChaplyginBlowup.CorrectedMaterialMatrixAction

/-! First inequality for Dz on page 30. The input velocity, both sources, and
the weak physical material derivative are kept fixed throughout the estimate. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

set_option maxHeartbeats 4900000 in
theorem exists_correctedVelocity_material_sobolev_bound (b a₀ : ℕ) (hb : 5 ≤ b) :
    ∃ d : ℕ, ∀ {T P a R : ℝ}, 0 < T → 2 ≤ P → |a| ≤ 2 → 1 ≤ R → ∀ m : ℕ, b ≤ m →
    ∀ (v : SpaceTime → Space) (c : SpaceTime → ℝ),
    let I := Icc (0:ℝ) T
    let ρ (y : SpaceTime) := (c y)⁻¹
    let γ := relativeMassResidual ρ v
    (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) →
    ∀ (U : List Space → Trace T EnergySpace) (G : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (max (m+2) (b+4)) (fun l => U l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (max (m+1) (b+3)) (fun l => G l t)) →
    (∀ t, ∀ᵐ x ∂(volume : Measure Space), U [] t x = energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, ∀ᵐ x ∂(volume : Measure Space), G [] t x = γ (t,x)) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    let B (j : ℕ) := weightedInverseBackgroundSobolevNorm j U G E
    (3:ℝ)^(b+2)*B (b+2) ≤ P^a₀ →
    ∀ (Q : MassSlabL2 T ρ →L[ℝ] MassSlabL2 T ρ), IsSliceSolenoidalProjection ρ Q →
    ∀ (hA : MemLp (velocityJacobian v) ∞ (slabMassMeasure T ρ))
      (hw : MemLp (fun y => ⟪v y,conjugatingLogGradient a R y.2⟫ • (1:Space →L[ℝ] Space)) ∞ (slabMassMeasure T ρ))
      (hg : MemLp (fun y => γ y / 2) ∞ (slabMassMeasure T ρ)),
    let μ := slabMassMeasure T ρ
    let A := operatorFieldOnL2 μ (hA.toLp _)
    let W := operatorFieldOnL2 μ (hw.toLp _)
    let S : ℝ →L[ℝ] Space →L[ℝ] Space := lsmul ℝ ℝ
    let J := operatorFieldOnL2 μ ((S.comp_memLp' hg).toLp _)
    ∃ N : MassSlabL2 T ρ →L[ℝ] TimeL2 T SpatialL2,
      (∀ f : MassSlabL2 T ρ, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), N f t x = f (t,x)) ∧
      (∀ g : MassSlabL2 T ρ, IsPhysicalSlabProjection ρ false (N g) (N (Q g))) ∧
      ∀ (g₀ g₁ u : MassSlabL2 T ρ),
        let z := u-Q g₁
        let r := (A-J-J) z
        let F := Q (g₀-A.adjoint (g₁-Q g₁)-(A-W) (z+Q g₁))+(r-Q r)
        ∀ (V₀ V₁ Z : List Space → spaceFirstL2 T),
        V₀ [] = slabSpatialSlices T (N g₀) → V₁ [] = slabSpatialSlices T (N g₁) → Z [] = slabSpatialSlices T (N z) →
        HasSpatialWeakDerivativesTo m V₀ → HasSpatialWeakDerivativesTo m V₁ → HasSpatialWeakDerivativesTo m Z →
        let f (k : ℕ) := labelTimeSobolevNorm V₀ k+labelTimeSobolevNorm Z k+labelTimeSobolevNorm V₁ k
        HasSlabSobolevBounds b m (N F) (P^d*f b)
            (P^(d*(m+1))*Real.exp (66*((m:ℝ)+1)^3*Real.log ((m:ℝ)+2))*(f m+B m*f b)) := by
  obtain ⟨d₁,hQb⟩ := exists_massProjection_slab_of_sound_background b a₀ (by omega)
  obtain ⟨d₂,hMb⟩ := exists_correctedMaterial_matrix_tame_bound b a₀ hb
  let e := d₁+d₂+b+3
  refine ⟨6*e,?_⟩
  intro T P a R hT hP ha hR m hbm v c I ρ γ hRange U G E hU hG hU₀ hG₀ hv hc hγ B hLow Q hQ hA hw hg μ A W S J
  let K := P^e
  let x := ((m:ℝ)+1)^3*Real.log ((m:ℝ)+2)
  let w := P^(e*(m+1))*Real.exp (11*x)
  have hP₀ := zero_lt_two.trans_le hP
  have hP₁ := one_le_two.trans hP
  have hx : 0 ≤ x := mul_nonneg (by positivity) (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) m]))
  have hExp : 1 ≤ Real.exp (11*x) := Real.one_le_exp (by positivity)
  have hCpos (t : I) (x : Space) := (inv_pos.mpr hP₀).trans_le (hRange t x).1
  have hρ (t : I) : Continuous (fun x => ρ (t,x)) := ((hc t).inv fun x => (hCpos t x).ne').continuous
  have hρRange (t : I) (x : Space) : P⁻¹ ≤ ρ (t,x) ∧ ρ (t,x) ≤ P := by
    refine ⟨(inv_le_inv₀ hP₀ (hCpos t x)).mpr (hRange t x).2,?_⟩
    simpa only [ρ,inv_inv] using (inv_le_inv₀ (hCpos t x) (inv_pos.mpr hP₀)).mpr (hRange t x).1
  have hd (i : ℕ) (hi : i+1 ≤ e) :
      2*P^(i*(m+1)) ≤ P^(e*(m+1)) := by
    calc
      _ ≤ P^(i*(m+1))*P := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hP (by positivity)
      _ = P^(i*(m+1)+1) := (pow_succ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hP₁ ((by nlinarith : i*(m+1)+1 ≤ (i+1)*(m+1)).trans (Nat.mul_le_mul_right _ hi))
  have hK : 1 ≤ K := one_le_pow₀ hP₁
  have hKW : K ≤ w := (pow_le_pow_right₀ hP₁ (Nat.le_mul_of_pos_right _ (Nat.succ_pos m))).trans
    (le_mul_of_one_le_right (by positivity) hExp)
  have hB : 0 ≤ B m := by
    dsimp only [B,weightedInverseBackgroundSobolevNorm]
    positivity
  have hQL := pow_le_pow_right₀ hP₁ (by dsimp only [e]; omega : d₁ ≤ e)
  have hML := pow_le_pow_right₀ hP₁ (by dsimp only [e]; omega : d₂ ≤ e)
  have hQH : P^(d₁*(m+1))*Real.exp (11*((m:ℝ)+1)^3*Real.log ((m:ℝ)+2)) ≤ w/2 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    calc
      _ = (2*P^(d₁*(m+1)))*Real.exp (11*x) := by dsimp only [x]; ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_right (hd d₁ (by dsimp only [e]; omega)) (Real.exp_pos _).le
  have hMH : P^d₂*(correctedMatrixOrder m)^2 ≤ w/2 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    have hp := pow_le_pow_right₀ hP₁ (Nat.le_mul_of_pos_right d₂ (Nat.succ_pos m))
    have he : (correctedMatrixOrder m)^2 ≤ Real.exp (11*x) := by
      rw [correctedMatrixOrder_eq_exp,← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      change (2:ℝ)*x ≤ 11*x
      linarith
    calc
      _ = (2*P^d₂)*(correctedMatrixOrder m)^2 := by ring
      _ ≤ _ := mul_le_mul ((mul_le_mul_of_nonneg_left hp zero_le_two).trans
        (hd d₂ (by dsimp only [e]; omega))) he (sq_nonneg _) (by positivity)
  obtain ⟨N,hN,hProj⟩ := exists_massSlab_projection_readout (inv_pos.mpr hP₀)
    (fun t ht => ⟨hρ ⟨t,Ioo_subset_Icc_self ht⟩,hρRange ⟨t,Ioo_subset_Icc_self ht⟩⟩) Q hQ
  have hLo : ∀ᵐ y ∂slabVolume T, P⁻¹ ≤ ρ y :=
    (ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ :
      MeasurableSet (Ioo 0 T ×ˢ (univ : Set Space)))).mono (fun y hy => (hρRange ⟨y.1,Ioo_subset_Icc_self hy.1⟩ y.2).1)
  have hAC := Measure.absolutelyContinuous_of_le_smul (slabVolume_le_massMeasure (inv_pos.mpr hP₀) hLo)
  have hActs := correctedMaterial_matrix_action_ae a R v hAC N hN hA hw hg
  have hPest := hQb hT hP m hbm c γ v hRange U G E hU hG hU₀ hG₀ hv hc hγ hLow
  have hMest := hMb hP ha hR m hbm v c γ U G E hU hG hU₀ hG₀ hv hc hγ hLow
  have pStep (g : MassSlabL2 T ρ) {l h : ℝ} (hg : HasSlabSobolevBounds b m (N g) l h) (k : Bool) :
      HasSlabSobolevBounds b m (if k then N (g-Q g) else N (Q g)) (K*l) ((w/2)*(h+B m*l)) := by
    obtain ⟨V,hV₀,hV,hl,hh⟩ := hg
    have hP' : IsPhysicalSlabProjection ρ k ((slabSpatialSlices T).symm (V [])) (if k then N (g-Q g) else N (Q g)) := by
      rw [hV₀,LinearIsometryEquiv.symm_apply_apply]
      cases k with
      | false => exact (hProj g).1
      | true => exact (hProj g).2
    obtain ⟨W',hW₀,hW,hL,hH⟩ := hPest V hV _ k hP'
    have hn := labelTimeSobolevNorm_nonneg V b
    have hm := labelTimeSobolevNorm_nonneg V m
    exact ⟨W',hW₀,hW,hL.trans (mul_le_mul hQL hl hn (by positivity : 0 ≤ P^e)),
      hH.trans (mul_le_mul hQH (add_le_add hh (mul_le_mul_of_nonneg_left hl hB))
        (add_nonneg hm (mul_nonneg hB hn)) (by dsimp only [w]; positivity))⟩
  have mStep (g : MassSlabL2 T ρ) {l h : ℝ} (hZ : HasSlabSobolevBounds b m (N g) l h) (k : CorrectedVelocityMatrix) :
      let M := match k with
        | .transposeJacobian => A.adjoint
        | .weightDrift => A-W
        | .massResidual => A-J-J
      HasSlabSobolevBounds b m (N (M g)) (K*l) ((w/2)*(h+B m*l)) := by
    intro M
    have h := hMest k (N g) (N (M g)) hZ (hActs g k)
    obtain ⟨V,_,_,hl,hh⟩ := hZ
    have hl' := (labelTimeSobolevNorm_nonneg V b).trans hl
    have hh' := (labelTimeSobolevNorm_nonneg V m).trans hh
    exact h.mono (mul_le_mul_of_nonneg_right hML hl') (mul_le_mul_of_nonneg_right hMH (add_nonneg hh' (mul_nonneg hB hl')))
  refine ⟨N,hN,(fun g => (hProj g).1),?_⟩
  intro g₀ g₁ u z r F V₀ V₁ Z he₀ he₁ heZ hV₀ hV₁ hZ f
  have hf (k : ℕ) : 0 ≤ f k := add_nonneg (add_nonneg (labelTimeSobolevNorm_nonneg _ _)
    (labelTimeSobolevNorm_nonneg _ _)) (labelTimeSobolevNorm_nonneg _ _)
  have hSum (k : ℕ) : labelTimeSobolevNorm V₀ k ≤ f k ∧ labelTimeSobolevNorm Z k ≤ f k ∧ labelTimeSobolevNorm V₁ k ≤ f k := by
    dsimp only [f]
    have h₀ := labelTimeSobolevNorm_nonneg V₀ k
    have h₁ := labelTimeSobolevNorm_nonneg V₁ k
    have hz := labelTimeSobolevNorm_nonneg Z k
    exact ⟨by linarith,by linarith,by linarith⟩
  have h2l : 2*(2:ℝ)^b ≤ K := by
    rw [mul_comm,← pow_succ]
    exact (pow_le_pow_left₀ zero_le_two hP _).trans (pow_le_pow_right₀ hP₁ (by dsimp only [e]; omega))
  have h2h : 2*(2:ℝ)^m ≤ w := by
    rw [mul_comm,← pow_succ]
    have he : 1 ≤ e := by dsimp only [e]; omega
    exact ((pow_le_pow_left₀ zero_le_two hP _).trans (pow_le_pow_right₀ hP₁
      (Nat.le_mul_of_pos_left _ he))).trans (le_mul_of_one_le_right (by positivity) hExp)
  have h := correctedMaterial_combine_slab_bounds N Q A.adjoint (A-W) (A-J-J)
    (hf b) (hf m) hB hK hKW h2l h2h (fun g _ _ h => ⟨pStep g h false,pStep g h true⟩)
    (fun g _ _ h M hM => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hM
      rcases hM with rfl|rfl|rfl
      · exact mStep g h .transposeJacobian
      · exact mStep g h .weightDrift
      · exact mStep g h .massResidual)
    g₀ g₁ z ⟨V₀,he₀,hV₀,(hSum b).1,(hSum m).1⟩
    ⟨V₁,he₁,hV₁,(hSum b).2.2,(hSum m).2.2⟩ ⟨Z,heZ,hZ,(hSum b).2.1,(hSum m).2.1⟩
  apply h.mono
  · dsimp only [K]
    rw [← pow_mul,Nat.mul_comm e 6]
  · have heq : w^6 = P^((6*e)*(m+1))*Real.exp (66*((m:ℝ)+1)^3*Real.log ((m:ℝ)+2)) := by
      dsimp only [w,x]
      rw [mul_pow,← pow_mul,← Real.exp_nat_mul]
      congr 2 <;> ring
    rw [heq]

end ChaplyginBlowup.Acoustic
