import ChaplyginBlowup.SoundProfileInductiveTransverseSource
import ChaplyginBlowup.SoundProfileTransverseActualSourceBudget
import ChaplyginBlowup.ProfileUniformLabelAngleCoefficients

/-! From the retained induction profiles to the actual pulled-back
transverse source, in the original label measures. -/

noncomputable section

open Set Finset MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight TimeSobolev

set_option maxHeartbeats 17000000 in
theorem exists_profile_transverseLabelSource_of_precedingProfiles :
    ∃ Cs Cv Cp : ℝ, 0 < Cs ∧ 0 < Cv ∧ 0 < Cp ∧
    ∀ {T ℓ w R α a r ρ D Δ J Peak θ : ℝ} (_ : 0 < T) {n : ℕ} (_ : 1 ≤ n) (N : ℕ)
      (X Y v b : SpaceTime → Space) (c : SpaceTime → ℝ) (ell σ : SpaceTime × ℝ → ℝ)
      (M : ℕ → SpaceTime → SoundState) (U : ℕ → SoundProfile) (g : Trace T ℝ)
      (Hv Hb Hc Hi : ℕ → ℝ) (Hm Hu : ℕ → ℕ → ℝ),
      0 ≤ w → 0 < R → 0 ≤ a → 1 ≤ r → 1 ≤ ρ → 0 ≤ D → 0 ≤ Peak → 0 < θ → θ ≤ 1 →
      (∀ j, 0 ≤ Hv j ∧ 0 ≤ Hb j ∧ 0 ≤ Hc j ∧ 0 ≤ Hi j) →
      (∀ i j, 0 ≤ Hm i j ∧ 0 ≤ Hu i j) →
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      let Ω := S ×ˢ (univ : Set ℝ)
      let Λ := I ×ˢ (univ : Set (Space × ℝ))
      let d := transverseLabelAngleAxis
      let r₂ := 2*r
      let inv (z : SpaceTime) := (⟪b z,b z⟫:ℝ)⁻¹
      let V (i : ℕ) (z : SpaceTime × ℝ) := M i z.1+U i z
      let G := meanProfileIntegrandWithin S n b V
      let F (z : ℝ × (Space × ℝ)) := profileTransverseSpatialInput (2*Real.pi) v b c ell σ G
        ((z.1,X (z.1,z.2.1)),z.2.2)
      (∀ t, 0 < α*g t ∧ α*g t ≤ Peak) →
      ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ Y S → ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ b S →
      ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ ell Ω → (∀ z ∈ S, b z ≠ 0) →
      (∀ i ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (M i) S ∧ ContDiffOn ℝ ∞ (U i) Ω ∧
        ∀ z ∈ S, Function.Periodic (fun β => U i (z,β)) (2*Real.pi)) →
      (U n = fun z => (ell z • b z.1,σ z)) →
      ProfileTotalJetBound T v N 0 a r Hv → ProfileTotalJetBound T b N 0 a r Hb →
      ProfileTotalJetBound T c N 0 a r Hc → ProfileTotalJetBound T inv N 0 a r Hi →
      (∀ i ∈ Finset.Icc 1 n, ∀ (t : I) j, j ≤ N → ∀ m x,
        ‖orderedWordJet d (profileSlabTimeSlice T (profileSoundFibre (M i ∘ Prod.fst)) j t) x m‖ ≤
          Hm i j*weight (m+j) a r₂) →
      (∀ i ∈ Finset.Icc 1 n, ∀ (t : I) j, j ≤ N → ∀ m,
        let u := profileSlabTimeWordJet d (α*g t)⁻¹ (profileSoundFibre (U i)) j t m
        MemLp u 2 (profileCylinderMeasure w R) ∧ lpNorm u 2 (profileCylinderMeasure w R) ≤ Hu i j*weight (m+j) a r₂ ∧
        MemLp u ∞ (profileCylinderMeasure 0 R) ∧ lpNorm u ∞ (profileCylinderMeasure 0 R) ≤ Hu i j*weight (m+j) a r₂) →
      (∀ (t : I) y, HasDerivWithinAt (fun u => X (u,y)) (v (t,X (t,y))) I (t:ℝ)) →
      (∀ (t : I) y, Y (t,X (t,y)) = y) → (∀ (t : I) x, X (t,Y (t,x)) = x) →
      (∀ (t : I) x, ‖Y (t,x)-x‖ ≤ Δ) → (∀ (t : I) x, |(fderiv ℝ (fun y => Y (t,y)) x).det| ≤ J) →
      (∀ (t : I) (k : ℕ), 0 < k → ∀ y, ‖iteratedFDeriv ℝ k (fun x => X (t,x)) y‖ ≤ D*weight k a ρ) →
      let Hd (k : ℕ) := ∑ j ∈ range (k+1), 3*(Hi j*Hb (k-j))
      let He (k : ℕ) := ∑ j ∈ range (k+1), 3*Hd j*Hu n (k-j)
      let CV (i j : ℕ) := Hm i j+Peak*Hu i j
      let Ks (j : ℕ) := ∑ i ∈ range (j+1), 3*(2*Hv i*Hb (j-i))
      let Sskew (k : ℕ) := ∑ j ∈ range (k+1), 3*Ks j*He (k-j)
      let Sp (k : ℕ) := ∑ j ∈ range (k+1), 3*Hc j*Hu n (k-j)
      let slow (k : ℕ) (ij : ℕ × ℕ) := 18*(∑ j ∈ range (k+1), CV ij.2 j*Hu ij.1 (k-j)) +
         18*(∑ j ∈ range (k+1), Hm ij.1 j*Hu ij.2 (k-j))
      let phase (A : ℝ) (i j : ℕ) := ∑ l ∈ range (j+1), 3*(A*Hb l)*CV i (j-l)
      let angular (k : ℕ) (A : ℝ) (i l : ℕ) := ∑ j ∈ range (k+1), 3*phase A i j*Hu l (k-j)
      let So (k : ℕ) := (∑ ij ∈ profileLevelPairs 1 (n-1) n, slow k ij) +
        (∑ ij ∈ profileLevelPairs 2 (n-1) (n+1), angular k 2 ij.1 ij.2) + angular k 1 n 1
      let out (C : ℕ → ℝ) := ∑ k ∈ range (N+1),
        C k*r₂^(k+1)*Real.exp (Cs*(1+a)*(1+((k+1:ℕ):ℝ))^16*(θ⁻¹)^15)
      let Ctransport := ∑ j ∈ range (N+1), Hv j*r₂^j*Real.exp (Cv*(1+a)*(1+(j:ℝ))^16*(θ⁻¹)^15)
      let A₀ := a+θ*(1+a)
      let A' : ℕ → ℝ := Nat.rec A₀ (fun _ a => a+θ*(1+a))
      let r' : ℕ → ℝ := Nat.rec r₂ (fun _ s => 8*s)
      let cost (j : ℕ) := 4*r' j*Real.exp (Cp*(1+A' j)*2^16*(θ⁻¹)^15)
      let H' : ℕ → ℝ := Nat.rec (out Sskew+out Sp+2*out So)
        (fun j h => h*(1+(2:ℝ)^N*(3*Ctransport*cost j)))
      let rLabel := ∑ j ∈ range (N+1), 2*(ρ*((D+1)*(4*r' j)+2)*Real.exp (A' j))
      let H₂ := ((1+Δ/R)^(2*w)*J)^(1/(2:ℝ≥0∞)).toReal * ∑ j ∈ range (N+1), H' j
      let Htop := ∑ j ∈ range (N+1), H' j
      ContDiffOn ℝ ∞ F Λ ∧ 0 ≤ H₂ ∧ 0 ≤ Htop ∧ 0 ≤ rLabel ∧ 0 ≤ A' N ∧
      ∀ (t : I) j, j ≤ N → ∀ m,
        let u (x : transverseLabelAngleRegion ℓ) := profileSlabTimeWordJet d (α*g t)⁻¹ F j t m x.val
        MemLp u 2 (transverseWeightedLabelAngleMeasure ℓ w R) ∧
          lpNorm u 2 (transverseWeightedLabelAngleMeasure ℓ w R) ≤ H₂*weight m (A' N) rLabel ∧
        MemLp u ∞ (transverseLabelAngleMeasure ℓ) ∧ lpNorm u ∞ (transverseLabelAngleMeasure ℓ) ≤ Htop*weight m (A' N) rLabel := by
  obtain ⟨Cs,hCs,hComponents⟩ := exists_profile_transverseSourceComponents_of_precedingProfiles
  obtain ⟨Cv,hCv,hTransport⟩ := exists_profileTotalJetBound_uniformLabelAngle_le_weight (E := Space × ℝ)
  obtain ⟨Cp,hCp,hPull⟩ := exists_profile_transverseActualSource_uniformLabel_le_weight
  refine ⟨Cs,Cv,Cp,hCs,hCv,hCp,?_⟩
  intro T ℓ w R α a r ρ D Δ J Peak θ hT n hn N X Y v b c ell σ M U g Hv Hb Hc Hi Hm Hu
    hw hR ha hr hρ hD hPeak hθ hθ₁ hH hMU I S Ω Λ d r₂ inv V G F hg hX hY hv hb hc hell hNz hFamily
    hPol hvJ hbJ hcJ hiJ hMean hOsc hPath hYX hXY hDisp hDet hXJ Hd He CV Ks Sskew Sp slow phase angular So out
    Ctransport A₀ A' r' cost H' rLabel H₂ Htop
  have hσ : ContDiffOn ℝ ∞ σ Ω := by
    have h := (hFamily n (Finset.mem_Icc.mpr ⟨hn,le_rfl⟩)).2.1
    rw [hPol] at h
    exact h.snd
  have hA₀ : 0 ≤ A₀ := by dsimp only [A₀]; positivity
  have hAn (j : ℕ) : 0 ≤ A' j := by
    induction j with
    | zero => exact hA₀
    | succ j ih => change 0 ≤ A' j+θ*(1+A' j); positivity
  have hra : 1 ≤ r₂ := by dsimp only [r₂]; linarith only [hr]
  let L := -(inl ℝ Space ℝ)
  let B := L ∘ v
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun x => by
    change ‖-((x,0):Space × ℝ)‖ ≤ 1*‖x‖
    simp only [norm_neg,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg x),one_mul]
    exact le_rfl
  have hB : ContDiffOn ℝ ∞ B S := L.contDiff.comp_contDiffOn hv
  have hVcost (j : ℕ) : 0 ≤ Hv j := (hH j).1
  have hBJet : ProfileTotalJetBound T B N 0 a r Hv :=
    (hvJ.map hT L hv).mono_budget (zero_le_one.trans hr) (fun j _ => mul_le_of_le_one_left (hVcost j) hL)
  obtain ⟨hCt,hBcap⟩ := hTransport hT ha hr hθ hθ₁ Hv hVcost hB hBJet
  have hCt' : 0 ≤ Ctransport := by simpa only [Nat.add_zero] using hCt
  obtain ⟨hOscSmooth,hs,hp,ho,hSources⟩ := hComponents hT hn N v b c ell σ M U g Hv Hb Hc Hi Hm Hu
    ha hr hPeak hθ hθ₁ hH hMU hg hv hb hc hell hNz hFamily hPol hvJ hbJ hcJ hiJ hMean hOsc
  have hDX (t : I) (k : ℕ) (hk : 0 < k) (y : Space) :
      ‖iteratedFDeriv ℝ k (fun x => X (t,x)) y‖ ≤ D*weight k A₀ ρ := by
    refine (hXJ t k hk y).trans (mul_le_mul_of_nonneg_left ?_ hD)
    have he : a ≤ A₀ := le_add_of_nonneg_right (by positivity)
    unfold weight
    gcongr
  have hBJ (t : I) (j : ℕ) (hj : j < N) (m : ℕ) (x : Space × ℝ) :
      ‖orderedWordJet d (profileSlabTimeSlice T (fun z => ((-v (z.1,z.2.1),0) : Space × ℝ)) j t) x m‖ ≤
        Ctransport*weight m A₀ r₂ := by
    have hEq : (fun z : ℝ × (Space × ℝ) => ((-v (z.1,z.2.1),0) : Space × ℝ)) = fun z => B (z.1,z.2.1) := by
      funext z
      change (-v (z.1,z.2.1),0) = -((v (z.1,z.2.1),0) : Space × ℝ)
      exact Prod.ext rfl (by simp)
    rw [hEq]
    change ‖orderedWordJet transverseLabelAngleAxis
      (fun y : Space × ℝ => iteratedDerivWithin j (fun s => B (s,y.1)) I t) x m‖ ≤ Ctransport*weight m A₀ r₂
    simpa only [Nat.add_zero] using hBcap t j hj.le x m
  obtain ⟨hF,h₂,hTop,hRad,hEstimate⟩ := hPull (ℓ := ℓ) (A := A₀) (r := r₂) hT hn N X Y v b c ell σ M U g
    hw hR hA₀ hra hρ hD hθ hθ₁ hCt' hs hp ho
    hX hY hv hb hc hell hσ (fun i hi => ⟨(hFamily i hi).1,(hFamily i hi).2.1⟩) hOscSmooth
    hPath hYX hXY hDisp hDet hDX hBJ hSources
  exact ⟨hF,h₂,hTop,hRad,hAn N,hEstimate⟩

end ChaplyginBlowup.Acoustic
