import ChaplyginBlowup.FiniteHilbertMatrixProduct
import ChaplyginBlowup.AcousticLowerBound
import ChaplyginBlowup.AcousticVelocityCoefficientNorms
import ChaplyginBlowup.SmoothBackgroundSobolevTrace
import ChaplyginBlowup.AcousticFiniteMultiplierTrace
import ChaplyginBlowup.OrderedPartitionCombinatorics
import ChaplyginBlowup.SpatialCoefficientTraceAlgebra

/-! The local lower operator of the symmetric acoustic equation uses one
derivative of the actual background. Its finite Sobolev action is estimated
on Sobolev fields, allowing the highest coefficient derivatives to lie in L². -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

private abbrev LowerData := ℝ × (Space × (Space →L[ℝ] Space))

private def acousticLowerCLM : LowerData →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre :=
  LinearMap.mkContinuous
    { toFun := fun w => acousticLower w.1 w.2.1 w.2.2
      map_add' := by
        intro w z
        apply sub_eq_iff_eq_add.mp
        rw [acousticLower_sub]
        simp
      map_smul' := by
        intro r w
        have hadj : (r • w.2.2).adjoint = r • w.2.2.adjoint := by
          rw [map_smulₛₗ]
          rfl
        ext1 U
        simp only [RingHom.id_apply,Prod.smul_fst,Prod.smul_snd,acousticLower_apply,smul_apply,
          ← energyPairMap.map_smul,Prod.smul_mk,smul_eq_mul,real_inner_smul_left,
          hadj,smul_sub,smul_smul]
        apply congrArg energyPairMap
        apply Prod.ext
        · ring
        · rw [mul_comm (U.fst) r] }
    4 (by
      intro w
      apply (acousticLower_norm_le _ _ _).trans
      have h₁ : ‖w.1‖ ≤ ‖w‖ := norm_fst_le _
      have h₂ : ‖w.2.1‖ ≤ ‖w‖ := (norm_fst_le w.2).trans (norm_snd_le w)
      have h₃ : ‖w.2.2‖ ≤ ‖w‖ := (norm_snd_le w.2).trans (norm_snd_le w)
      rw [← Real.norm_eq_abs]
      linarith only [h₁,h₂,h₃])

private def divergenceCLM : (Space →L[ℝ] Space) →L[ℝ] ℝ :=
  ∑ i : Fin 3, (EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℝ Space (axis i))

private def acousticLowerFromDifferentials :
    ((Space →L[ℝ] ℝ) × (Space →L[ℝ] Space)) →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre :=
  acousticLowerCLM.comp
    ((divergenceCLM.comp (snd ℝ _ _)).prod
      (((toDual ℝ Space).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (fst ℝ _ _)).prod
        (snd ℝ _ _)))

private theorem acousticLowerFromDifferentials_apply (c : Space → ℝ) (v : Space → Space) (x : Space) :
    acousticLowerFromDifferentials (fderiv ℝ c x,fderiv ℝ v x) =
      acousticLower (divergence v x) (gradient c x) (fderiv ℝ v x) := by
  have h : divergenceCLM (fderiv ℝ v x) = divergence v x := by
    simp only [divergenceCLM,divergence,sum_apply,comp_apply,apply_apply,PiLp.proj_apply]
  change acousticLower (divergenceCLM (fderiv ℝ v x))
    ((toDual ℝ Space).symm (fderiv ℝ c x)) (fderiv ℝ v x) = _
  rw [h]
  rfl

set_option maxHeartbeats 6000000 in
/-- The `div v`, `∇c` and `Dv` terms have their actual weak Sobolev action
on the four acoustic components. A coefficient word through order `m`
uses physical background derivatives through `m+1`. -/
theorem exists_physicalAcousticLower_slice_words {ι : Type*} [Fintype ι] [DecidableEq ι]
    (basis : OrthonormalBasis ι ℝ AcousticFibre) :
    ∃ C : ℝ, 0 < C ∧ ∀ {b m : ℕ}, 5 ≤ b → b ≤ m →
    ∀ (c : Space → ℝ) (v : Space → Space), ContDiff ℝ ∞ c → ContDiff ℝ ∞ v →
    ∀ (X : List Space → EnergySpace), HasSpatialWeakDerivativesTo m X →
    (∀ k ≤ m+1, MemLp (iteratedFDeriv ℝ k (fun x => c x-1)) 2 (volume : Measure Space) ∧
      MemLp (iteratedFDeriv ℝ k v) 2 (volume : Measure Space)) →
    ∃ V : List Space → EnergySpace, HasSpatialWeakDerivativesTo m V ∧
      ((V [] : Space → AcousticFibre) =ᵐ[volume] fun x =>
        acousticLower (divergence v x) (gradient c x) (fderiv ℝ v x) (X [] x)) ∧
      ∀ j, b ≤ j → j ≤ m → ∀ {N₀ N₁ F₀ F₁ : ℝ}, 0 < N₀ → 0 ≤ N₁ → 0 ≤ F₀ → 0 ≤ F₁ →
        (∀ k ≤ b+1, lpNorm (iteratedFDeriv ℝ k (fun x => c x-1)) 2 volume +
          lpNorm (iteratedFDeriv ℝ k v) 2 volume ≤ N₀) →
        (∀ k ≤ j+1, lpNorm (iteratedFDeriv ℝ k (fun x => c x-1)) 2 volume +
          lpNorm (iteratedFDeriv ℝ k v) 2 volume ≤ N₁) →
        (∀ k ≤ b, spatialWordMaximum X k ≤ F₀) → (∀ k ≤ j, spatialWordMaximum X k ≤ F₁) →
        ∀ i : List (Fin 3), i.length ≤ j →
          ‖V (i.map axis)‖ ≤ (2:ℝ)^j*C*(N₁*F₀+N₀*F₁) := by
  obtain ⟨C,hC,hProduct⟩ := exists_hilbertMatrixProduct_slice_words basis
  let L := (hilbertOperatorEntries basis).comp acousticLowerFromDifferentials
  let P := L.comp (inl ℝ (Space →L[ℝ] ℝ) (Space →L[ℝ] Space))
  let Q := L.comp (inr ℝ (Space →L[ℝ] ℝ) (Space →L[ℝ] Space))
  let D := 1+‖P‖+‖Q‖
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨C*D,mul_pos hC hD,?_⟩
  intro b m hb hbm c v hc hv X hX hMem
  let c₀ (x : Space) := c x-1
  let A (x : Space) := acousticLowerFromDifferentials (fderiv ℝ c₀ x,fderiv ℝ v x)
  have hc₀ : ContDiff ℝ ∞ c₀ := hc.sub contDiff_const
  have hc₁ : ContDiff ℝ ∞ (fderiv ℝ c₀) := hc₀.fderiv_right (by simp)
  have hv₁ : ContDiff ℝ ∞ (fderiv ℝ v) := hv.fderiv_right (by simp)
  have hA : ContDiff ℝ ∞ A := acousticLowerFromDifferentials.contDiff.comp (hc₁.prodMk hv₁)
  have hPhysical (x : Space) : A x =
      acousticLower (divergence v x) (gradient c x) (fderiv ℝ v x) := by
    dsimp only [A,c₀]
    rw [fderiv_sub_const]
    exact acousticLowerFromDifferentials_apply c v x
  have hSplit : hilbertOperatorEntries basis ∘ A = P ∘ fderiv ℝ c₀ + Q ∘ fderiv ℝ v := by
    funext x
    change L (fderiv ℝ c₀ x,fderiv ℝ v x) =
      L (fderiv ℝ c₀ x,0) + L (0,fderiv ℝ v x)
    rw [← map_add,Prod.mk_add_mk,add_zero,zero_add]
  have hWords (i : List (Fin 3)) (hi : i.length ≤ m) :
      let R := orderedDerivative (i.map axis) (hilbertOperatorEntries basis ∘ A)
      MemLp R 2 (volume : Measure Space) ∧ lpNorm R 2 volume ≤
        D*(lpNorm (iteratedFDeriv ℝ (i.length+1) c₀) 2 volume +
          lpNorm (iteratedFDeriv ℝ (i.length+1) v) 2 volume) := by
    intro R
    have hM := hMem (i.length+1) (Nat.succ_le_succ hi)
    have hcL := lpNorm_fderiv_coordinate_le hc₀ i hM.1
    have hvL := lpNorm_fderiv_coordinate_le hv i hM.2
    have hP := orderedDerivative_linearLp P hc₁ (i.map axis) hcL.1
    have hQ := orderedDerivative_linearLp Q hv₁ (i.map axis) hvL.1
    have heq : R = orderedDerivative (i.map axis) (P ∘ fderiv ℝ c₀) +
        orderedDerivative (i.map axis) (Q ∘ fderiv ℝ v) := by
      dsimp only [R]
      rw [hSplit]
      funext x
      exact orderedDerivative_add isOpen_univ _ (P.contDiff.comp hc₁).contDiffOn
        (Q.contDiff.comp hv₁).contDiffOn (mem_univ x)
    rw [heq]
    refine ⟨hP.1.add hQ.1,(lpNorm_add_le hP.1 (by norm_num)).trans ?_⟩
    have hPD : ‖P‖ ≤ D := by dsimp only [D]; linarith only [norm_nonneg Q]
    have hQD : ‖Q‖ ≤ D := by dsimp only [D]; linarith only [norm_nonneg P]
    rw [mul_add]
    exact add_le_add (hP.2.trans (mul_le_mul hPD hcL.2 lpNorm_nonneg hD.le))
      (hQ.2.trans (mul_le_mul hQD hvL.2 lpNorm_nonneg hD.le))
  obtain ⟨V,hV,hBase,hBound⟩ := hProduct hb hbm A hA X hX (fun i hi => (hWords i hi).1)
  refine ⟨V,hV,hBase.mono (fun x hx =>
    hx.trans (congrArg (fun M : AcousticFibre →L[ℝ] AcousticFibre => M (X [] x)) (hPhysical x))),?_⟩
  intro j hbj hjm N₀ N₁ F₀ F₁ hN₀ hN₁ hF₀ hF₁ hLow hHigh hXL hXH i hi
  have h := hBound hbj hjm (mul_pos hD hN₀) (mul_nonneg hD.le hN₁) hF₀ hF₁
    (fun l hl => (hWords l (hl.trans hbm)).2.trans
      (mul_le_mul_of_nonneg_left (hLow (l.length+1) (Nat.succ_le_succ hl)) hD.le))
    (fun l hl => (hWords l (hl.trans hjm)).2.trans
      (mul_le_mul_of_nonneg_left (hHigh (l.length+1) (Nat.succ_le_succ hl)) hD.le))
    hXL hXH i hi
  exact h.trans_eq (by ring)

set_option maxHeartbeats 6500000 in
/-- The actual local lower action on a slice is constructed from the same
finite background trace used in the acoustic estimate. The background
norm at order `j+1` multiplies only the fixed low-order field norm. -/
theorem exists_physicalAcousticLower_slice_words_of_background {ι : Type*}
    [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ} {b m : ℕ}, 5 ≤ b → b ≤ m →
    ∀ (c : SpaceTime → ℝ) (v : SpaceTime → Space) (G : List Space → Trace T EnergySpace),
      (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x))) →
      (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x))) →
      (∀ t, HasSpatialWeakDerivativesTo (m+1) (fun l => G l t)) →
      (∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume]
        fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    ∀ (t : Icc (0:ℝ) T) (X : List Space → EnergySpace), HasSpatialWeakDerivativesTo m X →
    ∃ V : List Space → EnergySpace, HasSpatialWeakDerivativesTo m V ∧
      ((V [] : Space → AcousticFibre) =ᵐ[volume] fun x =>
        acousticLower (divergence (fun y => v (t,y)) x) (gradient (fun y => c (t,y)) x)
          (velocityJacobian v (t,x)) (X [] x)) ∧
      let N (j : ℕ) := (3:ℝ)^(j+1)*(1+‖spatialSobolevTraceSize G (j+1)‖)
      ∀ j, b ≤ j → j ≤ m → ∀ {F₀ F₁ : ℝ}, 0 ≤ F₀ → 0 ≤ F₁ →
        (∀ k ≤ b, spatialWordMaximum X k ≤ F₀) → (∀ k ≤ j, spatialWordMaximum X k ≤ F₁) →
        ∀ i : List (Fin 3), i.length ≤ j →
          ‖V (i.map axis)‖ ≤ (2:ℝ)^j*C*(N j*F₀+N b*F₁) := by
  obtain ⟨C,hC,hLower⟩ := exists_physicalAcousticLower_slice_words basis
  refine ⟨2*C,mul_pos (by norm_num) hC,?_⟩
  intro T b m hb hbm c v G hc hv hG hG₀ t X hX
  let F (s : Icc (0:ℝ) T) (x : Space) := energyPairMap (c (s,x)-1,v (s,x))
  have hF (s : Icc (0:ℝ) T) : ContDiff ℝ ∞ (F s) :=
    energyPairMap.contDiff.comp (((hc s).sub contDiff_const).prodMk (hv s))
  let N (j : ℕ) := (3:ℝ)^(j+1)*(1+‖spatialSobolevTraceSize G (j+1)‖)
  have hN (j : ℕ) : 0 < N j := by dsimp only [N]; positivity
  have hWords {j k : ℕ} (hjm : j ≤ m) (hk : k ≤ j+1) :
      let c₀ (x : Space) := c (t,x)-1
      let v₀ (x : Space) := v (t,x)
      MemLp (iteratedFDeriv ℝ k c₀) 2 (volume : Measure Space) ∧
        MemLp (iteratedFDeriv ℝ k v₀) 2 (volume : Measure Space) ∧
        lpNorm (iteratedFDeriv ℝ k c₀) 2 volume +
          lpNorm (iteratedFDeriv ℝ k v₀) 2 volume ≤ 2*N j := by
    intro c₀ v₀
    have hG' (s : Icc (0:ℝ) T) : HasSpatialWeakDerivativesTo (j+1) (fun l => G l s) :=
      fun l e hl => hG s l e (hl.trans_le (Nat.succ_le_succ hjm))
    let P := WithLp.fstL 2 ℝ ℝ Space
    let Q := WithLp.sndL 2 ℝ ℝ Space
    have hP : ‖P‖ ≤ 1 := P.opNorm_le_bound zero_le_one fun u => by
      change ‖u.fst‖ ≤ 1*‖u‖
      simpa only [one_mul] using WithLp.norm_fst_le (p := 2) (α := ℝ) (β := Space) u
    have hQ : ‖Q‖ ≤ 1 := Q.opNorm_le_bound zero_le_one fun u => by
      change ‖u.snd‖ ≤ 1*‖u‖
      simpa only [one_mul] using WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) u
    have h₁ := iteratedFDeriv_lpNorm_le_of_smoothSpatialSobolevTrace hk P G F hF hG' hG₀ t
    have h₂ := iteratedFDeriv_lpNorm_le_of_smoothSpatialSobolevTrace hk Q G F hF hG' hG₀ t
    let B := ‖spatialSobolevTraceSize G (j+1)‖
    have hBound {M : ℝ} (hM : 0 ≤ M) (hM₁ : M ≤ 1) : (3:ℝ)^k*(M*B) ≤ N j := by
      dsimp only [N]
      exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hk)
        (((mul_le_mul_of_nonneg_right hM₁ (norm_nonneg _)).trans_eq (one_mul B)).trans
          (le_add_of_nonneg_left zero_le_one))
        (mul_nonneg hM (norm_nonneg _)) (by positivity)
    exact ⟨h₁.1,h₂.1,(add_le_add (h₁.2.trans (hBound (norm_nonneg _) hP))
      (h₂.2.trans (hBound (norm_nonneg _) hQ))).trans_eq (two_mul _).symm⟩
  obtain ⟨V,hV,hBase,hEst⟩ := hLower hb hbm (fun x => c (t,x)) (fun x => v (t,x)) (hc t) (hv t)
    X hX (fun k hk => ⟨(hWords le_rfl hk).1,(hWords le_rfl hk).2.1⟩)
  refine ⟨V,hV,hBase,?_⟩
  change ∀ j, b ≤ j → j ≤ m → ∀ {F₀ F₁ : ℝ}, 0 ≤ F₀ → 0 ≤ F₁ →
    (∀ k ≤ b, spatialWordMaximum X k ≤ F₀) → (∀ k ≤ j, spatialWordMaximum X k ≤ F₁) →
    ∀ i : List (Fin 3), i.length ≤ j →
      ‖V (i.map axis)‖ ≤ (2:ℝ)^j*(2*C)*(N j*F₀+N b*F₁)
  intro j hbj hjm F₀ F₁ hF₀ hF₁ hXL hXH i hi
  exact (hEst j hbj hjm (mul_pos zero_lt_two (hN b)) (mul_nonneg zero_le_two (hN j).le)
    hF₀ hF₁ (fun _ hk => (hWords hbm hk).2.2) (fun _ hk => (hWords hjm hk).2.2)
    hXL hXH i hi).trans_eq (by ring)

set_option maxHeartbeats 12000000 in
/-- The same local lower action has a bounded-coefficient estimate at
every fixed order. The bound is uniform in time and uses two additional
background derivatives for Sobolev embedding. -/
theorem exists_physicalAcousticLower_fixed_slice_words
    {T : ℝ} (m : ℕ) {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (G : List Space → Trace T EnergySpace)
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x)))
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (hG : ∀ t, HasSpatialWeakDerivativesTo (m+3) (fun l => G l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => energyPairMap (c (t,x)-1,v (t,x))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : Icc (0:ℝ) T) (X : List Space → EnergySpace),
      HasSpatialWeakDerivativesTo m X →
      ∃ V : List Space → EnergySpace, HasSpatialWeakDerivativesTo m V ∧
        ((V [] : Space → AcousticFibre) =ᵐ[volume] fun x =>
          acousticLower (divergence (fun y => v (t,y)) x) (gradient (fun y => c (t,y)) x)
            (velocityJacobian v (t,x)) (X [] x)) ∧
        ∀ {M : ℝ}, (∀ j ≤ m, spatialWordMaximum X j ≤ M) →
          ∀ w : List (Fin 3), w.length ≤ m → ‖V (w.map axis)‖ ≤ (2:ℝ)^w.length*(C*M) := by
  classical
  let I := Icc (0:ℝ) T
  let _ : CompactSpace (Icc (0:ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  let F (t : I) (x : Space) := energyPairMap (c (t,x)-1,v (t,x))
  let g (t : I) (x : Space) := c (t,x)-1
  let u (t : I) (x : Space) := v (t,x)
  let A (t : I) (x : Space) := acousticLowerFromDifferentials (fderiv ℝ (g t) x,fderiv ℝ (u t) x)
  have hg (t : I) : ContDiff ℝ ∞ (g t) := (hc t).sub contDiff_const
  have hF (t : I) : ContDiff ℝ ∞ (F t) := energyPairMap.contDiff.comp ((hg t).prodMk (hv t))
  have hFj : HasContinuousBoundedSpatialDerivativesTo (m+1) F :=
    hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace (by omega) G F hF hG hG₀
  have hgj : HasContinuousBoundedSpatialDerivativesTo (m+1) g := hFj.map (WithLp.fstL 2 ℝ ℝ Space) hF
  have huj : HasContinuousBoundedSpatialDerivativesTo (m+1) u := hFj.map (WithLp.sndL 2 ℝ ℝ Space) hF
  have hgd (t : I) : ContDiff ℝ ∞ (fderiv ℝ (g t)) := (hg t).fderiv_right (by simp)
  have hud (t : I) : ContDiff ℝ ∞ (fderiv ℝ (u t)) := (hv t).fderiv_right (by simp)
  have hPhys (t : I) (x : Space) : A t x = acousticLower (divergence (u t) x)
      (gradient (fun y => c (t,y)) x) (velocityJacobian v (t,x)) := by
    dsimp only [A,g]
    rw [fderiv_sub_const]
    exact acousticLowerFromDifferentials_apply _ _ x
  have ha (t : I) : ContDiff ℝ ∞ (A t) :=
    acousticLowerFromDifferentials.contDiff.comp ((hgd t).prodMk (hud t))
  let L := acousticLowerFromDifferentials.comp (inl ℝ (Space →L[ℝ] ℝ) (Space →L[ℝ] Space))
  let M := acousticLowerFromDifferentials.comp (inr ℝ (Space →L[ℝ] ℝ) (Space →L[ℝ] Space))
  have hAeq : A = fun t x => L (fderiv ℝ (g t) x)+M (fderiv ℝ (u t) x) := by
    funext t x
    change acousticLowerFromDifferentials (fderiv ℝ (g t) x,fderiv ℝ (u t) x) =
      acousticLowerFromDifferentials (fderiv ℝ (g t) x,0)+
        acousticLowerFromDifferentials (0,fderiv ℝ (u t) x)
    rw [← map_add,Prod.mk_add_mk,add_zero,zero_add]
  have hAj : HasContinuousBoundedSpatialDerivativesTo m A := by
    rw [hAeq]
    exact ((hgj.fderiv hg).map L hgd).add ((huj.fderiv hv).map M hud)
      (fun t => L.contDiff.comp (hgd t)) (fun t => M.contDiff.comp (hud t))
  obtain ⟨B,hB,hProduct⟩ := exists_finite_spatialMultiplierTrace A ha hAj
  let C := ∑ n ∈ Finset.range (m+1), ∑ i : Fin n → Fin 3, ‖B ((List.ofFn i).map axis)‖
  have hB₀ (w : List Space) : 0 ≤ ‖B w‖ := norm_nonneg (B w)
  have hC : 0 ≤ C := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => hB₀ _))
  refine ⟨C,hC,?_⟩
  intro t X hX
  let N (w : List Space) := B w t
  let V := spatialWeakOrderedProduct N X
  have hV : HasSpatialWeakDerivativesTo m V := by
    intro w d hw
    apply orderedJetProduct_weakDerivative N X w d d
    intro p hp
    have hlen := derivativePartitions_length hp
    rw [add_comm]
    exact hProduct p.1 d (by omega) t (hX p.2 d (by omega))
  refine ⟨V,hV,?_,?_⟩
  · change (spatialWeakOrderedProduct N X [] : Space → AcousticFibre) =ᵐ[volume] _
    rw [spatialWeakOrderedProduct_nil]
    exact (hB [] (Nat.zero_le _) t (X [])).mono fun x hx =>
      hx.trans (congrArg (fun L : AcousticFibre →L[ℝ] AcousticFibre => L (X [] x)) (hPhys t x))
  · intro M hM w hw
    have hOp (l : List (Fin 3)) (hl : l.length ≤ m) : ‖N (l.map axis)‖ ≤ C := by
      have he := (B (l.map axis)).norm_coe_le_norm t
      rw [← List.ofFn_get l] at he
      have hInner := Finset.single_le_sum
        (f := fun i : Fin l.length → Fin 3 => ‖B ((List.ofFn i).map axis)‖)
        (fun _ _ => hB₀ _) (Finset.mem_univ l.get)
      have hOuter := Finset.single_le_sum
        (f := fun k : ℕ => ∑ i : Fin k → Fin 3, ‖B ((List.ofFn i).map axis)‖)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => hB₀ _))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))
      simpa only [N,C,List.ofFn_get,Nat.succ_eq_add_one] using he.trans (hInner.trans hOuter)
    have hU (l : List (Fin 3)) (hl : l.length ≤ m) : ‖X (l.map axis)‖ ≤ M := by
      simpa only [List.ofFn_get] using (norm_weakWord_le_maximum X l.get).trans (hM l.length hl)
    have h := norm_orderedJetProduct_le_of_operatorBound (fun l => N (l.map axis))
      (fun l => X (l.map axis)) w hC (fun l hl => hOp l (hl.trans hw)) (fun l hl => hU l (hl.trans hw))
    simpa only [V,spatialWeakOrderedProduct,orderedJetProduct,derivativePartitions_map,List.map_map,
      Function.comp_def] using h

end ChaplyginBlowup.Acoustic
