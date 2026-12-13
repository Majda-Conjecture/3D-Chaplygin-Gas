import ChaplyginBlowup.JacobiMaterialCoefficientBackground
import ChaplyginBlowup.ChaplyginEnthalpySobolevC2
import ChaplyginBlowup.JacobiMaterialCoefficientJetsC2

/-! Obtain the \(G_0\) material coefficient jets from the actual
background norm in the order estimate. In particular, the residual
input is the spatial derivative of the physical momentum residual. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Topology ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev

set_option maxHeartbeats 20000000 in
private theorem materialCoefficient_orderCost (b a₀ : ℕ) (C K A : ℝ)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hA : 0 ≤ A) (orderPower : ℕ) (hOrder : 2 ≤ orderPower) :
    ∃ dFixed dHigh : ℕ, ∀ {P a R N₀ : ℝ}, 2 ≤ P → 1 ≤ R → |a| ≤ (3:ℝ)/2 →
    0 ≤ N₀ → N₀ ≤ P^a₀ →
    let W (j : ℕ) := (1+|a|)*(max 1 (R⁻¹))^(j+2)*(2:ℝ)^((j+2)^2+j)
    let D (j : ℕ) := C*(2:ℝ)^j*W j*(A+3*K*(1+(2:ℝ)^(j+1)*N₀)+(1+2*N₀))
    D b*N₀ ≤ P^dFixed ∧
      ∀ j : ℕ, D j*(3:ℝ)^(j+1) ≤ P^(dHigh*(j+1))*Real.exp ((dHigh:ℝ)*((j:ℝ)+1)^orderPower) := by
  let M := max (3:ℝ) (max C (max K A))
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt M (by norm_num : (1:ℝ) < 2)
  obtain ⟨u,hu⟩ := pow_unbounded_of_one_lt (Real.exp (5*((b:ℝ)+1)^orderPower)) (by norm_num : (1:ℝ)<2)
  let d := 5*k+a₀+5
  refine ⟨5*k+2*b+2+a₀+u+a₀,d,?_⟩
  intro P a R N₀ hP hR ha hN₀ hNP W D
  have hP₀ := zero_le_two.trans hP
  have hP₁ := one_le_two.trans hP
  have hM : M ≤ P^k := hk.le.trans (pow_le_pow_left₀ zero_le_two hP _)
  have hC' : C ≤ P^k := ((le_max_left C _).trans (le_max_right 3 _)).trans hM
  have hK' : K ≤ P^k := ((le_max_left K A).trans ((le_max_right C _).trans (le_max_right 3 _))).trans hM
  have hA' : A ≤ P^k := ((le_max_right K A).trans ((le_max_right C _).trans (le_max_right 3 _))).trans hM
  have hThree : 3 ≤ P^k := (le_max_left 3 _).trans hM
  have h₂ (j : ℕ) : (2:ℝ)^j ≤ P^j := pow_le_pow_left₀ zero_le_two hP _
  have hMajor (j : ℕ) : D j ≤ P^(5*k+2*j+2+a₀)*Real.exp (5*((j:ℝ)+1)^orderPower) := by
    have hR₁ : max 1 (R⁻¹) = 1 := max_eq_left (by simpa only [inv_one] using
      (inv_le_inv₀ (zero_lt_one.trans_le hR) zero_lt_one).mpr hR)
    have hNum : (((j+2)^2+j:ℕ):ℝ) ≤ 5*((j:ℝ)+1)^orderPower := calc
      _ ≤ 5*((j:ℝ)+1)^2 := by
        push_cast
        nlinarith only [sq_nonneg (j:ℝ),Nat.cast_nonneg (α := ℝ) j]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg j)) hOrder)
        (by norm_num)
    have hW : W j ≤ P^k*Real.exp (5*((j:ℝ)+1)^orderPower) := by
      dsimp only [W]
      rw [hR₁,one_pow,mul_one]
      apply mul_le_mul ((show 1+|a| ≤ 3 by linarith only [ha]).trans hThree) _
        (by positivity) (by positivity)
      calc
        _ ≤ (Real.exp 1)^((j+2)^2+j) :=
          pow_le_pow_left₀ zero_le_two (by linarith only [Real.add_one_le_exp (1:ℝ)]) _
        _ = Real.exp (((j+2)^2+j:ℕ):ℝ) := by rw [← Real.exp_nat_mul,mul_one]
        _ ≤ _ := Real.exp_le_exp.mpr hNum
    have h1 : 1+(2:ℝ)^(j+1)*N₀ ≤ P^(j+2+a₀) := calc
      _ ≤ P^(j+1+a₀)+P^(j+1+a₀) := add_le_add (one_le_pow₀ hP₁)
        ((mul_le_mul (h₂ (j+1)) hNP hN₀ (by positivity)).trans_eq (pow_add P (j+1) a₀).symm)
      _ = 2*P^(j+1+a₀) := (two_mul _).symm
      _ ≤ P*P^(j+1+a₀) := mul_le_mul_of_nonneg_right hP (by positivity)
      _ = _ := by rw [show j+2+a₀ = j+1+a₀+1 by omega,pow_succ']
    have hTwo : (2:ℝ) ≤ (2:ℝ)^(j+1) := by
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ j+1 by omega)
    have h2 : 1+2*N₀ ≤ P^(j+2+a₀) :=
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hTwo hN₀)).trans h1
    let s := 2*k+j+2+a₀
    have hMid : 3*K*(1+(2:ℝ)^(j+1)*N₀) ≤ P^s := calc
      _ ≤ P^k*P^k*P^(j+2+a₀) :=
        mul_le_mul (mul_le_mul hThree hK' hK (by positivity)) h1 (by positivity) (by positivity)
      _ = _ := by dsimp only [s]; simp only [two_mul,pow_add]; ring
    have hSum : A+3*K*(1+(2:ℝ)^(j+1)*N₀)+(1+2*N₀) ≤ P^(3*k+j+2+a₀) := calc
      _ ≤ P^s+P^s+P^s := add_le_add (add_le_add
        (hA'.trans (pow_le_pow_right₀ hP₁ (by dsimp only [s]; omega))) hMid)
        (h2.trans (pow_le_pow_right₀ hP₁ (by dsimp only [s]; omega)))
      _ = 3*P^s := by ring
      _ ≤ P^k*P^s := mul_le_mul_of_nonneg_right hThree (by positivity)
      _ = _ := by dsimp only [s]; simp only [two_mul,pow_add,show 3*k = k+k+k by omega]; ring
    calc
      _ ≤ P^k*P^j*(P^k*Real.exp (5*((j:ℝ)+1)^orderPower))*P^(3*k+j+2+a₀) :=
        mul_le_mul (mul_le_mul (mul_le_mul hC' (h₂ j) (by positivity) (by positivity)) hW
          (by dsimp only [W]; positivity) (by positivity)) hSum (by positivity) (by positivity)
      _ = _ := by
        rw [show 5*k = k+k+(k+k+k) by omega]
        simp only [show 3*k = k+k+k by omega,two_mul,pow_add]
        ring
  constructor
  · calc
      _ ≤ (P^(5*k+2*b+2+a₀)*Real.exp (5*((b:ℝ)+1)^orderPower))*P^a₀ :=
        mul_le_mul (hMajor b) hNP hN₀ (by positivity)
      _ ≤ (P^(5*k+2*b+2+a₀)*P^u)*P^a₀ := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (hu.le.trans (pow_le_pow_left₀ zero_le_two hP u)) (by positivity)) (by positivity)
      _ = _ := by rw [pow_add P (5*k+2*b+2+a₀+u) a₀,pow_add P (5*k+2*b+2+a₀) u]
  · intro j
    have h₃ : (3:ℝ)^(j+1) ≤ P^(2*(j+1)) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) ((by norm_num : (3:ℝ) ≤ (2:ℝ)^2).trans (h₂ 2)) _
    have hL : 5*k+4*j+4+a₀ ≤ d*(j+1) := by
      rw [Nat.mul_succ]
      have h := Nat.mul_le_mul_right j (show 4 ≤ d by dsimp only [d]; omega)
      dsimp only [d] at h ⊢
      omega
    have hExp : 5 ≤ (d:ℝ) := by exact_mod_cast (show 5 ≤ d by dsimp only [d]; omega)
    calc
      _ ≤ (P^(5*k+2*j+2+a₀)*Real.exp (5*((j:ℝ)+1)^orderPower))*P^(2*(j+1)) :=
        mul_le_mul (hMajor j) h₃ (by positivity) (by positivity)
      _ = P^(5*k+4*j+4+a₀)*Real.exp (5*((j:ℝ)+1)^orderPower) := by
        simp only [show 4*j = 2*j+2*j by omega,Nat.mul_add,Nat.mul_one,pow_add]
        ring
      _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hP₁ hL)
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hExp (by positivity)))
        (Real.exp_pos _).le (by positivity)

set_option maxHeartbeats 29000000 in
theorem exists_jacobiMaterialCoefficients_weakWords_of_background_contDiffTwo (b a₀ : ℕ) (hb : 4 ≤ b)
    (orderPower : ℕ := 4) (hOrder : 2 ≤ orderPower := by decide) :
    ∃ dFixed dHigh : ℕ,
    ∀ {T P : ℝ}, 2 ≤ P → ∀ {O : Set SpaceTime}, IsOpen O → Icc 0 T ×ˢ (univ : Set Space) ⊆ O →
    ∀ (c : SpaceTime → ℝ) (v : SpaceTime → Space),
    ContDiffOn ℝ 2 c O → ContDiffOn ℝ 2 v O →
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x))) →
    let ρ (z : SpaceTime) := (c z)⁻¹
    let e := momentumResidual ρ v
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => e (t,x))) →
    (∀ t ∈ Ioo 0 T, Tendsto (fun x => e (t,x)) (cocompact Space) (𝓝 0)) →
    ∀ m : ℕ, b ≤ m →
    ∀ (G : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => G l t)) →
    (∀ t, HasSpatialWeakDerivativesTo m (fun l => E l t)) →
    (∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (E [] t : Space → SpatialMatrixEntries) =ᵐ[volume] fun x =>
      spatialOperatorEntries (velocityJacobian e (t,x))) →
    ∀ (a : ℝ) {R : ℝ}, 1 ≤ R → |a| ≤ (3:ℝ)/2 →
    let B (k : ℕ) := weightedInverseBackgroundSobolevNorm k G Γ E
    let N (k : ℕ) := (3:ℝ)^(k+1)*B k
    N b ≤ P^a₀ →
    let A (i : Fin 3) (j : Bool × Fin 3) (t : ℝ) (x : Space) :=
      let f := jacobiBesselValueCoefficient a R v i j
      Complex.ofReal (directional (1,0) f (t,x))+∑ k : Fin 3,
        partialCoeff (axis k) (fun y => (f (t,y) : ℂ)) x*(v (t,x) k : ℂ)
    (∀ i j t, t ∈ Ioo 0 T → ContDiff ℝ ∞ (A i j t)) ∧
    (∀ i j l, AEStronglyMeasurable (fun z : SpaceTime => orderedDerivative l (A i j z.1) z.2)
      ((timeMeasure T).prod (volume : Measure Space))) ∧
    ∃ U : Fin 3 → (Bool × Fin 3) → ℝ → List Space → HilbertSpatialL2 ℂ,
      ∀ i j t, t ∈ Ioo 0 T →
        (∀ l : List Space, l.length ≤ m →
          (U i j t l : Space → ℂ) =ᵐ[volume] orderedDerivative l (A i j t)) ∧
        HasSpatialWeakDerivativesTo m (U i j t) ∧
        (∀ k ≤ b, spatialWordMaximum (U i j t) k ≤ P^dFixed) ∧
        (∀ k ≤ m, spatialWordMaximum (U i j t) k ≤
          P^(dHigh*(m+1))*Real.exp ((dHigh:ℝ)*((m:ℝ)+1)^orderPower)*B m) := by
  obtain ⟨C,hC,hWords⟩ := exists_jacobiMaterialCoefficients_timeWords_of_contDiffTwo
  obtain ⟨K,hK,hEnthalpy⟩ := exists_chaplyginEnthalpyGradient_wordLp_bound_of_spatialSlices
  obtain ⟨dFixed,dHigh,hCost⟩ :=
    materialCoefficient_orderCost b a₀ C K ‖spatialMatrixAction‖ hC.le hK.le
      spatialMatrixAction.opNorm_nonneg orderPower hOrder
  refine ⟨dFixed,dHigh,?_⟩
  intro T P hP O hO hSlab c v hc hv hcS hvS ρ e heS hDecay m hbm G Γ E hG hE hG₀ hE₀ a R hR ha B N hLow A
  let W (k : ℕ) := (1+|a|)*(max 1 (R⁻¹))^(k+2)*(2:ℝ)^((k+2)^2+k)
  let D (k : ℕ) := C*(2:ℝ)^k*W k*(‖spatialMatrixAction‖+3*K*(1+(2:ℝ)^(k+1)*N b)+(1+2*N b))
  have hR₀ := zero_lt_one.trans_le hR
  let I := Icc (0:ℝ) T
  let I' := Ioo (0:ℝ) T
  let O' := I' ×ˢ (univ : Set Space)
  have hSub : O' ⊆ O := fun z hz => hSlab ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  let h := chaplyginEnthalpy ρ
  have hForm : h = fun z => (1-(c z)^2)/2 :=
    funext fun z => by simp only [h,ρ,chaplyginEnthalpy,inv_inv]
  have hh : ContDiffOn ℝ 2 h O := by
    rw [hForm]
    exact (contDiffOn_const.sub (hc.pow 2)).div_const 2
  have hhS (t : I) : ContDiff ℝ ∞ (fun x => spatialGradient h (t,x)) := by
    have hHs : ContDiff ℝ ∞ (fun x => h (t,x)) := by
      rw [hForm]
      exact (contDiff_const.sub ((hcS t).pow 2)).div_const 2
    have hGrad : (fun x => spatialGradient h (t,x)) = gradient (fun x => h (t,x)) :=
      funext fun x => spatialGradient_slice
        ((hh.contDiffAt (hO.mem_nhds (hSlab ⟨t.property,mem_univ x⟩))).differentiableAt (by norm_num))
    rw [hGrad]
    change ContDiff ℝ ∞ (fun x => (toDual ℝ Space).symm (fderiv ℝ (fun y => h (t,y)) x))
    exact (toDual ℝ Space).symm.toContinuousLinearEquiv.contDiff.comp (hHs.fderiv_right (by simp))
  let f (t : I) (x : Space) := energyPairMap (c (t,x)-1,v (t,x))
  let g (t : I) (x : Space) := spatialOperatorEntries (velocityJacobian e (t,x))
  have hf (t : I) : ContDiff ℝ ∞ (f t) :=
    energyPairMap.contDiff.comp (((hcS t).sub contDiff_const).prodMk (hvS t))
  have hg (t : I) : ContDiff ℝ ∞ (g t) :=
    spatialOperatorEntries.contDiff.comp ((heS t).fderiv_right (m := ∞) (by simp))
  have hB (k : ℕ) : 1 ≤ B k := by
    dsimp only [B,weightedInverseBackgroundSobolevNorm]
    linarith only [norm_nonneg (spatialSobolevTraceSize G (k+2)),norm_nonneg (spatialSobolevTraceSize Γ (k+1)),
      norm_nonneg (spatialSobolevTraceSize E k)]
  have hN (k : ℕ) : 0 < N k := mul_pos (by positivity) (zero_lt_one.trans_le (hB k))
  have hGN (k : ℕ) : ‖spatialSobolevTraceSize G (k+2)‖ ≤ B k := by
    dsimp only [B,weightedInverseBackgroundSobolevNorm]
    linarith only [norm_nonneg (spatialSobolevTraceSize Γ (k+1)),norm_nonneg (spatialSobolevTraceSize E k)]
  have hEN (k : ℕ) : ‖spatialSobolevTraceSize E k‖ ≤ B k := by
    dsimp only [B,weightedInverseBackgroundSobolevNorm]
    linarith only [norm_nonneg (spatialSobolevTraceSize G (k+2)),norm_nonneg (spatialSobolevTraceSize Γ (k+1))]
  have hMain {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (L : AcousticFibre →L[ℝ] F) (hL : ‖L‖ ≤ 1) (k : ℕ) (hkm : k ≤ m)
      (t : I) (j : ℕ) (hj : j ≤ k+1) :
      MemLp (iteratedFDeriv ℝ j (L ∘ f t)) 2 (volume : Measure Space) ∧
        lpNorm (iteratedFDeriv ℝ j (L ∘ f t)) 2 volume ≤ N k := by
    have h₀ := iteratedFDeriv_lpNorm_le_of_smoothSpatialSobolevTrace (hj.trans (Nat.le_succ _))
      L G f hf (fun s l x hl => hG s l x (hl.trans_le (Nat.add_le_add_right hkm 2))) hG₀ t
    have hSize := (mul_le_of_le_one_left (norm_nonneg (spatialSobolevTraceSize G (k+2))) hL).trans (hGN k)
    exact ⟨h₀.1,h₀.2.trans (mul_le_mul (pow_le_pow_right₀ (by norm_num) hj) hSize (by positivity) (by positivity))⟩
  let Lc := WithLp.fstL 2 ℝ ℝ Space
  let Lv := WithLp.sndL 2 ℝ ℝ Space
  have hLc : ‖Lc‖ ≤ 1 := Lc.opNorm_le_bound zero_le_one fun y => by
    simpa only [Lc,WithLp.fstL_apply,one_mul] using WithLp.norm_fst_le (p := 2) (α := ℝ) (β := Space) y
  have hLv : ‖Lv‖ ≤ 1 := Lv.opNorm_le_bound zero_le_one fun y => by
    simpa only [Lv,WithLp.sndL_apply,one_mul] using WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) y
  have hSound (k : ℕ) (hkm : k ≤ m) (t : I) (l : List (Fin 3)) (hl : l.length ≤ k+1) :
      let F := orderedDerivative (l.map axis) (fun x => c (t,x)-1)
      MemLp F 2 (volume : Measure Space) ∧ lpNorm F 2 volume ≤ N k := by
    intro F
    have hNorm := hMain Lc hLc k hkm t l.length hl
    have hCoord := orderedCoordinate_norm_le_iterated ((hcS t).sub contDiff_const) l hNorm.1
    exact ⟨hCoord.1,hCoord.2.trans hNorm.2⟩
  let S (k : ℕ) := 3*K*(1+(2:ℝ)^(k+1)*N b)*N k
  let M (k : ℕ) := ‖spatialMatrixAction‖*N k
  have hResidual (k : ℕ) (hkm : k ≤ m) (t : I) (l : List (Fin 3)) (hl : l.length ≤ k) :
      let F := orderedDerivative (l.map axis) (fderiv ℝ fun x => e (t,x))
      MemLp F 2 (volume : Measure Space) ∧ lpNorm F 2 volume ≤ M k := by
    intro F
    have hMap : spatialMatrixAction ∘ g t = fderiv ℝ (fun x => e (t,x)) := by
      funext x
      apply ContinuousLinearMap.ext
      intro y
      exact spatialMatrixAction_entries_apply (velocityJacobian e (t,x)) y
    have hNorm := iteratedFDeriv_lpNorm_le_of_smoothSpatialSobolevTrace hl spatialMatrixAction E g hg
      (fun s l x hl => hE s l x (hl.trans_le hkm)) hE₀ t
    rw [hMap] at hNorm
    have hDer := (heS t).fderiv_right (m := ∞) (by simp)
    have hCoord := orderedCoordinate_norm_le_iterated hDer l hNorm.1
    refine ⟨hCoord.1,hCoord.2.trans (hNorm.2.trans ?_)⟩
    calc
      _ ≤ (3:ℝ)^(k+1)*(‖spatialMatrixAction‖*B k) :=
        mul_le_mul (pow_le_pow_right₀ (by norm_num) (hl.trans (Nat.le_succ _)))
          (mul_le_mul_of_nonneg_left (hEN k) spatialMatrixAction.opNorm_nonneg) (by positivity) (by positivity)
      _ = M k := by dsimp only [M,N]; ring
  have hEst (k : ℕ) (hbk : b ≤ k) (hkm : k ≤ m) (t : ℝ) (ht : t ∈ I') :
      (∀ j ≤ k+1, MemLp (iteratedFDeriv ℝ j (fun x => v (t,x))) 2 (volume : Measure Space) ∧
        lpNorm (iteratedFDeriv ℝ j (fun x => v (t,x))) 2 volume ≤ N k) ∧
      ∀ l : List (Fin 3), l.length ≤ k →
        let g := orderedDerivative (l.map axis) (fun x => spatialGradient h (t,x))
        let q := orderedDerivative (l.map axis) (fderiv ℝ fun x => e (t,x))
        MemLp g 2 (volume : Measure Space) ∧ lpNorm g 2 volume ≤ S k ∧
          MemLp q 2 (volume : Measure Space) ∧ lpNorm q 2 volume ≤ M k := by
    let s : I := ⟨t,Ioo_subset_Icc_self ht⟩
    refine ⟨fun j hj => hMain Lv hLv k hkm s j hj,?_⟩
    intro l hl
    have hH := hEnthalpy isOpen_Ioo t ht c ((hc.mono hSub).differentiableOn (by norm_num)) (hcS s) b k hb hbk (hN b) (hN k).le
      (hSound k hkm s) (fun l hl => (hSound b hbm s l hl).2) l hl
    exact ⟨hH.1,hH.2,(hResidual k hkm s l hl).1,(hResidual k hkm s l hl).2⟩
  have hS (k : ℕ) : 0 ≤ S k :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK.le)
      (add_nonneg zero_le_one (mul_nonneg (by positivity) (hN b).le))) (hN k).le
  have hM (k : ℕ) : 0 ≤ M k := mul_nonneg spatialMatrixAction.opNorm_nonneg (hN k).le
  obtain ⟨hSmooth,hMeas,U,hU⟩ := hWords v h a hR₀ (hv.mono hSub) (hh.mono hSub)
    (fun t ht => hvS ⟨t,Ioo_subset_Icc_self ht⟩) (fun t ht => hhS ⟨t,Ioo_subset_Icc_self ht⟩) b m hb hbm
    (hN b) (hN m).le (hS b) (hS m) (hM b) (hM m)
    (fun t ht => heS ⟨t,Ioo_subset_Icc_self ht⟩) hDecay (fun t ht => ⟨hEst b le_rfl hbm t ht,hEst m hbm le_rfl t ht⟩)
  have hScale (k : ℕ) :
      C*((2:ℝ)^k*W k*(M k+S k+(1+2*N b)*N k)) = D k*N k := by
    dsimp only [M,S,D]
    ring
  have hConstant := hCost hP hR ha (hN b).le hLow
  refine ⟨hSmooth,hMeas,U,?_⟩
  intro i j t htInterior
  have ht := hU i j t htInterior
  refine ⟨ht.1,ht.2.1,fun k hk => ((ht.2.2.1 k hk).trans_eq (hScale b)).trans hConstant.1,
    fun k hk => ((ht.2.2.2 k hk).trans_eq (hScale m)).trans ?_⟩
  calc
    D m*N m = (D m*(3:ℝ)^(m+1))*B m := by dsimp only [N]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hConstant.2 m) (zero_le_one.trans (hB m))

end ChaplyginBlowup.Acoustic
