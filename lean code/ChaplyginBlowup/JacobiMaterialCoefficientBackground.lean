import ChaplyginBlowup.ChaplyginEnthalpySobolev
import ChaplyginBlowup.JacobiMaterialCoefficientJets
import ChaplyginBlowup.SmoothBackgroundSobolevTrace
import ChaplyginBlowup.WeightedInversePhysicalNorm
import ChaplyginBlowup.SpatialCoefficientTraceContinuity

/-! Obtain the \(G_0\) material coefficient jets from the actual
background norm in the order estimate. In particular, the residual
input is the spatial derivative of the physical momentum residual. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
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
theorem exists_jacobiMaterialCoefficients_weakWords_of_background (b a₀ : ℕ) (hb : 4 ≤ b)
    (orderPower : ℕ := 4) (hOrder : 2 ≤ orderPower := by decide) :
    ∃ dFixed dHigh : ℕ,
    ∀ {T P : ℝ}, 2 ≤ P → ∀ {O : Set SpaceTime}, IsOpen O → Icc 0 T ×ˢ (univ : Set Space) ⊆ O →
    ∀ (c : SpaceTime → ℝ) (v : SpaceTime → Space),
    ContDiffOn ℝ ∞ c O → ContDiffOn ℝ ∞ v O →
    let ρ (z : SpaceTime) := (c z)⁻¹
    let e := momentumResidual ρ v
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
  obtain ⟨C,hC,hWords⟩ := exists_jacobiMaterialCoefficients_timeWords
  obtain ⟨K,hK,hEnthalpy⟩ := exists_chaplyginEnthalpyGradient_wordLp_bound
  obtain ⟨dFixed,dHigh,hCost⟩ :=
    materialCoefficient_orderCost b a₀ C K ‖spatialMatrixAction‖ hC.le hK.le
      spatialMatrixAction.opNorm_nonneg orderPower hOrder
  refine ⟨dFixed,dHigh,?_⟩
  intro T P hP O hO hSlab c v hc hv ρ e hDecay m hbm G Γ E hG hE hG₀ hE₀ a R hR ha B N hLow A
  let W (k : ℕ) := (1+|a|)*(max 1 (R⁻¹))^(k+2)*(2:ℝ)^((k+2)^2+k)
  let D (k : ℕ) := C*(2:ℝ)^k*W k*(‖spatialMatrixAction‖+3*K*(1+(2:ℝ)^(k+1)*N b)+(1+2*N b))
  have hR₀ := zero_lt_one.trans_le hR
  let I := Icc (0:ℝ) T
  let I' := Ioo (0:ℝ) T
  let O' := I' ×ˢ (univ : Set Space)
  have hSub : O' ⊆ O := fun z hz => hSlab ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  let h := chaplyginEnthalpy ρ
  have hh : ContDiffOn ℝ ∞ h O := by
    have heq : h = fun z => (1-(c z)^2)/2 := funext fun z => by simp only [h,ρ,chaplyginEnthalpy,inv_inv]
    rw [heq]
    exact (contDiffOn_const.sub (hc.pow 2)).div_const 2
  have he : ContDiffOn ℝ ∞ e O :=
    (materialDerivative_contDiffOn hO hv hv).add (spatialGradient_contDiffOn hO hh)
  have hSlice {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {u : SpaceTime → F} (hu : ContDiffOn ℝ ∞ u O) (t : I) : ContDiff ℝ ∞ (fun x => u (t,x)) :=
    contDiffOn_univ.mp (hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ =>
      hSlab ⟨t.property,mem_univ x⟩))
  let f (t : I) (x : Space) := energyPairMap (c (t,x)-1,v (t,x))
  let g (t : I) (x : Space) := spatialOperatorEntries (velocityJacobian e (t,x))
  have hf (t : I) : ContDiff ℝ ∞ (f t) :=
    energyPairMap.contDiff.comp (((hSlice hc t).sub contDiff_const).prodMk (hSlice hv t))
  have hg (t : I) : ContDiff ℝ ∞ (g t) :=
    spatialOperatorEntries.contDiff.comp (hSlice (velocityJacobian_contDiffOn hO he) t)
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
    have hCoord := orderedCoordinate_norm_le_iterated ((hSlice hc t).sub contDiff_const) l hNorm.1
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
    have hDer := (hSlice he t).fderiv_right (m := ∞) (by simp)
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
    have hH := hEnthalpy isOpen_Ioo t ht c (hc.mono hSub) b k hb hbk (hN b) (hN k).le
      (hSound k hkm s) (fun l hl => (hSound b hbm s l hl).2) l hl
    exact ⟨hH.1,hH.2,(hResidual k hkm s l hl).1,(hResidual k hkm s l hl).2⟩
  have hS (k : ℕ) : 0 ≤ S k :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK.le)
      (add_nonneg zero_le_one (mul_nonneg (by positivity) (hN b).le))) (hN k).le
  have hM (k : ℕ) : 0 ≤ M k := mul_nonneg spatialMatrixAction.opNorm_nonneg (hN k).le
  obtain ⟨hMeas,U,hU⟩ := hWords v h a hR₀ (hv.mono hSub) (hh.mono hSub) b m hb hbm
    (hN b) (hN m).le (hS b) (hS m) (hM b) (hM m)
    hDecay (fun t ht => ⟨hEst b le_rfl hbm t ht,hEst m hbm le_rfl t ht⟩)
  have hScale (k : ℕ) :
      C*((2:ℝ)^k*W k*(M k+S k+(1+2*N b)*N k)) = D k*N k := by
    dsimp only [M,S,D]
    ring
  have hConstant := hCost hP hR ha (hN b).le hLow
  refine ⟨hMeas,U,?_⟩
  intro i j t htInterior
  have ht := hU i j t htInterior
  refine ⟨ht.1,ht.2.1,fun k hk => ((ht.2.2.1 k hk).trans_eq (hScale b)).trans hConstant.1,
    fun k hk => ((ht.2.2.2 k hk).trans_eq (hScale m)).trans ?_⟩
  calc
    D m*N m = (D m*(3:ℝ)^(m+1))*B m := by dsimp only [N]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hConstant.2 m) (zero_le_one.trans (hB m))


set_option maxHeartbeats 24000000 in
/-- Representatives of DC and Dg used by the distributional formula for G₀.
They agree with the physical coefficients in the open time slab. The cutoff
outside that slab makes all-time multiplier statements depend only on the given
background. The fixed bound includes b+1 for estimating G₀ itself at b. -/
theorem exists_regularJacobiMaterialCoefficient_slab (b a₀ : ℕ) (hb : 5 ≤ b) :
    ∃ dFixed d : ℕ, ∀ {T P a R : ℝ} (hT : 0 < T), 2 ≤ P → 1 ≤ R → |a| ≤ (3:ℝ)/2 →
    ∀ {O : Set SpaceTime}, IsOpen O → Icc 0 T ×ˢ (univ : Set Space) ⊆ O →
    ∀ (c : SpaceTime → ℝ) (v : SpaceTime → Space), ContDiffOn ℝ ∞ c O → ContDiffOn ℝ ∞ v O →
    let e := momentumResidual (fun z => (c z)⁻¹) v
    (∀ t ∈ Ioo 0 T, Tendsto (fun x => e (t,x)) (cocompact Space) (𝓝 0)) →
    ∀ (G : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ k t, HasSpatialWeakDerivativesTo k (fun l => G l t)) →
    (∀ k t, HasSpatialWeakDerivativesTo k (fun l => E l t)) →
    (∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (E [] t : Space → SpatialMatrixEntries) =ᵐ[volume] fun x =>
      spatialOperatorEntries (velocityJacobian e (t,x))) →
    let B (k : ℕ) := weightedInverseBackgroundSobolevNorm k G Γ E
    (3:ℝ)^(b+3)*B (b+2) ≤ P^a₀ →
    let raw (i : Fin 3) (j : Bool × Fin 3) (t : ℝ) (x : Space) :=
      let f := jacobiBesselValueCoefficient a R v i j
      Complex.ofReal (directional (1,0) f (t,x))+∑ k : Fin 3,
        partialCoeff (axis k) (fun y => (f (t,y) : ℂ)) x*(v (t,x) k : ℂ)
    let A (i : Fin 3) (j : Bool × Fin 3) (t : ℝ) : Space → ℂ :=
      if t ∈ Ioo 0 T then raw i j t else 0
    (∀ᵐ t ∂timeMeasure T, ∀ i j, A i j t = raw i j t) ∧
    (∀ i j t, ContDiff ℝ ∞ (A i j t) ∧ boundedSobolevCoefficient 0 (A i j t)) ∧
    ∃ s : Fin 3 → (Bool × Fin 3) → List Space → ℝ,
      (∀ i j t l x, ‖orderedDerivative l (A i j t) x‖ ≤ s i j l) ∧
      (∀ i j l, AEStronglyMeasurable (fun z : SpaceTime => orderedDerivative l (A i j z.1) z.2)
        ((timeMeasure T).prod (volume : Measure Space))) ∧
      ∀ n : ℕ, b ≤ n → ∃ U : Fin 3 → (Bool × Fin 3) → ℝ → List Space → HilbertSpatialL2 ℂ,
        ∀ i j, ∀ᵐ t ∂timeMeasure T,
          (∀ l : List Space, l.length ≤ n+1 → (U i j t l : Space → ℂ) =ᵐ[volume] orderedDerivative l (A i j t)) ∧
          HasSpatialWeakDerivativesTo (n+1) (U i j t) ∧
          (∀ k ≤ b+1, spatialWordMaximum (U i j t) k ≤ P^dFixed) ∧
          (∀ k ≤ n+1, spatialWordMaximum (U i j t) k ≤
            P^(d*(n+2))*Real.exp ((d:ℝ)*((n:ℝ)+2)^3)*B (n+1)) := by
  obtain ⟨dFixed,d,hBounds⟩ := exists_jacobiMaterialCoefficients_weakWords_of_background (b+1) a₀ (by omega) 3 (by decide)
  obtain ⟨S,hS,hSup⟩ := exists_smoothHilbert_wordSupBound (K := ℂ)
  refine ⟨dFixed,d,?_⟩
  intro T P a R hT hP hR ha O hO hSO c v hc hv e hDecay G Γ E hG hE hG₀ hE₀ B hBase raw A
  let I := Ioo (0:ℝ) T
  let V := I ×ˢ (univ : Set Space)
  have hV : IsOpen V := isOpen_Ioo.prod isOpen_univ
  have hSub : V ⊆ O := fun z hz => hSO ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  have hB (j : ℕ) : 0 ≤ B j := by dsimp only [B,weightedInverseBackgroundSobolevNorm]; positivity
  have hLow : (3:ℝ)^(b+1+1)*B (b+1) ≤ P^a₀ :=
    (mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega : b+1+1 ≤ b+3))
      (weightedInverseBackgroundSobolevNorm_monotone G Γ E (Nat.le_succ (b+1))) (hB _) (by positivity)).trans hBase
  have hGet (m : ℕ) (hm : b+1 ≤ m) := hBounds hP hO hSO c v hc hv hDecay m hm G Γ E
    (hG (m+2)) (hE m) hG₀ hE₀ a hR ha hLow
  choose U hU using fun m hm => (hGet m hm).2
  let cap (m : ℕ) := P^(d*(m+1))*Real.exp ((d:ℝ)*((m:ℝ)+1)^3)*B m
  have hA (i : Fin 3) (j : Bool × Fin 3) (t : ℝ) (ht : t ∈ I) : A i j t = raw i j t := if_pos ht
  have outside (i : Fin 3) (j : Bool × Fin 3) {t : ℝ} (ht : t ∉ I) :
      A i j t = fun _ : Space => (0:ℂ) := by
    change (if t ∈ I then raw i j t else 0) = _
    rw [if_neg ht] <;> rfl
  have hSmooth (i : Fin 3) (j : Bool × Fin 3) (t : ℝ) : ContDiff ℝ ∞ (A i j t) := by
    by_cases ht : t ∈ I
    · let f := jacobiBesselValueCoefficient a R v i j
      have hf := jacobiBesselValueCoefficient_contDiffOn_cylinder isOpen_Ioo.uniqueDiffOn
        (hv.mono hSub) a (zero_lt_one.trans_le hR) i j
      have hD := Complex.ofRealCLM.contDiff.comp_contDiffOn (materialDerivative_contDiffOn hV (hv.mono hSub) hf)
      have hId : raw i j t = (fun x => Complex.ofReal (materialDerivative v f (t,x))) :=
        funext (jacobiBesselMaterialCoefficient_eq isOpen_Ioo ht (hv.mono hSub) a (zero_lt_one.trans_le hR) i j)
      rw [hA i j t ht,hId]
      exact contDiffOn_univ.mp (hD.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun x _ => ⟨ht,mem_univ x⟩))
    · rw [outside i j ht]
      exact contDiff_const
  let m (k : ℕ) := max (b+1) (k+2)
  let C (k : ℕ) := S*∑ _ : Fin 3, (cap (m k)+2*cap (m k)+cap (m k))
  have hC (i : Fin 3) (j : Bool × Fin 3) (l : List (Fin 3)) (t : ℝ) (x : Space) :
      ‖orderedDerivative (l.map axis) (A i j t) x‖ ≤ C l.length := by
    let k := m l.length
    have hbk : b+1 ≤ k := le_max_left _ _
    have hl : l.length+2 ≤ k := le_max_right _ _
    have hCap : 0 ≤ cap k := mul_nonneg (mul_nonneg (pow_nonneg (zero_le_two.trans hP) _) (Real.exp_pos _).le) (hB _)
    by_cases ht : t ∈ I
    · let u := U k hbk i j t
      have hJet := hU k hbk i j t ht
      have hRep (d : List Space) (hd : d.length ≤ k) : (u d : Space → ℂ) =ᵐ[volume]
          orderedDerivative d (A i j t) := by rw [hA i j t ht]; exact hJet.1 d hd
      have hNorm (w : List (Fin 3)) (hw : w.length ≤ k) : ‖u (w.map axis)‖ ≤ cap k := by
        have h := (norm_weakWord_le_maximum u w.get).trans (hJet.2.2.2 w.length hw)
        simpa only [List.ofFn_get] using h
      have hBound := hSup (fun w => orderedDerivative w (A i j t)) u k
        (fun w => contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ w (hSmooth i j t).contDiffOn))
        (fun _ _ _ => rfl) hRep (l.map axis) (by simpa only [List.length_map] using hl) x
      apply hBound.trans
      apply mul_le_mul_of_nonneg_left _ hS.le
      apply Finset.sum_le_sum
      intro idx _
      exact add_le_add (add_le_add (hNorm l (by omega))
        (mul_le_mul_of_nonneg_left (hNorm (idx::l) (by simp only [List.length_cons]; omega)) (by norm_num)))
        (hNorm (idx::idx::l) (by simp only [List.length_cons]; omega))
    · rw [outside i j ht,orderedDerivative_zero]
      simpa only [Pi.zero_apply,norm_zero] using
        (show (0:ℝ) ≤ C l.length by
          apply mul_nonneg hS.le
          apply Finset.sum_nonneg
          intro _ _
          exact add_nonneg (add_nonneg hCap (mul_nonneg (by norm_num) hCap)) hCap)
  choose s hs _ using fun i j => exists_uniformSpatialDerivativeCaps_of_coordinateCap (hSmooth i j) C (hC i j)
  refine ⟨(ae_timeInterior T).mono (fun t ht i j => hA i j t ht),?_,s,hs,?_,?_⟩
  · intro i j t
    refine ⟨hSmooth i j t,boundedSobolevCoefficient_of_uniform_derivatives (hSmooth i j t) ?_ 0⟩
    intro k
    exact ⟨∑ w : Fin k → Fin 3, s i j ((List.ofFn w).map axis),fun x =>
      (norm_iteratedFDeriv_le_sum_coordinateWord k (hSmooth i j t) x).trans
        (Finset.sum_le_sum fun w _ => hs i j t _ x)⟩
  · intro i j l
    apply ((hGet (b+1) le_rfl).1 i j l).congr
    rw [← slabVolume_eq_prod T]
    filter_upwards [ae_restrict_mem (μ := (volume : Measure SpaceTime)) hV.measurableSet] with z hz
    change orderedDerivative l (raw i j z.1) z.2 = orderedDerivative l (A i j z.1) z.2
    rw [hA i j z.1 hz.1]
  · intro n hbn
    refine ⟨U (n+1) (Nat.succ_le_succ hbn),fun i j => ?_⟩
    filter_upwards [ae_timeInterior T] with t ht
    rw [hA i j t ht]
    have h := hU (n+1) (Nat.succ_le_succ hbn) i j t ht
    refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
    intro w hw
    have eCast : ((n+1:ℕ):ℝ)+1 = (n:ℝ)+2 := by push_cast; ring
    simpa only [B,eCast] using h.2.2.2 w hw

end ChaplyginBlowup.Acoustic
