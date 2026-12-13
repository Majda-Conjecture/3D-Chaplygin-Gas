import ChaplyginBlowup.AcousticFeedbackTimeL2Budget
import ChaplyginBlowup.FiniteSpatialMultiplierTameNorm

/-! Finite-order feedback commutator bounds on the actual time slices.
The high coefficient norm multiplies only the fixed low field norm. -/
noncomputable section
open Set Filter Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

private theorem exists_fixedFeedbackDerivativeBound (a : ℝ) {R : ℝ} (hR : 0 < R)
    (M : Space →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre) :
    let Q₀ := M ∘ conjugatingLogGradient a R
    ContDiff ℝ ∞ Q₀ ∧ ∃ B : List Space → ℝ,
      (∀ l x, ‖orderedDerivative l Q₀ x‖ ≤ B l) ∧
      ∀ m (I : List (Fin 3)), I.length ≤ m → B (I.map axis) ≤
        ‖M‖*(|a| * (max 1 (R⁻¹))^(m+1)*(2:ℝ)^((m+1)^2)) := by
  intro Q₀
  have hg := conjugatingLogGradient_contDiff a hR
  obtain ⟨b,hb,hunit⟩ := orderedDerivative_conjugatingLogGradient_uniform_bound a hR
  refine ⟨M.contDiff.comp hg,fun l => ‖M‖*b l,?_,?_⟩
  · intro l x
    rw [show orderedDerivative l Q₀ x = M (orderedDerivative l (conjugatingLogGradient a R) x) from
      orderedDerivative_map isOpen_univ l M hg.contDiffOn (mem_univ x)]
    exact (M.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb l x) (norm_nonneg _))
  · intro m I hI
    have hDir : ∀ d ∈ I.map axis, ‖d‖ ≤ 1 := by
      intro d hd
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hd
      simp [axis,PiLp.norm_single]
    change ‖M‖ * b (I.map axis) ≤ _
    rw [hunit _ hDir,List.length_map]
    exact mul_le_mul_of_nonneg_left (conjugatingLogGradient_coordinate_growth_le a hR hI) (norm_nonneg M)

set_option maxHeartbeats 12000000 in
theorem exists_tame_finiteWeightedFeedbackComm_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : OrthonormalBasis ι ℝ AcousticFibre) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (I : List (Fin 3)) (b : ℕ), let m := I.length
    4 ≤ b → b < m →
    ∀ {a R : ℝ}, 0 < R → ∀ (M : Space →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre)
      {Q : Space → AcousticFibre →L[ℝ] AcousticFibre} (_hQ : ContDiff ℝ ∞ Q)
      (L : List Space → EnergySpace →L[ℝ] EnergySpace),
    (∀ l : List Space, l.length ≤ m → ∀ u : EnergySpace,
      (L l u : Space → AcousticFibre) =ᵐ[volume]
        fun x => orderedDerivative l Q x (u x)) →
    ∀ (U : List Space → EnergySpace),
    HasSpatialWeakDerivativesTo (m-1) U →
    let A (l : List Space) := orderedDerivative l
      (fun x => hilbertOperatorEntries B (Q x-M (conjugatingLogGradient a R x)))
    (∀ l : List Space, l.length ≤ m → MemLp (A l) 2 (volume : Measure Space)) →
    ∀ {A₀ U₀ A₁ U₁ : ℝ}, 0 < A₀ → 0 < U₀ →
    (∀ l : List (Fin 3), l.length ≤ b → lpNorm (A (l.map axis)) 2 volume ≤ A₀) →
    (∀ k ≤ b, spatialWordMaximum U k ≤ U₀) →
    (∀ l : List (Fin 3), l.length ≤ m → lpNorm (A (l.map axis)) 2 volume ≤ A₁) →
    (∀ k ≤ m-1, spatialWordMaximum U k ≤ U₁) →
    ‖spatialWeakCommutator L U (I.map axis)‖ ≤
      (2:ℝ)^m*(C*‖hilbertMatrixAction B‖*max (A₁*U₀) (A₀*U₁))+
      (2:ℝ)^m*(‖M‖*(|a| * (max 1 (R⁻¹))^(m+1)*(2:ℝ)^((m+1)^2)))*U₁ := by
  obtain ⟨C,hC,hComm⟩ := exists_tame_finiteSpatialMultiplier_commutator_norm B
  refine ⟨C,hC,?_⟩
  intro I b m hb hbm a R hR M Q hQ L hL U hU A hMem A₀ U₀ A₁ U₁ hA₀ hU₀ hLow huLow hHi huHi
  obtain ⟨hQ₀,b₀,hb₀,hCount⟩ := exists_fixedFeedbackDerivativeBound a hR M
  let L₀ := spatialOrderedMultiplier hQ₀ b₀ hb₀
  exact hComm I b hb hbm hQ hQ₀ L L₀ hL
    (fun l _ u => spatialCoefficientL2_ae _ u) U hU hMem hA₀ hU₀ hLow huLow hHi huHi
    (by positivity) (fun J _ hJ =>
      (spatialOrderedMultiplier_norm_le hQ₀ b₀ hb₀ _).trans (hCount m J hJ))

set_option maxHeartbeats 15500000 in
theorem exists_tame_finiteAcousticFeedback_timeL2Comm_budget
    {ι : Type*} [Fintype ι] [DecidableEq ι] (B : OrthonormalBasis ι ℝ AcousticFibre) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T a R : ℝ} (_hR : 0 < R) {n b : ℕ} (_hb : 4 ≤ b) (I : List (Fin 3)),
    let m := I.length
    b < m → m ≤ n →
    ∀ (M : Space →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre)
      (Q : ℝ → Space → AcousticFibre →L[ℝ] AcousticFibre)
      (_hQ : ∀ t, ContDiff ℝ ∞ (Q t))
      (Aop : ℝ → List Space → EnergySpace →L[ℝ] EnergySpace),
    (∀ t (l : List Space), l.length ≤ n → ∀ u : EnergySpace,
      (Aop t l u : Space → AcousticFibre) =ᵐ[volume]
        fun x => orderedDerivative l (Q t) x (u x)) →
    ∀ (U : List Space → TimeL2 T EnergySpace),
    HasTimeL2SpatialWeakDerivativesTo n U →
    ∀ {B₀ B₁ : ℝ}, 0 < B₀ → 0 ≤ B₁ →
    (∀ᵐ t ∂timeMeasure T,
      let d (l : List Space) := orderedDerivative l
        (fun x => hilbertOperatorEntries B (Q t x-M (conjugatingLogGradient a R x)))
      (∀ l : List Space, l.length ≤ m → MemLp (d l) 2 (volume : Measure Space)) ∧
      (∀ J : List (Fin 3), J.length ≤ b → lpNorm (d (J.map axis)) 2 volume ≤ B₀) ∧
      ∀ J : List (Fin 3), J.length ≤ m → lpNorm (d (J.map axis)) 2 volume ≤ B₁) →
    let D := ‖M‖*(|a| * (max 1 (R⁻¹))^(m+1)*(2:ℝ)^((m+1)^2))
    ∃ g : TimeL2 T ℝ,
      (∀ᵐ t ∂timeMeasure T,
        ‖spatialWeakCommutator (Aop t)
          (fun j => U j t) (I.map axis)‖ ≤ ‖g t‖) ∧
      ‖g‖ ≤ ((2:ℝ)^m*C*‖hilbertMatrixAction B‖*B₁)*‖timeSpatialWordControl U b‖+
        ((2:ℝ)^m*(C*‖hilbertMatrixAction B‖*B₀+D))*‖timeSpatialWordControl U (m-1)‖ := by
  obtain ⟨C,hC,hComm⟩ := exists_tame_finiteWeightedFeedbackComm_bound B
  refine ⟨C,hC,?_⟩
  intro T a R hR n b hb I m hbm hmn M Q hQ Aop hRep U hU B₀ B₁ hB₀ hB₁ hCoeff D
  let K := (2:ℝ)^m*C*‖hilbertMatrixAction B‖
  let A := K*B₁
  let E := (2:ℝ)^m*(C*‖hilbertMatrixAction B‖*B₀+D)
  let x := timeSpatialWordControl U b
  let y := timeSpatialWordControl U (m-1)
  let g : TimeL2 T ℝ := A • x+E • y
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hA : 0 ≤ A := mul_nonneg hK hB₁
  have hE : 0 ≤ E := by dsimp only [E,D]; positivity
  refine ⟨g,?_,?_⟩
  · filter_upwards [hCoeff,hU.coordinateSlices,timeSpatialWordControl_dominates U b,
      timeSpatialWordControl_dominates U (m-1),Lp.coeFn_add (A • x) (E • y),
      Lp.coeFn_smul A x,Lp.coeFn_smul E y] with t hB hcoord hx hy hsum hxMul hyMul
    let W (l : List Space) := coordinateJetEvaluation l (fun J : List (Fin 3) => U (J.map axis) t)
    let L := Aop t
    have hAxis (J : List (Fin 3)) : W (J.map axis) = U (J.map axis) t :=
      coordinateJetEvaluation_map_axis J _
    have hWords (j : ℕ) : spatialWordMaximum W j = spatialWordMaximum (fun l => U l t) j := by
      simp only [spatialWordMaximum,hAxis]
    have hWeak : HasSpatialWeakDerivativesTo (m-1) W := by
      intro l e hl
      exact coordinateJetEvaluation_finiteWeakDerivative _ (fun j hj i =>
        hcoord j (hj.trans_le ((Nat.sub_le _ _).trans hmn)) i) l hl e
    have hEq : spatialWeakCommutator L (fun j => U j t) (I.map axis) =
        spatialWeakCommutator L W (I.map axis) := by
      simp only [spatialWeakCommutator,commutatorPartitions_map,List.map_map,Function.comp_def,hAxis]
    have hg : g t = A*x t+E*y t := by
      change g t = (A • x) t+(E • y) t at hsum
      rw [hsum,show (A • x) t = A • x t from hxMul,show (E • y) t = E • y t from hyMul]; rfl
    rw [hg,Real.norm_of_nonneg (add_nonneg (mul_nonneg hA hx.1) (mul_nonneg hE hy.1)),hEq]
    apply le_of_forall_pos_le_add
    intro ε hε
    let δ := ε/(1+A)
    have hδ : 0 < δ := div_pos hε (by linarith)
    have hWordBound := hComm I b hb hbm (a := a) hR M (hQ t) (Aop t)
      (fun l hl u => hRep t l (hl.trans hmn) u) W hWeak hB.1
      hB₀ (add_pos_of_nonneg_of_pos hx.1 hδ) hB.2.1
      (fun j hj => (hWords j).trans_le ((hx.2 j hj).trans (le_add_of_nonneg_right hδ.le)))
      hB.2.2 (fun j hj => (hWords j).trans_le (hy.2 j hj))
    have hMax : max (B₁*(x t+δ)) (B₀*y t) ≤ B₁*(x t+δ)+B₀*y t :=
      max_le (le_add_of_nonneg_right (mul_nonneg hB₀.le hy.1))
        (le_add_of_nonneg_left (mul_nonneg hB₁ (add_nonneg hx.1 hδ.le)))
    have hSmall : A*δ ≤ ε := calc
      _ ≤ (1+A)*δ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hδ.le
      _ = ε := by dsimp only [δ]; field_simp [show 1+A ≠ 0 by linarith]
    calc
      _ ≤ _ := hWordBound
      _ ≤ (2:ℝ)^m*(C*‖hilbertMatrixAction B‖*(B₁*(x t+δ)+B₀*y t))+
          (2:ℝ)^m*D*y t :=
        add_le_add (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hMax (by positivity)) (by positivity)) le_rfl
      _ = (A*x t+E*y t)+A*δ := by dsimp only [A,E,K]; ring
      _ ≤ _ := add_le_add le_rfl hSmall
  · simpa only [g,norm_smul,Real.norm_of_nonneg hA,Real.norm_of_nonneg hE] using
      norm_add_le (A • x) (E • y)

end ChaplyginBlowup.Acoustic
