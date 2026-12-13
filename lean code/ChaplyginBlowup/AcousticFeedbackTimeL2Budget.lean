import ChaplyginBlowup.AcousticFixedFeedback
import ChaplyginBlowup.FiniteSpatialCoordinateJets
import ChaplyginBlowup.SpatialCoefficientSupBound
import ChaplyginBlowup.SpatialWordTimeControl
import ChaplyginBlowup.TimeL2ContinuousSpatialMultiplier

/-! Integrate the acoustic feedback commutator on the same time
    slices as the kinetic variables. The top coefficient norm only
    multiplies the fixed low norm of the field. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 12000000 in
theorem continuous_spatialOrderedMultiplier_of_coefficientJets
    {T : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (B : OrthonormalBasis ι ℝ E)
    (A : Icc (0:ℝ) T → Space → E →L[ℝ] E)
    (A₀ : Space → E →L[ℝ] E) (hA₀ : ContDiff ℝ ∞ A₀)
    (hA : ∀ t, ContDiff ℝ ∞ (A t)) (b : List Space → ℝ)
    (hb : ∀ t l x, ‖orderedDerivative l (A t) x‖ ≤ b l)
    (l : List Space)
    (U : List Space → Trace T (HilbertSpatialL2 (EuclideanSpace ℝ (ι × ι))))
    (hU : ∀ k : List Space, k.length ≤ l.length+2 → ∀ t,
      (U k t : Space → EuclideanSpace ℝ (ι × ι)) =ᵐ[volume]
        orderedDerivative k (fun x => hilbertOperatorEntries B (A t x-A₀ x))) :
    Continuous (fun t => spatialOrderedMultiplier (hA t) b (hb t) l) := by
  obtain ⟨C,hC,hSup⟩ := exists_twoDerivative_spatialCoefficient_sup_bound
    (E := EuclideanSpace ℝ (ι × ι))
  apply continuous_spatialOrderedMultiplier_of_spatialModulus A hA b hb l
  intro s ε hε
  let Q (t : Icc (0:ℝ) T) (k : List Space) := ‖U k t-U k s‖
  let S (t : Icc (0:ℝ) T) := ‖hilbertMatrixAction B‖ *
    (C*∑ i : Fin 3, (Q t l+2*Q t (axis i::l)+Q t (axis i::axis i::l)))
  have hQ (k : List Space) : Continuous (fun t => Q t k) :=
    (((U k).continuous).sub continuous_const).norm
  have hS : Continuous S := continuous_const.mul (continuous_const.mul
    (continuous_finsetSum _ fun i _ =>
      ((hQ l).add (continuous_const.mul (hQ (axis i::l)))).add (hQ (axis i::axis i::l))))
  have hS₀ : S s = 0 := by simp [S,Q]
  have hSpos (t) : 0 ≤ S t := by dsimp only [S,Q]; positivity
  have hAt : ContinuousAt S s := hS.continuousAt
  obtain ⟨δ,hδ,hNear⟩ := Metric.continuousAt_iff.mp hAt ε hε
  refine ⟨δ,hδ,fun t ht => Eventually.of_forall fun x => ?_⟩
  have hSmall : S t < ε := by
    simpa only [Real.dist_eq,hS₀,sub_zero,abs_of_nonneg (hSpos t)] using hNear ht
  apply le_trans _ hSmall.le
  let F (u : Icc (0:ℝ) T) (y : Space) := hilbertOperatorEntries B (A u y-A₀ y)
  let f (y : Space) := hilbertOperatorEntries B (A t y-A s y)
  have hF (u) : ContDiff ℝ ∞ (F u) :=
    (hilbertOperatorEntries B).contDiff.comp ((hA u).sub hA₀)
  have hf : ContDiff ℝ ∞ f := (hilbertOperatorEntries B).contDiff.comp ((hA t).sub (hA s))
  have hDiff : f = fun y => F t y-F s y := by
    funext y
    change hilbertOperatorEntries B (A t y-A s y) =
      hilbertOperatorEntries B (A t y-A₀ y)-hilbertOperatorEntries B (A s y-A₀ y)
    rw [← map_sub,show (A t y-A₀ y)-(A s y-A₀ y) = A t y-A s y by abel]
  have hRep (k : List Space) (hk : k.length ≤ l.length+2) :
      ((U k t-U k s : HilbertSpatialL2 (EuclideanSpace ℝ (ι × ι))) :
        Space → EuclideanSpace ℝ (ι × ι)) =ᵐ[volume] orderedDerivative k f := by
    rw [hDiff]
    filter_upwards [hU k hk t,hU k hk s,Lp.coeFn_sub (U k t) (U k s)] with y ht' hs' he
    change (U k t-U k s) y = _
    rw [show (U k t-U k s) y = U k t y-U k s y from he,ht',hs',
      orderedDerivative_sub isOpen_univ k (hF t).contDiffOn (hF s).contDiffOn (mem_univ y)]
  let g := orderedDerivative l f
  have hg : ContDiff ℝ ∞ g :=
    contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l hf.contDiffOn)
  have hWord (J : List (Fin 3)) (hJ : J.length ≤ 2) :=
    show ((U (J.map axis++l) t-U (J.map axis++l) s :
      HilbertSpatialL2 (EuclideanSpace ℝ (ι × ι))) : Space → EuclideanSpace ℝ (ι × ι)) =ᵐ[volume]
      Sobolev.coordinateJet g J from by
      simpa only [Sobolev.coordinateJet,g,orderedDerivative_append_eq] using
        hRep (J.map axis++l) (by simp only [List.length_append,List.length_map]; omega)
  have hL (J : List (Fin 3)) (hJ : J.length ≤ 2) :
      MemLp (Sobolev.coordinateJet g J) 2 (volume : Measure Space) :=
    (Lp.memLp _).ae_eq (hWord J hJ)
  have hNorm (J : List (Fin 3)) (hJ : J.length ≤ 2) :
      lpNorm (Sobolev.coordinateJet g J) 2 volume = Q t (J.map axis++l) := by
    symm
    rw [show Q t (J.map axis++l) = ‖U (J.map axis++l) t-U (J.map axis++l) s‖ from rfl,
      Lp.norm_def,eLpNorm_congr_ae (hWord J hJ),toReal_eLpNorm (hL J hJ).1]
  have hBound : ‖g x‖ ≤ C*∑ i : Fin 3, (Q t l+2*Q t (axis i::l)+Q t (axis i::axis i::l)) := by
    have hN₀ : lpNorm g 2 volume = Q t l := hNorm [] (by simp)
    have hN₁ (i : Fin 3) : lpNorm (Sobolev.coordinateJet g [i]) 2 volume =
        Q t (axis i::l) := hNorm [i] (by simp)
    have hN₂ (i : Fin 3) : lpNorm (Sobolev.coordinateJet g [i,i]) 2 volume =
        Q t (axis i::axis i::l) := hNorm [i,i] (by simp)
    simpa only [hN₀,hN₁,hN₂] using hSup hg (hL [] (by simp))
      (fun i => hL [i] (by simp)) (fun i => hL [i,i] (by simp)) x
  let K := orderedDerivative l (A t) x-orderedDerivative l (A s) x
  have hK : hilbertOperatorEntries B K = g x := by
    symm
    change orderedDerivative l f x = _
    rw [show orderedDerivative l f x = hilbertOperatorEntries B
      (orderedDerivative l (fun y => A t y-A s y) x) from
        orderedDerivative_map isOpen_univ l (hilbertOperatorEntries B)
          ((hA t).sub (hA s)).contDiffOn (mem_univ x),
      orderedDerivative_sub isOpen_univ l (hA t).contDiffOn (hA s).contDiffOn (mem_univ x)]
  have hAct : hilbertMatrixAction B (g x) = K := by
    rw [← hK]
    exact ContinuousLinearMap.ext (hilbertMatrixAction_entries_apply B K)
  change ‖K‖ ≤ S t
  rw [← hAct]
  exact ((hilbertMatrixAction B).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hBound (norm_nonneg _))

/-- The coefficient can be differentiated through the full word. Every field
in the resulting strictly lower commutator uses at most the preceding order. -/
theorem acousticFeedback_timeL2Comm_domination_of_preceding_order {T D : ℝ} (hD : 0 ≤ D)
    (b : ℕ) (I : List (Fin 3)) (hI : I.length ≤ b+1)
    (A : ℝ → List Space → EnergySpace →L[ℝ] EnergySpace)
    (U : List Space → TimeL2 T EnergySpace)
    (hA : ∀ᵐ t ∂timeMeasure T, ∀ J : List (Fin 3), J ≠ [] → J.length ≤ I.length → ‖A t (J.map axis)‖ ≤ D) :
    ∃ g : TimeL2 T ℝ, (∀ᵐ t ∂timeMeasure T,
      ‖spatialWeakCommutator (A t) (fun j => U j t) (I.map axis)‖ ≤ ‖g t‖) ∧
      ‖g‖ = (2:ℝ)^I.length*D*‖timeSpatialWordControl U b‖ := by
  let C := (2:ℝ)^I.length*D
  let x := timeSpatialWordControl U b
  have hC : 0 ≤ C := mul_nonneg (by positivity) hD
  refine ⟨C • x,?_,by rw [norm_smul,Real.norm_of_nonneg hC]⟩
  filter_upwards [hA,timeSpatialWordControl_dominates U b,Lp.coeFn_smul C x] with t hAt hXt hMul
  have h := norm_spatialWeakCommutator_le_of_operatorBound (A t) (fun j => U j t) I hD hXt.1
    (fun J hJ hj => hAt J hJ hj) (fun j hj => hXt.2 j (by omega))
  rw [show (C • x) t = C*x t from hMul,Real.norm_of_nonneg (mul_nonneg hC hXt.1)]
  exact h

theorem acousticFeedback_timeL2Comm_domination_fixedOrder {T D : ℝ} (hD : 0 ≤ D)
    (b : ℕ) (I : List (Fin 3)) (hI : I.length ≤ b)
    (A : ℝ → List Space → EnergySpace →L[ℝ] EnergySpace)
    (U : List Space → TimeL2 T EnergySpace)
    (hA : ∀ᵐ t ∂timeMeasure T, ∀ J : List (Fin 3), J ≠ [] → J.length ≤ b → ‖A t (J.map axis)‖ ≤ D) :
    ∃ g : TimeL2 T ℝ, (∀ᵐ t ∂timeMeasure T,
      ‖spatialWeakCommutator (A t) (fun j => U j t) (I.map axis)‖ ≤ ‖g t‖) ∧
      ‖g‖ = (2:ℝ)^I.length*D*‖timeSpatialWordControl U b‖ := by
  exact acousticFeedback_timeL2Comm_domination_of_preceding_order hD b I (hI.trans (Nat.le_succ b)) A U
    (hA.mono fun _ ht J hJ hlen => ht J hJ (hlen.trans hI))

set_option maxHeartbeats 15500000 in
theorem exists_tame_acousticFeedback_timeL2Comm_budget
    {ι : Type*} [Fintype ι] [DecidableEq ι] (B : OrthonormalBasis ι ℝ AcousticFibre) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T a R : ℝ} (hR : 0 < R) {n b : ℕ} (hb : 4 ≤ b) (I : List (Fin 3)),
    let m := I.length
    b < m → m ≤ n →
    ∀ (M : Space →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre)
      (Q : ℝ → Space → AcousticFibre →L[ℝ] AcousticFibre)
      (hQ : ∀ t, ContDiff ℝ ∞ (Q t))
      (s : List Space → ℝ) (hs : ∀ t l x, ‖orderedDerivative l (Q t) x‖ ≤ s l)
      (U : List Space → TimeL2 T EnergySpace),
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
        ‖spatialWeakCommutator (spatialOrderedMultiplier (hQ t) s (hs t))
          (fun j => U j t) (I.map axis)‖ ≤ ‖g t‖) ∧
      ‖g‖ ≤ ((2:ℝ)^m*C*‖hilbertMatrixAction B‖*B₁)*‖timeSpatialWordControl U b‖+
        ((2:ℝ)^m*(C*‖hilbertMatrixAction B‖*B₀+D))*‖timeSpatialWordControl U (m-1)‖ := by
  obtain ⟨C,hC,hComm⟩ := exists_tame_weightedFeedbackComm_bound B
  refine ⟨C,hC,?_⟩
  intro T a R hR n b hb I m hbm hmn M Q hQ s hs U hU B₀ B₁ hB₀ hB₁ hCoeff D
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
    let L := spatialOrderedMultiplier (hQ t) s (hs t)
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
      rw [hsum,show (A • x) t = A • x t from hxMul,show (E • y) t = E • y t from hyMul] <;> rfl
    rw [hg,Real.norm_of_nonneg (add_nonneg (mul_nonneg hA hx.1) (mul_nonneg hE hy.1)),hEq]
    apply le_of_forall_pos_le_add
    intro ε hε
    let δ := ε/(1+A)
    have hδ : 0 < δ := div_pos hε (by linarith)
    have hWordBound := hComm I b hb hbm (a := a) hR M (hQ t) s (hs t) W hWeak hB.1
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
