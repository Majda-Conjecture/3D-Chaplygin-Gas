import ChaplyginBlowup.JacobiPiolaDisplacementJets
import ChaplyginBlowup.JacobiEulerianMaterialDerivative
import ChaplyginBlowup.WeakMultiplierTameNorm

/-! Recover the velocity and displacement from the same fixed Piola
solution. Their Eulerian traces give the actual material derivative. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Variational

private theorem ordered_constMatrix (e : Space) (l : List Space) (C : Space →L[ℝ] Space) :
    orderedDerivative (e::l) (fun _ : Space => C) = 0 := by
  induction l generalizing e with
  | nil =>
    funext x
    simp [orderedDerivative,directional]
  | cons d l ih =>
    rw [orderedDerivative,ih d]
    funext x
    simp [directional]

set_option maxHeartbeats 12500000 in
/-- Bound the leading term and the commutator in the actual spatial
product of two continuous Sobolev traces. The constant part of the
matrix is kept out of the unweighted Sobolev norms. -/
theorem exists_tame_jacobiMatrixTraceWord_bound :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T : ℝ} (I : List (Fin 3)) (b : ℕ), let m := I.length
    4 ≤ b → b < m →
    ∀ (A : Icc (0:ℝ) T → Space → Space →L[ℝ] Space) (hA : ∀ t, ContDiff ℝ ∞ (A t))
      (Ainf : Space →L[ℝ] Space) (s : List Space → ℝ),
    0 ≤ s [] → ∀ (hs : ∀ t l x, ‖orderedDerivative l (A t) x‖ ≤ s l),
    ∀ (U W : List Space → Trace T SpatialL2),
    (∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t)) →
    (∀ t, let M := spatialOrderedMultiplier (hA t) s (hs t)
      W (I.map axis) t = M [] (U (I.map axis) t)+
        spatialWeakCommutator M (fun j => U j t) (I.map axis)) →
    let B := EuclideanSpace.basisFun (Fin 3) ℝ
    let a (t : Icc (0:ℝ) T) (l : List Space) :=
      orderedDerivative l (fun x => hilbertOperatorEntries B (A t x-Ainf))
    (∀ t l, l.length ≤ m → MemLp (a t l) 2 (volume : Measure Space)) →
    ∀ {A₀ A₁ U₀ U₁ : ℝ}, 0 < A₀ → 0 ≤ A₁ → 0 < U₀ → 0 ≤ U₁ →
    (∀ t (J : List (Fin 3)), J.length ≤ b → lpNorm (a t (J.map axis)) 2 volume ≤ A₀) →
    (∀ t (J : List (Fin 3)), J.length ≤ m → lpNorm (a t (J.map axis)) 2 volume ≤ A₁) →
    (∀ t k, k ≤ b → spatialWordMaximum (fun l => U l t) k ≤ U₀) →
    (∀ t k, k ≤ m-1 → spatialWordMaximum (fun l => U l t) k ≤ U₁) →
    ‖W (I.map axis)‖ ≤ s []*‖U (I.map axis)‖+(2:ℝ)^m*C*(A₁*U₀+A₀*U₁) := by
  let B := EuclideanSpace.basisFun (Fin 3) ℝ
  obtain ⟨K,hK,hBound⟩ := exists_tame_orderedSpatialMultiplier_commutator_norm B
  let C := K*(‖hilbertMatrixAction B‖+1)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro T I b m hb hm A hA Ainf s hs₀ hs U W hU hEq B' a hMem A₀ A₁ U₀ U₁
    hA₀ hA₁ hU₀ hU₁ hLowA hHighA hLowU hHighU
  let sInf (l : List Space) := if l = [] then ‖Ainf‖ else 0
  have hSInf (l : List Space) (x : Space) :
      ‖orderedDerivative l (fun _ : Space => Ainf) x‖ ≤ sInf l := by
    cases l with
    | nil => simp [sInf,orderedDerivative]
    | cons d l => rw [ordered_constMatrix]; simp [sInf]
  let e := (2:ℝ)^m*C*(A₁*U₀+A₀*U₁)
  have hE : 0 ≤ e := by dsimp only [e]; positivity
  apply (ContinuousMap.norm_le _ (add_nonneg (mul_nonneg hs₀ (norm_nonneg _)) hE)).mpr
  intro t
  let M := spatialOrderedMultiplier (hA t) s (hs t)
  have hM : ‖M [] (U (I.map axis) t)‖ ≤ s []*‖U (I.map axis)‖ :=
    ((M []).le_of_opNorm_le (spatialOrderedMultiplier_norm_le (hA t) s (hs t) []) _).trans
      (mul_le_mul_of_nonneg_left ((U (I.map axis)).norm_coe_le_norm t) hs₀)
  have hComm := hBound I b hb hm (hA t) s (hs t) (fun _ => Ainf) contDiff_const sInf hSInf
    (fun l => U l t) (fun l x hl => hU t l x (by omega)) (hMem t)
    hA₀ hU₀ (hLowA t) (hLowU t) (hHighA t) (hHighU t)
    (D := 0) le_rfl (fun l h _ => by simp [sInf,h])
  have hComm' : ‖spatialWeakCommutator M (fun j => U j t) (I.map axis)‖ ≤ e := by
    have hComm₀ : ‖spatialWeakCommutator M (fun j => U j t) (I.map axis)‖ ≤
        (2:ℝ)^m*(K*‖hilbertMatrixAction B‖*max (A₁*U₀) (A₀*U₁)) := by
      simpa only [M,mul_zero,zero_mul,add_zero] using hComm
    have hScalar : K*‖hilbertMatrixAction B‖ ≤ C :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hK.le
    have hMax : max (A₁*U₀) (A₀*U₁) ≤ A₁*U₀+A₀*U₁ :=
      max_le (le_add_of_nonneg_right (mul_nonneg hA₀.le hU₁))
        (le_add_of_nonneg_left (mul_nonneg hA₁ hU₀.le))
    calc
      _ ≤ (2:ℝ)^m*(K*‖hilbertMatrixAction B‖*max (A₁*U₀) (A₀*U₁)) := hComm₀
      _ ≤ (2:ℝ)^m*(C*(A₁*U₀+A₀*U₁)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hScalar hMax (by positivity) hC.le) (by positivity)
      _ = e := (mul_assoc _ _ _).symm
  rw [hEq t]
  exact (norm_add_le _ _).trans (add_le_add hM hComm')

set_option maxHeartbeats 11000000 in
theorem OrdinaryJacobiSolution.exists_eulerianTraceJets_of_piolaVelocity
    {T C : ℝ} (hT : 0 < T) (n : ℕ)
    (X : ℝ → Space ≃ₜ Space) {v : SpaceTime → Space} {ρ b b₀ : SpaceTime → ℝ}
    {G : MassSlabL2 T ρ}
    (hXC : ContinuousOn (fun z : SpaceTime => X z.1 z.2) (Icc 0 T ×ˢ (univ : Set Space)))
    (hYC : ContinuousOn (fun z : SpaceTime => (X z.1).symm z.2) (Icc 0 T ×ˢ (univ : Set Space)))
    (hX : ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (X t : Space → Space))
    (hY : ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ ((X t).symm : Space → Space))
    (hQ : ∀ t ∈ Icc 0 T, Measure.QuasiMeasurePreserving ((X t).symm : Space → Space) volume volume)
    {d : ℝ} (hd : 0 < d)
    (hLo : ∀ t ∈ Icc 0 T, ∀ x, d ≤ (fderiv ℝ ((X t).symm : Space → Space) x).det)
    (hDet : ∀ t ∈ Icc 0 T, ∀ x, 0 < (fderiv ℝ (X t : Space → Space) x).det)
    (B : Space → Fin 3 → List Space → ℝ) (L : Space → Fin 3 → List Space → ℝ≥0) :
    let F (z : SpaceTime) := X z.1 z.2
    let K (e : Space) (i : Fin 3) (t : Icc (0:ℝ) T) (x : Space) :=
      ((fderiv ℝ ((X t).symm : Space → Space) x) e i) • ContinuousLinearMap.id ℝ Space
    (∀ e i t l x, ‖orderedDerivative l (K e i t) x‖ ≤ B e i l) →
    (∀ e i l (t s : Icc (0:ℝ) T) x,
      ‖orderedDerivative l (K e i t) x-orderedDerivative l (K e i s) x‖ ≤ L e i l*dist t s) →
    ∀ (S : OrdinaryJacobiSolution F v ρ b₀ G)
      (_f : FlowSpatialFamily T F v) (_m : MassSpatialFamily T F v ρ),
    (∀ t ∈ Icc 0 T, ∀ a, 0 < lagrangianMass F ρ (t,a)) →
    MeasurePreserving (flowLift F) (slabMassMeasure T (lagrangianMass F ρ)) (slabMassMeasure T ρ) →
    AEMeasurable (lagrangianMass F ρ) (slabVolume T) →
    (∀ᵐ z ∂slabVolume T, 0 < lagrangianMass F ρ z) →
    ∀ (P : MassSlabL2 T ρ ≃ₗᵢ[ℝ] TimeL2 T SpatialL2),
    (∀ H : MassSlabL2 T ρ, ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      P H t a = pullNormalised F ρ H (t,a)) →
    ∀ (N J : SlabEndomorphism T),
    ActsAsSlabCoefficient N (massScaledFlowJacobian F ρ) →
    ActsAsSlabCoefficient J (velocityJacobian v ∘ flowLift F) →
    (∀ p : TimeL2 T SpatialL2, ‖p‖ ≤ C*‖N p‖) →
    MemLp (velocityJacobian v) ⊤ (slabMassMeasure T ρ) →
    ∀ {G₀ G₁ : SpaceTime → Space}, solvesJacobiLabel F v ρ b G₀ G₁ S.displacement →
    ∀ (p : List Space → spaceFirstL2 T) (Y : List Space → Trace T SpatialL2),
    HasSpatialWeakDerivativesTo n p →
    (∀ l : List Space, l.length ≤ n → p l ∈ slabSpatialPiolaSubspace hT) →
    N ((slabSpatialSlices T).symm (p [])) =
      S.massScaling S.displacement.snd-J (S.massScaling S.displacement.fst) →
    (∀ t, HasSpatialWeakDerivativesTo n (fun l => Y l t)) →
    (∀ l : List Space, l.length ≤ n → slabSpatialSlices T (traceToLp hT.le (Y l)) = p l) →
    let A (t : Icc (0:ℝ) T) (a : Space) :=
      (lagrangianMass F ρ (t,a))⁻¹ • velocityJacobian F (t,a)
    ∀ (hA : ∀ t, ContDiff ℝ ∞ (A t)) (c : List Space → ℝ)
      (hc : ∀ t l a, ‖orderedDerivative l (A t) a‖ ≤ c l),
    (∀ l : List Space, l.length ≤ n → Continuous (fun t =>
      spatialOrderedMultiplier (hA t) c (hc t) l)) →
    ∃ (U Ξ Ulabel Ξlabel V : List Space → Trace T SpatialL2),
      (∀ t, HasSpatialWeakDerivativesTo n (fun l => U l t) ∧
        HasSpatialWeakDerivativesTo n (fun l => Ξ l t) ∧
        HasSpatialWeakDerivativesTo n (fun l => Ulabel l t) ∧
        HasSpatialWeakDerivativesTo n (fun l => Ξlabel l t) ∧
        HasSpatialWeakDerivativesTo n (fun l => V l t)) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        traceToLp hT.le (U []) t x = S.velocity (t,x) ∧
        traceToLp hT.le (Ξ []) t x = S.kinematics.ξ (t,x)) ∧
      (∀ t : Icc (0:ℝ) T, ∀ᵐ x ∂(volume : Measure Space),
        U [] t x = Ulabel [] t ((X t).symm x) ∧
        Ξ [] t x = Ξlabel [] t ((X t).symm x)) ∧
      (∀ l : List Space, l.length ≤ n →
        ‖V l‖ ≤ Real.sqrt T*‖p l‖ ∧ ‖traceToLp hT.le (V l)‖ ≤ (T/Real.pi)*‖p l‖) ∧
      ∀ (l : List Space), l.length ≤ n → ∀ t,
        let M := spatialOrderedMultiplier (hA t) c (hc t)
        Ulabel l t = M [] (Y l t)+spatialWeakCommutator M (fun j => Y j t) l ∧
        Ξlabel l t = M [] (V l t)+spatialWeakCommutator M (fun j => V j t) l := by
  intro F K hB hL S f m hw hPres hWm hWp P hP N J hN hJ hNL hDv G₀ G₁ hEq
    p Y hp hSub hNP hYreg hYeq A hA c hc hCont
  obtain ⟨q,V,_,hV,hV₀,hVeq,hVnorm⟩ :=
    S.exists_piolaDisplacement_labelJets hT f m hw N J hN hJ hNL hEq n p hp hSub hNP
  let e := slabSpatialSlices T
  have hY₀ : traceToLp hT.le (Y []) = e.symm (p []) :=
    e.injective ((hYeq [] (Nat.zero_le n)).trans (e.apply_symm_apply _).symm)
  have hPull := S.piolaVelocity_pullback_eq hPres hWm hWp hw P hP hN hJ hDv
    (e.symm (p [])) hNP
  have hYpull : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
      A (projIcc 0 T hT.le t) a (traceToLp hT.le (Y []) t a) = S.velocity (flowLift F (t,a)) := by
    filter_upwards [hPull,ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc]
      with t ht hi
    have hs : (projIcc 0 T hT.le t : ℝ) = t :=
      congrArg Subtype.val (projIcc_of_mem hT.le (Ioc_subset_Icc_self hi))
    simpa only [A,hs,hY₀] using ht
  obtain ⟨U,Ulabel,hU,hUlabel,hU₀,hUmap,hUjet⟩ :=
    exists_eulerianTraceJets_of_piolaPhysicalField hT n X hXC hYC hX hY hQ hd hLo hDet
      B L hB hL Y hYreg hYpull hA c hc hCont
  obtain ⟨Ξ,Ξlabel,hΞ,hΞlabel,hΞ₀,hΞmap,hΞjet⟩ :=
    exists_eulerianTraceJets_of_piolaPhysicalField hT n X hXC hYC hX hY hQ hd hLo hDet
      B L hB hL V hV hV₀ hA c hc hCont
  refine ⟨U,Ξ,Ulabel,Ξlabel,V,fun t => ⟨hU t,hΞ t,hUlabel t,hΞlabel t,hV t⟩,
    ?_,fun t => (hUmap t).and (hΞmap t),?_,fun l hl t => ⟨hUjet l hl t,hΞjet l hl t⟩⟩
  · filter_upwards [hU₀,hΞ₀] with t hu hξ
    exact hu.and hξ
  · intro l hl
    have hNorm : ‖traceToLp hT.le (V l)‖ = ‖q l‖ := by
      rw [← (hVeq l).1,e.norm_map]
    exact ⟨(hVeq l).2,hNorm.trans_le (hVnorm l hl)⟩

set_option maxHeartbeats 10500000 in
theorem OrdinaryJacobiSolution.exists_materialRate_traceJets_of_eulerian
    {T C : ℝ} (hT : 0 ≤ T) {X v : SpaceTime → Space} {ρ b : SpaceTime → ℝ}
    {G : MassSlabL2 T ρ} (S : OrdinaryJacobiSolution X v ρ b G)
    (hLower : slabVolume T ≤ ENNReal.ofReal C • slabMassMeasure T ρ)
    (n : ℕ) (U Ξ : List Space → Trace T SpatialL2)
    (hU : ∀ t, HasSpatialWeakDerivativesTo n (fun l => U l t))
    (hΞ : ∀ t, HasSpatialWeakDerivativesTo n (fun l => Ξ l t))
    (hU₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      traceToLp hT (U []) t x = S.velocity (t,x))
    (hΞ₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      traceToLp hT (Ξ []) t x = S.kinematics.ξ (t,x)) :
    let γ := relativeMassResidual ρ v
    let A (t : Icc (0:ℝ) T) (x : Space) :=
      velocityJacobian v (t,x)-γ (t,x) • (1 : Space →L[ℝ] Space)
    ∀ (hA : ∀ t, ContDiff ℝ ∞ (A t)) (d : List Space → ℝ)
      (hd : ∀ t l x, ‖orderedDerivative l (A t) x‖ ≤ d l),
    (∀ l : List Space, l.length ≤ n → Continuous (fun t =>
      spatialOrderedMultiplier (hA t) d (hd t) l)) →
    ∃ R : List Space → Trace T SpatialL2,
      (∀ t, HasSpatialWeakDerivativesTo n (fun l => R l t)) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        traceToLp hT (R []) t x = S.kinematics.Dξ (t,x)-γ (t,x) • S.kinematics.ξ (t,x)) ∧
      ∀ (l : List Space), l.length ≤ n → ∀ t,
        let M := spatialOrderedMultiplier (hA t) d (hd t)
        R l t = U l t+(M [] (Ξ l t)+spatialWeakCommutator M (fun j => Ξ j t) l) := by
  intro γ A hA d hd hCont
  obtain ⟨V,hV,hV₀,hVal⟩ :=
    exists_trace_spatialJets_of_continuousMultiplier n A hA d hd hCont Ξ hΞ
  let R (l : List Space) := U l+V l
  have hR (t : Icc (0:ℝ) T) : HasSpatialWeakDerivativesTo n (fun l => R l t) := by
    intro l e hl
    change IsSpatialWeakDerivative e (U l t+V l t) (U (e::l) t+V (e::l) t)
    exact (hU t l e hl).add (hV t l e hl)
  refine ⟨R,hR,?_,fun l hl t => ?_⟩
  · have hK := (Measure.absolutelyContinuous_of_le_smul hLower).ae_le S.kinematics.velocity_ae
    rw [slabVolume_eq_prod] at hK
    filter_upwards [Measure.ae_ae_of_ae_prod hK,hU₀,hΞ₀,traceToLp_ae hT (R []),
      traceToLp_ae hT (U []),traceToLp_ae hT (Ξ []),
      ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc]
      with t hk hu hξ hr huLp hξLp ht
    let s := projIcc 0 T hT t
    have hs : (s : ℝ) = t :=
      congrArg Subtype.val (projIcc_of_mem hT (Ioc_subset_Icc_self ht))
    change traceToLp hT (R []) t = R [] s at hr
    change traceToLp hT (U []) t = U [] s at huLp
    change traceToLp hT (Ξ []) t = Ξ [] s at hξLp
    rw [huLp] at hu
    rw [hξLp] at hξ
    rw [hr]
    filter_upwards [hk,hu,hξ,hV₀ s,Lp.coeFn_add (U [] s) (V [] s)] with x hkx hux hξx hvx hAdd
    change (U [] s+V [] s) x = _
    rw [show (U [] s+V [] s) x = U [] s x+V [] s x from hAdd,hux,hvx,hξx,hkx]
    simp only [A,hs,sub_apply,smul_apply,one_apply_eq_self]
    abel
  · change U l t+V l t = _
    rw [hVal l hl t]

end ChaplyginBlowup.Acoustic
