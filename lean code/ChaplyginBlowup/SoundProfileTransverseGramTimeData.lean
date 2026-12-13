import ChaplyginBlowup.SoundProfileGramForceFromSameTrace
import ChaplyginBlowup.TransversePhysicalJointRegularity

/-! Construct the coefficient and forcing of the existing transverse
path as joint closed-slab functions. Identify their mixed time jets
with those of the actual Gram expressions. -/

noncomputable section

open Set Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray TimeSobolev Variational DerivativeWeight

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 8000000 in
theorem closedProfile_exists_gramTimeData_of_actualForce
    {T ℓ w Rw a r p : ℝ} (hT : 0 < T) (ha : 0 ≤ a) (hr : 0 ≤ r)
    {s : ℝ≥0∞} (hs : 1 ≤ s) {O : Set Space} (hO : IsOpen O)
    (hRegion : transverseLabelAngleRegion ℓ ⊆ O ×ˢ (univ : Set ℝ))
    (X v b : SpaceTime → Space) (c : SpaceTime → ℝ) (ell σ : SpaceTime × ℝ → ℝ) (G : SoundProfile)
    (Q Q₁ : Space → Trace T (E →L[ℝ] Space)) (f : Space × ℝ → Trace T Space)
    (W : Space × ℝ → Trace T E) {Kf : ℝ} (hKf : 0 < Kf)
    (t : Icc (0:ℝ) T) (N : ℕ) (q Cb Cp Cf : ℝ)
    (hCp : 0 ≤ Cp) (hCf : 0 ≤ Cf) :
    let I := Icc (0:ℝ) T
    let L := O ×ˢ (univ : Set ℝ)
    let S := I ×ˢ L
    let Qf (z : ℝ × (Space × ℝ)) := traceExtension hT.le (Q z.2.1) z.1
    let Q₁f (z : ℝ × (Space × ℝ)) := traceExtension hT.le (Q₁ z.2.1) z.1
    let P (z : ℝ × (Space × ℝ)) := (Ring.inverse (gramOperator (Qf z))).comp (Qf z).adjoint
    let A (z : ℝ × (Space × ℝ)) := -(2:ℝ) • (P z).comp (Q₁f z)
    let F (z : ℝ × (Space × ℝ)) := profileTransverseSpatialInput p v b c ell σ G ((z.1,X (z.1,z.2.1)),z.2.2)
    let ν := transverseWeightedLabelAngleMeasure ℓ w Rw
    let d := transverseLabelAngleAxis
    ContDiffOn ℝ ∞ Q O → ContDiffOn ℝ ∞ Q₁ O → ContDiffOn ℝ ∞ f L → ContDiffOn ℝ ∞ W L →
    ContDiffOn ℝ ∞ Qf S → ContDiffOn ℝ ∞ Q₁f S → ContDiffOn ℝ ∞ P S →
    ContDiffOn ℝ ∞ F (I ×ˢ (univ : Set (Space × ℝ))) →
    (∀ x ∈ L, ∀ u : I, ∀ v, ‖v‖ ≤ Kf*‖Q x.1 u v‖) →
    (∀ x ∈ L, ∀ u : I, f x u = -F (u,x)) →
    (∀ x ∈ L, ∀ u : I, HasDerivWithinAt (traceExtension hT.le (W x))
      (A (u,x) (W x u)+P (u,x) (f x u)) I (u:ℝ)) →
    (∀ j < N, ∀ m (x : transverseLabelAngleRegion ℓ),
      ‖orderedWordJet d (profileSlabTimeSlice T A j t) x.val m‖ ≤ Cb*weight m a r ∧
      ‖orderedWordJet d (profileSlabTimeSlice T P j t) x.val m‖ ≤ Cp*weight m a r) →
    (∀ j < N, ∀ m, let J (x : transverseLabelAngleRegion ℓ) := profileSlabTimeWordJet d q F j t m x.val;
      MemLp J s ν ∧ lpNorm J s ν ≤ Cf*weight m a r) →
    ∃ (B : Space × ℝ → Trace T (E →L[ℝ] E)) (fP : Space × ℝ → Trace T E),
      let Bf (z : ℝ × (Space × ℝ)) := traceExtension hT.le (B z.2) z.1
      let FF (z : ℝ × (Space × ℝ)) := traceExtension hT.le (fP z.2) z.1
      let Wf (z : ℝ × (Space × ℝ)) := traceExtension hT.le (W z.2) z.1
      ContDiffOn ℝ ∞ Bf S ∧ ContDiffOn ℝ ∞ FF S ∧ ContDiffOn ℝ ∞ Wf S ∧
      (∀ x ∈ L, ∀ u : I, B x u = A (u,x) ∧ fP x u = -P (u,x) (F (u,x))) ∧
      (∀ x ∈ L, ∀ u : I, HasDerivWithinAt (traceExtension hT.le (W x))
        (B x u (W x u)+fP x u) I (u:ℝ)) ∧
      ∀ j < N, ∀ m,
        (∀ x : transverseLabelAngleRegion ℓ,
          ‖orderedWordJet d (profileSlabTimeSlice T Bf j t) x.val m‖ ≤ Cb*weight m a r) ∧
        let J (x : transverseLabelAngleRegion ℓ) := profileSlabTimeWordJet d q FF j t m x.val;
        MemLp J s ν ∧ lpNorm J s ν ≤ ((2:ℝ)^N*(3*Cp*Cf))*weight m a r := by
  intro I L S Qf Q₁f P A F ν d hQ hQ₁ hf hW hQf hQ₁f hP hF hFiber hRead hPath hCoeffs hFJet
  have hOpen : IsOpen L := hO.prod isOpen_univ
  let Q' (x : Space × ℝ) := Q x.1
  let Q₁' (x : Space × ℝ) := Q₁ x.1
  have hQ' : ContDiffOn ℝ ∞ Q' L := hQ.comp contDiff_fst.contDiffOn (fun _ hx => hx.1)
  have hQ₁' : ContDiffOn ℝ ∞ Q₁' L := hQ₁.comp contDiff_fst.contDiffOn (fun _ hx => hx.1)
  have hfJoint : ContDiffOn ℝ ∞ (fun z : ℝ × (Space × ℝ) => traceExtension hT.le (f z.2) z.1) S := by
    refine (hF.neg.mono (Set.prod_mono Subset.rfl (subset_univ _))).congr ?_
    intro z hz
    simpa only [traceExtension,projIcc_of_mem hT.le hz.1] using hRead z.2 hz.2 ⟨z.1,hz.1⟩
  obtain ⟨B,fP,hB,hfP,hBj,hfPj,hData⟩ := exists_transversePhysical_joint_normalizedTraceData
    hT hKf Q' Q₁' f hQ' hQ₁' hf hFiber hQf hQ₁f hfJoint
  have hBRead (x : Space × ℝ) (hx : x ∈ L) (u : I) : B x u = A (u,x) := by
    simpa only [A,P,Qf,Q₁f,traceExtension,projIcc_of_mem hT.le u.property,Q',Q₁'] using (hData x hx u).1
  have hfRead (x : Space × ℝ) (hx : x ∈ L) (u : I) : fP x u = P (u,x) (f x u) := by
    simpa only [P,Qf,traceExtension,projIcc_of_mem hT.le u.property,Q'] using (hData x hx u).2
  have hfActual (x : Space × ℝ) (hx : x ∈ L) (u : I) : fP x u = -P (u,x) (F (u,x)) := by
    rw [hfRead x hx u,hRead x hx u,map_neg]
  have hODE (x : Space × ℝ) (hx : x ∈ L) (u : I) : HasDerivWithinAt (traceExtension hT.le (W x))
      (B x u (W x u)+fP x u) I (u:ℝ) := by
    rw [hBRead x hx u,hfRead x hx u]
    exact hPath x hx u
  have hWj := smoothLinearPath_contDiffOn_label_chart hT hOpen hB hW hfP hBj hfPj hODE
  refine ⟨B,fP,hBj,hfPj,hWj,fun x hx u => ⟨hBRead x hx u,hfActual x hx u⟩,hODE,?_⟩
  intro j hj m
  have hReadB : EqOn
      (profileSlabTimeSlice T (fun z : ℝ × (Space × ℝ) => traceExtension hT.le (B z.2) z.1) j t)
      (profileSlabTimeSlice T A j t) L := by
    intro x hx
    exact iteratedDerivWithin_congr (fun u hu => by
      simpa only [traceExtension,projIcc_of_mem hT.le hu] using hBRead x hx ⟨u,hu⟩) t.property
  refine ⟨fun x => ?_,?_⟩
  · have he : orderedWordJet d
        (profileSlabTimeSlice T (fun z : ℝ × (Space × ℝ) => traceExtension hT.le (B z.2) z.1) j t) x.val m =
        orderedWordJet d (profileSlabTimeSlice T A j t) x.val m := by
      apply PiLp.ext
      intro v
      exact orderedDerivative_congr hOpen _ hReadB (hRegion x.property)
    rw [he]
    exact (hCoeffs j hj m x).1
  · let Ct (_ : ℕ) := Cp
    let Ft (_ : ℕ) := Cf
    have hDriven (x : Space × ℝ) (hx : x ∈ L) (u : I) : HasDerivWithinAt (traceExtension hT.le (W x))
        (A (u,x) (W x u)+fP x u) I (u:ℝ) := by
      rw [← hBRead x hx u]
      exact hODE x hx u
    have hPhys (x : Space × ℝ) (hx : x ∈ L) (u : I) : HasDerivWithinAt (traceExtension hT.le (W x))
        (A (u,x) (W x u)-P (u,x) (F (u,x))) I (u:ℝ) := by
      rw [sub_eq_add_neg,← hfActual x hx u]
      exact hDriven x hx u
    have hEval (x : Space × ℝ) (u : I) : Q₁f (u,x) = Q₁ x.1 u := by
      change Q₁ x.1 (projIcc 0 T hT.le u) = Q₁ x.1 u
      exact congrArg (fun v : I => Q₁ x.1 v)
        (Subtype.ext (congrArg Subtype.val (projIcc_of_mem hT.le u.property)))
    have hData := (closedProfile_gramForce_mixedWeight_of_sameTrace hT ha hr hs hO hRegion
      X v b c ell σ G Q Q₁ fP W t j q Ct Ft hP hF
      (fun x hx u => by simpa only [A,hEval x u] using hDriven x hx u)
      (fun x hx u => by simpa only [A,hEval x u] using hPhys x hx u)
      (fun _ _ => hCp) (fun _ _ => hCf)
      (fun i hi m x => (hCoeffs i (hi.trans_lt hj) m x).2)
      (fun i hi => hFJet i (hi.trans_lt hj))).2 m
    obtain ⟨hLp,hCap⟩ := hData
    refine ⟨hLp,hCap.trans ?_⟩
    have hChoose : (∑ i ∈ range (j+1), (j.choose i:ℝ)) = (2:ℝ)^j := by
      exact_mod_cast Nat.sum_range_choose j
    apply mul_le_mul_of_nonneg_right _ (by unfold weight; positivity)
    simp only [Ct,Ft,← sum_mul,hChoose]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj.le) (by positivity)

end ChaplyginBlowup.Acoustic
