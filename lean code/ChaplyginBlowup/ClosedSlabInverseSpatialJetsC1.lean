import ChaplyginBlowup.ClosedSpatialJetComposition

/-! Finite spatial derivatives of the inverse of the actual flow.
The inverse Jacobian identity and the spatial chain rule preserve one
joint derivative without asking for additional time derivatives. -/

noncomputable section

open Set Filter ContinuousLinearMap Function
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 15000000 in
theorem inverseFlow_spatialJets_contDiffOn_one {T : ℝ}
    (Φ : ℝ → Space ≃ₜ Space)
    (hX : ∀ n, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ n (Φ z.1 : Space → Space) z.2)
      (Icc 0 T ×ˢ (univ : Set Space)))
    (hY : ContDiffOn ℝ 1 (fun z : SpaceTime => (Φ z.1).symm z.2) (Icc 0 T ×ˢ (univ : Set Space)))
    (hXs : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (Φ t : Space → Space))
    (hYs : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ ((Φ t).symm : Space → Space))
    (hInv : ∀ (t : Icc (0:ℝ) T) a, IsUnit (fderiv ℝ (Φ t : Space → Space) a)) :
    ∀ n, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ n ((Φ z.1).symm : Space → Space) z.2)
      (Icc 0 T ×ˢ (univ : Set Space)) := by
  let S := Icc 0 T ×ˢ (univ : Set Space)
  let M := Space →L[ℝ] Space
  let X (z : SpaceTime) := Φ z.1 z.2
  let Y (z : SpaceTime) := (Φ z.1).symm z.2
  let D := velocityJacobian X
  let V (z : SpaceTime) := Ring.inverse (D z)
  let O : Set (ℝ × M) := {z | IsUnit z.2}
  let A (z : ℝ × M) : M := Ring.inverse z.2
  have hLocal {u : M} (hu : IsUnit u) : ContDiffAt ℝ ∞ (Ring.inverse : M → M) u := by
    obtain ⟨p,rfl⟩ := hu
    exact contDiffAt_ringInverse ℝ p
  have hAdj (n : ℕ) : ContDiffOn ℝ 1 (fun z : ℝ × M =>
      iteratedFDeriv ℝ n (fun x : M => A (z.1,x)) z.2) O := by
    intro z hz
    have hn : (1:ℕ∞ω)+(n:ℕ∞ω) ≤ ∞ := by
      simpa only [Nat.cast_succ,add_comm] using
        (ENat.natCast_le_of_coe_top_le_withTop (N := (∞ : ℕ∞ω)) le_rfl (n+1))
    have hA' := (hLocal hz).iteratedFDeriv_right (m := 1) (i := n) hn
    exact (hA'.comp z contDiff_snd.contDiffAt).contDiffWithinAt
  have hDc : ContDiffOn ℝ 1 D S := by
    let L := (continuousMultilinearCurryFin0 ℝ Space M).toContinuousLinearEquiv.toContinuousLinearMap
    apply (L.contDiff.comp_contDiffOn (velocityJacobian_spatialJet_contDiffOn_one (X := X) hX 0)).congr
    intro z _
    change D z = L (iteratedFDeriv ℝ 0 (fun x => D (z.1,x)) z.2)
    rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact ((continuousMultilinearCurryFin0 ℝ Space M).apply_symm_apply _).symm
  have hDV (n : ℕ) : ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ n (fun x => V (z.1,x)) z.2) S :=
    contDiffOn_one_iteratedSpatialComposition (O := O) (A := A) (B := D) n hDc
      (fun z hz => hInv ⟨z.1,hz.1⟩ z.2) (fun z hz => hLocal hz)
      (fun z hz => ((hXs ⟨z.1,hz.1⟩).fderiv_right (m := ∞) (by simp)).contDiffAt)
      (fun j _ => hAdj j) (fun j _ => velocityJacobian_spatialJet_contDiffOn_one (X := X) hX j)
  have hVx (z : SpaceTime) (hz : z ∈ S) :
      ContDiffAt ℝ ∞ (fun x => V (z.1,x)) z.2 :=
    (hLocal (hInv ⟨z.1,hz.1⟩ z.2)).comp z.2
      (((hXs ⟨z.1,hz.1⟩).fderiv_right (m := ∞) (by simp)).contDiffAt)
  have hXY (t : Icc (0:ℝ) T) :
      (fun a => fderiv ℝ ((Φ t).symm : Space → Space) a) = fun a => V (t,(Φ t).symm a) := by
    funext x
    let a := (Φ t).symm x
    let F := fderiv ℝ (Φ t : Space → Space) a
    let E := fderiv ℝ ((Φ t).symm : Space → Space) x
    have h : HasFDerivAt ((Φ t : Space → Space) ∘ ((Φ t).symm : Space → Space)) (F*E) x :=
      ((hXs t).differentiable (by simp) a).hasFDerivAt.comp x ((hYs t).differentiable (by simp) x).hasFDerivAt
    have hIdentity : ((Φ t : Space → Space) ∘ ((Φ t).symm : Space → Space)) = _root_.id :=
      funext fun y => (Φ t).apply_symm_apply y
    rw [hIdentity] at h
    have he : F*E = 1 := by
      rw [ContinuousLinearMap.one_def]
      exact h.unique (hasFDerivAt_id x)
    change E = Ring.inverse F
    calc
      E = (Ring.inverse F*F)*E := by rw [Ring.inverse_mul_cancel _ (hInv t a),one_mul]
      _ = Ring.inverse F := by rw [mul_assoc,he,mul_one]
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero =>
          let L := (continuousMultilinearCurryFin0 ℝ Space Space).symm.toContinuousLinearEquiv
          exact (L.contDiff.comp_contDiffOn hY).congr (fun z _ => by
            rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]; rfl)
      | succ n =>
          have hComp := contDiffOn_one_iteratedSpatialComposition (O := S) (A := V) (B := Y) n hY
            (fun z hz => ⟨hz.1,mem_univ _⟩) hVx (fun z hz => (hYs ⟨z.1,hz.1⟩).contDiffAt)
            (fun j _ => hDV j) (fun j hj => ih j (Nat.lt_succ_of_le hj))
          let C := (continuousMultilinearCurryRightEquiv' ℝ n Space Space).symm.toContinuousLinearEquiv
          apply (C.contDiff.comp_contDiffOn hComp).congr
          intro z hz
          have he := hXY ⟨z.1,hz.1⟩
          rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
          exact congrArg (fun f : Space → M => C (iteratedFDeriv ℝ n f z.2)) he

end ChaplyginBlowup.Acoustic
