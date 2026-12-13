import ChaplyginBlowup.SeedKnownForceComponentGrades
import ChaplyginBlowup.SeedAngularMeanSpatialGrade
import ChaplyginBlowup.SeedSpatialGradesToClosedSlab
import ChaplyginBlowup.SoundProfileForceRegularity

/-! The actual mean force contains the known quadratic sum and the extra
longitudinal velocity times the first transverse wave. Average these terms
on the original period and take the endpoint values of the same force. -/
noncomputable section
open Set MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Angle Acoustic

set_option maxHeartbeats 1200000 in
theorem exists_closedMeanSource_spatial_grades (n : ℕ) (hn : 2 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ {p T μ H R : ℝ}, 0 < p → 0 < T → 0 ≤ μ → μ ≤ 1 → 1 ≤ H → 0 ≤ R →
      ∀ (m : SpaceTime → Space) (V : ℕ → SoundProfile) (F : SpaceTime → SoundState) (K : Set Space),
      let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
      let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
      let G (w : SpaceTime × ℝ) := profileKnownForce n (m w.1) V w+
        (⟪m w.1,(V n w).fst⟫_ℝ • (profileAngleDerivative (V 1) w).fst,0)
      IsCompact K → ContDiffOn ℝ ∞ F S → (∀ t ∈ Icc 0 T, ∀ x ∉ K, F (t,x) = 0) →
      EqOn F (fun z => -averageOf p (fun β => G (z,β))) O → ContDiffOn ℝ ∞ m O →
      (∀ k ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (V k) (O ×ˢ (univ : Set ℝ))) →
      (∀ t ∈ Ioo 0 T, SpatialGevreySup (fun x => m (t,x)) H R ∧ ∀ β ∈ Icc 0 p,
        let U (k : ℕ) (x : Space) := V k ((t,x),β)
        let D (k : ℕ) (i : Fin 3) (x : Space) := profileSlowJet (V k) ((t,x),β) (0,axis i)
        let A (k : ℕ) (x : Space) := profileAngleDerivative (V k) ((t,x),β)
        (∀ k, 1 ≤ k → k < n →
          SpatialGevreySup (fun x => (U k x).fst) (H*μ) R ∧
          SpatialGevreySup (fun x => (U k x).snd) (H*μ^2) R ∧
          (∀ i, SpatialGevreyL2 (fun x => (D k i x).fst) (H*μ) R ∧
            SpatialGevreyL2 (fun x => (D k i x).snd) (H*μ^2) R) ∧
          (2 ≤ k → SpatialGevreyL2 (fun x => (A k x).fst) (H*μ) R ∧
            SpatialGevreyL2 (fun x => (A k x).snd) (H*μ^2) R)) ∧
        SpatialGevreySup (fun x => (U n x).fst) (H*μ) R ∧ SpatialGevreyL2 (fun x => (A 1 x).fst) (H*μ) R) →
      ∀ t ∈ Icc 0 T, SpatialGevreyL2 (fun x => (F (t,x)).fst) (C*H^3*μ^2) (2*(2*R)) ∧
        SpatialGevreyL2 (fun x => (F (t,x)).snd) (C*H^3*μ^3) (2*(2*R)) := by
  obtain ⟨C₀,hC₀,known⟩ := exists_profileKnownForce_spatial_Mach_grades n
  let L := lsmul ℝ ℝ (E := Space)
  let J := innerSL ℝ (E := Space)
  let C := C₀+‖L‖*‖J‖
  have hJ₀ : 0 ≤ ‖L‖*‖J‖ := by positivity
  refine ⟨C,add_pos_of_pos_of_nonneg hC₀ hJ₀,?_⟩
  intro p T μ H R hp hT hμ hμ₁ hH hR m V F K S O G hK hF off eq hm reg lower
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hΩ := hO.prod (isOpen_univ : IsOpen (univ : Set ℝ))
  have jn : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩
  have j1 : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩
  have hG : ContDiffOn ℝ ∞ G (O ×ˢ (univ : Set ℝ)) :=
    (soundProfileOrderForcing_regular (Z := (0:SpaceTime → SoundState)) (p := 0) hO (by omega : 1 ≤ n)
      contDiffOn_const hm reg (fun _ _ _ _ θ => by simp) (reg n jn) (fun _ _ θ => by simp)).1
  have interior (t : ℝ) (ht : t ∈ Ioo 0 T) :
      SpatialGevreyL2 (fun x => (F (t,x)).fst) (C*H^3*μ^2) (2*(2*R)) ∧
      SpatialGevreyL2 (fun x => (F (t,x)).snd) (C*H^3*μ^3) (2*(2*R)) := by
    have sm : ContDiff ℝ ∞ (fun x : Space => m (t,x)) := contDiffOn_univ.mp
      (hm.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨ht,mem_univ x⟩))
    have sg : ContDiff ℝ ∞ (fun w : Space × ℝ => G ((t,w.1),w.2)) := contDiffOn_univ.mp
      (hG.comp (((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd).contDiffOn)
        (fun w _ => ⟨⟨ht,mem_univ w.1⟩,mem_univ w.2⟩))
    have raw (β : ℝ) (hβ : β ∈ Icc 0 p) :
        SpatialGevreyL2 (fun x => (G ((t,x),β)).fst) (C*H^3*μ^2) (2*(2*R)) ∧
        SpatialGevreyL2 (fun x => (G ((t,x),β)).snd) (C*H^3*μ^3) (2*(2*R)) := by
      let q (x : Space) := ((t,x),β)
      have slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : SpaceTime × ℝ → E}
          (hf : ContDiffOn ℝ ∞ f (O ×ˢ (univ : Set ℝ))) : ContDiff ℝ ∞ (fun x => f (q x)) :=
        contDiffOn_univ.mp (hf.comp ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const).contDiffOn
          (fun x _ => ⟨⟨ht,mem_univ x⟩,mem_univ β⟩))
      have jet {k : ℕ} (hk : k ∈ Finset.Icc 1 n) := slice ((reg k hk).fderiv_of_isOpen hΩ (m := ∞) (by simp))
      have hvel := (slice (reg n jn)).fst
      have hder : ContDiff ℝ ∞ (fun x => (profileAngleDerivative (V 1) (q x)).fst) :=
        ((jet j1).clm_apply contDiff_const).fst
      obtain ⟨lo,vn,wa⟩ := (lower t ht).2 β hβ
      obtain ⟨kv,ks⟩ := known V (fun x => m (t,x)) t β hH hR hμ hμ₁ sm (lower t ht).1 (by
        intro k hk hkn
        have hki := Finset.mem_Icc.mpr ⟨hk,hkn.le⟩
        obtain ⟨gu,gs,gd,ga⟩ := lo k hk hkn
        exact ⟨slice (reg k hki),gu,gs,fun i => ⟨(jet hki).clm_apply contDiff_const,gd i⟩,
          fun h₂ => ⟨(jet hki).clm_apply contDiff_const,ga h₂⟩⟩)
      let a (x : Space) := ⟪m (t,x),(V n (q x)).fst⟫_ℝ
      let e (x : Space) := a x • (profileAngleDerivative (V 1) (q x)).fst
      have ha : ContDiff ℝ ∞ a := sm.inner ℝ hvel
      have he : ContDiff ℝ ∞ e := ha.smul hder
      have ab := SpatialGevreySup.bilinear J sm hvel (zero_le_one.trans hH) (by positivity) hR (lower t ht).1 vn
      have eb := SpatialGevreyL2.bilinear L ha hder (by positivity) (by positivity) (by positivity : 0 ≤ 2*R) ab
        (spatialGevreyL2_mono (by positivity) hR le_rfl (by linarith : R ≤ 2*R) wa)
      let v (x : Space) := (profileKnownForce n (m (t,x)) V (q x)).fst
      have gv (x : Space) : (G (q x)).fst = v x+e x := rfl
      have hv : ContDiff ℝ ∞ v := by
        have f : v = (fun x => (G (q x)).fst-e x) := funext fun x => (by rw [gv,add_sub_cancel_right])
        rw [f]
        exact (slice hG).fst.sub he
      constructor
      · change SpatialGevreyL2 (fun x => (G (q x)).fst) _ _
        simp_rw [gv]
        convert kv.add hv he eb using 1
        dsimp only [C]
        ring
      · have gs (x : Space) : (G (q x)).snd = (profileKnownForce n (m (t,x)) V (q x)).snd := add_zero _
        change SpatialGevreyL2 (fun x => (G (q x)).snd) _ _
        simp_rw [gs]
        exact spatialGevreyL2_mono (by positivity) (by positivity) (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hJ₀) (by positivity)) (by positivity)) le_rfl ks
    have part {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (π : SoundState →L[ℝ] E)
        {B : ℝ} (hB : 0 ≤ B) (g : ∀ β ∈ Icc 0 p, SpatialGevreyL2 (fun x => π (G ((t,x),β))) B (2*(2*R))) :
        SpatialGevreyL2 (fun x => π (F (t,x))) B (2*(2*R)) := by
      have av := spatialGevreyL2_angleAverage hp hB (by positivity) (π.contDiff.comp sg) g
      have read (x : Space) : π (F (t,x)) = -averageOf p (fun β => π (G ((t,x),β))) := by
        rw [eq (show (t,x) ∈ O from ⟨ht,mem_univ x⟩),map_neg]
        unfold averageOf
        have sliceβ : Continuous (fun β : ℝ => (x,β)) := continuous_const.prodMk continuous_id
        have hβ := sg.continuous.comp sliceβ
        change Continuous (fun β : ℝ => G ((t,x),β)) at hβ
        rw [map_smul,π.intervalIntegral_comp_comm (hβ.intervalIntegrable 0 p)]
      simp_rw [read]
      exact av.neg (averageOf_joint_contDiff hp.le (π.contDiff.comp sg))
    exact ⟨part (fst ℝ Space ℝ) (by positivity) (fun β hβ => (raw β hβ).1),
      part (snd ℝ Space ℝ) (by positivity) (fun β hβ => (raw β hβ).2)⟩
  intro t ht
  exact ⟨spatialGevreyL2_closed_of_interior hT hK hF.fst (fun s hs x hx => congrArg Prod.fst (off s hs x hx))
    (fun s hs => (interior s hs).1) ht,
    spatialGevreyL2_closed_of_interior hT hK hF.snd (fun s hs x hx => congrArg Prod.snd (off s hs x hx))
    (fun s hs => (interior s hs).2) ht⟩

end ChaplyginBlowup.Seed
