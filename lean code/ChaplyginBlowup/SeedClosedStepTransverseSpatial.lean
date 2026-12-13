import ChaplyginBlowup.SeedMeanIntegrandZeroTime
import ChaplyginBlowup.SeedFiniteTransverseSpatialBudget
import ChaplyginBlowup.SeedTransverseClosedReadout

/-! The signed forcing of the actual transverse transport equation, at
any finite layer. The raw profile bounds and the mean velocity feed the
same projected field. The estimate has no time integration loss. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle

theorem exists_closedStep_transverse_force_grade (k : ℕ) (hk : 2 ≤ k)
    {B Rm P : ℝ} (hB : 0 ≤ B) (hRm : 0 < Rm) (hP : 1 ≤ P) :
    ∃ C base D : ℝ, 0 < C ∧ 1 ≤ base ∧ 0 < D ∧
      ∀ {T p H R μ : ℝ}, 0 < T → 0 < p → 1 ≤ H → 0 < R → 0 ≤ μ → μ ≤ 1 →
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
      let Ω := S ×ˢ (univ : Set ℝ)
      let y := base+H+4*R+D*H^3
      ∀ (Z F L : SpaceTime → SoundState) (m : SpaceTime → Space) (V : ℕ → SoundProfile)
        (κ : SpaceTime × ℝ → Space) (U : SoundProfile) (J J' K : Set Space),
      let v (z : SpaceTime) := (Z z).fst
      let a (t θ : ℝ) (x : Space) := ((fderivWithin ℝ (V 1) Ω ((t,x),θ)) (0,1)).fst
      ClosedProfileStepEquations T p k Z L m V κ U J J' →
      ContDiffOn ℝ ∞ Z S → ContDiffOn ℝ ∞ m S → (∀ z ∈ S, ‖m z‖^2 ∈ Icc P⁻¹ P) →
      (∀ z ∈ O, materialDerivative v m z = -(velocityJacobian v z).adjoint (m z)) →
      ContDiffOn ℝ ∞ F S → ContDiffOn ℝ ∞ L S → (∀ i ∈ Finset.Icc 1 k, ContDiffOn ℝ ∞ (V i) Ω) →
      (∀ e ∈ Ω, ∃ q : ℝ, (V k e).fst = q • m e.1) → IsCompact J → IsCompact K →
      (∀ t ∈ I, ∀ x ∉ J, F (t,x) = 0) →
      (∀ i ∈ Finset.Icc 1 k, ∀ t ∈ I, ∀ x ∉ K, ∀ θ, V i ((t,x),θ) = 0) →
      EqOn (soundJetLinearizationWithin S Z L) F S →
      EqOn F (fun z => -averageOf p (fun θ => profileKnownForce k (m z) V (z,θ)+
        (⟪m z,(V k (z,θ)).fst⟫_ℝ • (profileAngleDerivative (V 1) (z,θ)).fst,0))) O →
      (∀ t : I, SpatialGevreySup (fun x => m (t,x)) B Rm ∧
        SpatialGevreySup (fun x => velocityJacobian v (t,x)) (H*μ) R ∧
        SpatialGevreySup (fun x => (Z (t,x)).snd) H R ∧ SpatialGevreyL2 (fun x => (L (t,x)).fst) (H*μ) R ∧
        ∀ θ ∈ Icc 0 p, SpatialGevreySup (a t θ) (H*μ) R ∧
          SpatialGevreyL2 (fun x => (V k ((t,x),θ)).fst) (H*μ) R ∧
          SpatialGevreyL2 (fun x => (V k ((t,x),θ)).snd) (H*μ^2) R ∧ MeanSourceTimeInputs T μ H R k 0 t m V θ) →
      ∃ Rt : SoundProfile, ContDiffOn ℝ ∞ Rt Ω ∧
        (∀ z ∈ S, Function.Periodic (fun θ => Rt (z,θ)) p ∧ averageOf p (fun θ => Rt (z,θ)) = 0) ∧
        (∀ t ∈ I, ∀ x ∉ J, ∀ θ, Rt ((t,x),θ) = 0) ∧
        (∀ e ∈ Ω, fderivWithin ℝ (fun z => κ (z,e.2)) S e.1 (1,v e.1) =
          Ray.amplitudeRhs (velocityJacobian v e.1) (m e.1) (κ e)-phaseTransverse (m e.1) (Rt e).fst) ∧
        ∀ (t : I) θ, θ ∈ Icc 0 p → SpatialGevreyL2
          (fun x => -(phaseTransverse (m (t,x)) (Rt ((t,x),θ)).fst)) (C*y^3*μ^2) (2*(8*y)) := by
  obtain ⟨Ci,hi,integrand⟩ := exists_closed_meanIntegrand_spatial_grades k hk
  obtain ⟨Cf,hf,mean⟩ := closedMeanSource_spatial_and_time k hk
  obtain ⟨C,base,hC,hb,geom⟩ := exists_finite_transverse_spatial_budget hB hRm hP
  refine ⟨C,base,Ci+Cf,hC,hb,add_pos hi hf,?_⟩
  intro T p H R μ hT hp hH hR hμ hu I S O Ω y Z F L m V κ U J J' K v a step hZ hm range move hF hL reg par hJ hK offF off eq form input
  have hn (z) (hz : z ∈ S) : m z ≠ 0 := by
    intro ez
    have pos := (inv_pos.mpr (zero_lt_one.trans_le hP)).trans_le (range z hz).1
    simp [ez] at pos
  have j1 : 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩
  have jk : k ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩
  obtain ⟨Rt',_,rate',openRead⟩ := ClosedProfileStepEquations.transverse_from_actual_mean step hZ hm hn move hL (reg k jk) par eq form
  obtain ⟨_,_,Rt,_,hRt,_,_,_,per,_,offRt,_,rate,_⟩ := step
  have same (e : SpaceTime × ℝ) (he : e ∈ Ω) :
      phaseTransverse (m e.1) (Rt e).fst = phaseTransverse (m e.1) (Rt' e).fst := by
    simpa only [sub_right_inj] using (rate e he).symm.trans (rate' e he)
  refine ⟨Rt,hRt,per,offRt,rate,?_⟩
  have lower (t : I) (θ) (hθ : θ ∈ Icc 0 p) : MeanSourceTimeInputs T μ H R k 0 t m V θ :=
    ((input t).2.2.2.2 θ hθ).2.2.2
  have mf := mean hH hT hp hR.le hμ hu 0 m V F J hJ hF offF hm reg form lower
  have hH₀ := zero_le_one.trans hH
  have h₁ : 0 ≤ Ci*H^3 := mul_nonneg hi.le (pow_nonneg hH₀ _)
  have h₂ : 0 ≤ Cf*H^3 := mul_nonneg hf.le (pow_nonneg hH₀ _)
  have yEq : y = base+H+4*R+(Ci*H^3+Cf*H^3) := by dsimp only [y]; ring
  have by' : base ≤ y := by rw [yEq]; linarith
  have Hy : H ≤ y := by rw [yEq]; linarith
  have Ry : R ≤ y := by rw [yEq]; linarith
  have R4 : 2*(2*R) ≤ y := by rw [yEq]; linarith
  have iy : Ci*H^3 ≤ y := by rw [yEq]; linarith
  have fy : Cf*H^3 ≤ y := by rw [yEq]; linarith
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hG := meanProfileIntegrandWithin_contDiffOn hs (by omega : 1 ≤ k) hm reg
  intro t θ hθ
  have zmem (x : Space) : (t.val,x) ∈ S := ⟨t.property,mem_univ x⟩
  have emem (x : Space) : ((t.val,x),θ) ∈ Ω := ⟨zmem x,mem_univ θ⟩
  have sl {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : SpaceTime → E}
      (sm : ContDiffOn ℝ ∞ f S) : ContDiff ℝ ∞ (fun x : Space => f (t,x)) := contDiffOn_univ.mp
    (sm.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => zmem x))
  have sr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : SpaceTime × ℝ → E}
      (sm : ContDiffOn ℝ ∞ f Ω) : ContDiff ℝ ∞ (fun x : Space => f ((t,x),θ)) := contDiffOn_univ.mp
    (sm.comp ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const).contDiffOn (fun x _ => emem x))
  have er := transverse_forcing_on_closed_slab hT k (by omega) m Z F L V Rt θ hZ hm hn hL hF hRt reg
    (fun z hz => (same (z,θ) ⟨⟨Ioo_subset_Icc_self hz.1,hz.2⟩,mem_univ θ⟩).trans (openRead (z,θ) ⟨hz,mem_univ θ⟩))
  have raw := (integrand hH hT hR.le hμ hu θ m V K hK hm reg
    (fun i ij s hs x hx => off i ij s hs x hx θ) (fun t => lower t θ hθ) t).1
  obtain ⟨gm,gJ,gc,gl,angles⟩ := input t
  obtain ⟨ga,gu,gs,ind⟩ := angles θ hθ
  have ga₂ : SpatialGevreyL2 (a t θ) (H*μ) R := by
    simpa only [a,List.replicate_zero,orderedDerivativeWithin,ite_true,Nat.add_zero,pow_one] using (ind 0 le_rfl).2.2.2
  have incSup {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Space → E} {p : ℝ} (hp : 0 ≤ p)
      (g : SpatialGevreySup f (H*p) R) : SpatialGevreySup f (y*p) y :=
    spatialGevreySup_mono (mul_nonneg hH₀ hp) hR.le (mul_le_mul_of_nonneg_right Hy hp) Ry g
  have incL2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Space → E} {p : ℝ} (hp : 0 ≤ p)
      (g : SpatialGevreyL2 f (H*p) R) : SpatialGevreyL2 f (y*p) y :=
    spatialGevreyL2_mono (mul_nonneg hH₀ hp) hR.le (mul_le_mul_of_nonneg_right Hy hp) Ry g
  have sa : ContDiff ℝ ∞ (a t θ) :=
    ((sr ((reg 1 j1).fderivWithin (hs.prod uniqueDiffOn_univ) (m := ∞) (by simp))).clm_apply contDiff_const).fst
  have estimate := geom by' hμ (fun x => velocityJacobian v (t,x)) (fun x => m (t,x)) (fun x => (V k ((t,x),θ)).fst)
    (fun x => (L (t,x)).fst) (a t θ) (fun x => (meanProfileIntegrandWithin S k m V ((t,x),θ)).fst)
    (fun x => (F (t,x)).fst) (fun x => (Z (t,x)).snd) (fun x => (V k ((t,x),θ)).snd)
    (sl (closedSlab_spatialJacobian_time_derivative hT hZ.fst).1) (sl hm) (sr (reg k jk)).fst (sl hL).fst sa
    (sr hG).fst (sl hF).fst (sl hZ).snd (sr (reg k jk)).snd (fun x => range _ (zmem x)) (fun x => par _ (emem x))
    gm (incSup hμ gJ) (spatialGevreySup_mono hH₀ hR.le Hy Ry gc) (incSup hμ ga) (incL2 hμ ga₂)
    (incL2 hμ gu) (incL2 hμ gl) (incL2 (sq_nonneg μ) gs)
    (spatialGevreyL2_mono (mul_nonneg h₁ (sq_nonneg μ)) (by positivity) (mul_le_mul_of_nonneg_right iy (sq_nonneg μ)) R4 raw)
    (spatialGevreyL2_mono (mul_nonneg h₂ (sq_nonneg μ)) (by positivity) (mul_le_mul_of_nonneg_right fy (sq_nonneg μ)) R4 (mf t).1)
  have positive : SpatialGevreyL2 (fun x => phaseTransverse (m (t,x)) (Rt ((t,x),θ)).fst)
      (C*y^3*μ^2) (2*(8*y)) := by
    have read (x : Space) : phaseTransverse (m (t,x)) (Rt ((t,x),θ)).fst = _ := er (zmem x)
    simp_rw [read]
    exact estimate
  exact positive.neg ((sl (phaseTransverse_contDiffOn hm hn)).clm_apply (sr hRt).fst)

end ChaplyginBlowup.Seed
