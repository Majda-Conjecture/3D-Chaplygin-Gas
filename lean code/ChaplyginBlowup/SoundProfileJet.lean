import ChaplyginBlowup.SoundNewtonRemainder
import ChaplyginBlowup.NewtonianPoisson
import Mathlib.Tactic.Module

/-! Exact first-order polynomial of the Chaplygin sound-speed equations,
evaluated on the physical values and first derivatives of a state. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace ContDiff

namespace ChaplyginBlowup.Acoustic

open Newtonian

abbrev SoundState := Space × ℝ
abbrev SoundJet := SpaceTime →L[ℝ] SoundState

private def jetGradient (D : SoundJet) : Space :=
  ∑ i : Fin 3, (D (0,axis i)).snd • axis i

private def jetDivergence (D : SoundJet) : ℝ :=
  ∑ i : Fin 3, (D (0,axis i)).fst i

/-- Spatial part of the original first-order operator, bilinear in its
coefficient state and the genuine first derivative of its input. -/
def soundSpaceOperator : SoundState →ₗ[ℝ] SoundJet →ₗ[ℝ] SoundState where
  toFun U :=
    { toFun := fun D => ((D (0,U.1)).1 - U.2 • jetGradient D,
        (D (0,U.1)).2 - U.2 * jetDivergence D)
      map_add' := by
        intro D E
        have h₁ : jetGradient (D+E) = jetGradient D + jetGradient E := by
          simp only [jetGradient,add_apply,Prod.snd_add,add_smul,Finset.sum_add_distrib]
        have h₂ : jetDivergence (D+E) = jetDivergence D + jetDivergence E := by
          simp only [jetDivergence,add_apply,Prod.fst_add,PiLp.add_apply,Finset.sum_add_distrib]
        apply Prod.ext
        · simp only [h₁,add_apply,Prod.fst_add,smul_add]
          abel
        · simp only [h₂,add_apply,Prod.snd_add,mul_add]
          ring
      map_smul' := by
        intro r D
        have h₁ : jetGradient (r • D) = r • jetGradient D := by
          simp only [jetGradient,smul_apply,Prod.smul_snd,smul_eq_mul,Finset.smul_sum,smul_smul]
        have h₂ : jetDivergence (r • D) = r * jetDivergence D := by
          simp only [jetDivergence,smul_apply,Prod.smul_fst,PiLp.smul_apply,smul_eq_mul,Finset.mul_sum]
        apply Prod.ext
        · simp only [h₁,smul_apply,Prod.smul_fst,smul_sub,smul_smul,RingHom.id_apply]
          rw [mul_comm U.2 r]
        · simp only [h₂,smul_apply,Prod.smul_snd,smul_eq_mul,RingHom.id_apply]
          ring }
  map_add' := by
    intro U V
    apply LinearMap.ext
    intro D
    have h : ((0:ℝ),(U+V).1) = (0,U.1)+(0,V.1) := by simp
    apply Prod.ext
    · change (D (0,(U+V).1)).1 - (U+V).2 • jetGradient D =
        ((D (0,U.1)).1 - U.2 • jetGradient D) + ((D (0,V.1)).1 - V.2 • jetGradient D)
      rw [h,map_add,Prod.fst_add,Prod.snd_add,add_smul]
      abel
    · change (D (0,(U+V).1)).2 - (U+V).2 * jetDivergence D =
        ((D (0,U.1)).2 - U.2 * jetDivergence D) + ((D (0,V.1)).2 - V.2 * jetDivergence D)
      rw [h,map_add,Prod.snd_add,Prod.snd_add]
      ring
  map_smul' := by
    intro r U
    apply LinearMap.ext
    intro D
    have h : ((0:ℝ),(r • U).1) = r • (0,U.1) := by simp
    apply Prod.ext
    · change (D (0,(r • U).1)).1 - (r • U).2 • jetGradient D =
        r • ((D (0,U.1)).1 - U.2 • jetGradient D)
      rw [h,map_smul]
      simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,smul_sub,smul_smul]
    · change (D (0,(r • U).1)).2 - (r • U).2 * jetDivergence D =
        r * ((D (0,U.1)).2 - U.2 * jetDivergence D)
      rw [h,map_smul]
      simp only [Prod.smul_snd,smul_eq_mul]
      ring

def soundJetResidual (u : SoundState) (D : SoundJet) : SoundState :=
  D (1,0) + soundSpaceOperator u D

set_option maxHeartbeats 3700000 in
theorem soundJetResidual_eq_soundResidual {v : SpaceTime → Space} {c : SpaceTime → ℝ}
    {z : SpaceTime} (hv : DifferentiableAt ℝ v z) (hc : DifferentiableAt ℝ c z) :
    soundJetResidual (v z,c z) (fderiv ℝ (fun x => (v x,c x)) z) = soundResidual v c z := by
  let D := fderiv ℝ (fun x => (v x,c x)) z
  have hD (e : SpaceTime) : D e = (fderiv ℝ v z e,fderiv ℝ c z e) := by
    rw [show D = _ from (hv.hasFDerivAt.prodMk hc.hasFDerivAt).fderiv]
    rfl
  have hG : jetGradient D = spatialGradient c z := by
    apply ext_inner_right ℝ
    intro w
    rw [spatialGradient_inner hc]
    have hw : ∑ i : Fin 3, w i • axis i = w := by
      simpa [axis] using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr w
    have hwi : ∑ i : Fin 3, w i • ((0:ℝ),axis i) = (0,w) := by
      apply Prod.ext
      · simp only [Prod.fst_sum,Prod.smul_fst,smul_zero,Finset.sum_const_zero]
      · simpa only [Prod.snd_sum,Prod.smul_snd] using hw
    change ⟪∑ i : Fin 3, (D (0,axis i)).snd • axis i,w⟫ = fderiv ℝ c z (0,w)
    rw [sum_inner,← hwi,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_smul_left,real_inner_comm w (axis i),inner_axis,hD,map_smul,smul_eq_mul]
    ring
  have hJ : jetDivergence D = spatialDivergence v z := by
    obtain ⟨t,x⟩ := z
    have he := (hv.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).fderiv
    change fderiv ℝ (fun y => v (t,y)) x = _ at he
    simp only [jetDivergence,spatialDivergence,divergence,hD,he,comp_apply,inr_apply]
  have hM : (1,v z) = ((1:ℝ),0) + (0,v z) := by simp
  apply Prod.ext
  · change (D (1,0)).fst + ((D (0,v z)).fst - c z • jetGradient D) =
      fderiv ℝ v z (1,v z) - c z • spatialGradient c z
    rw [hD,hD,hG,hM,map_add]
    abel
  · change (D (1,0)).snd + ((D (0,v z)).snd - c z * jetDivergence D) =
      fderiv ℝ c z (1,v z) - c z * spatialDivergence v z
    rw [hD,hD,hJ,hM,map_add]
    ring

set_option maxHeartbeats 4000000 in
/-- Algebra of the exact finite expansion. The four terms agree with the
linear, slow bilinear and phase bilinear terms once the true phase graph
derivative is substituted in each jet. -/
theorem soundJetResidual_finset_expand {ι : Type*} (s : Finset ι) (U : SoundState) (D : SoundJet)
    (V : ι → SoundState) (W : ι → SoundJet) :
    soundJetResidual (U+∑ j ∈ s, V j) (D+∑ j ∈ s, W j) =
      soundJetResidual U D +
      (∑ j ∈ s, (W j (1,0) + soundSpaceOperator U (W j) + soundSpaceOperator (V j) D)) +
      ∑ j ∈ s, ∑ k ∈ s, soundSpaceOperator (V j) (W k) := by
  simp only [soundJetResidual,add_apply,ContinuousLinearMap.sum_apply,map_add,map_sum,
    LinearMap.add_apply,LinearMap.sum_apply,Finset.sum_add_distrib]
  have hComm : (∑ k ∈ s, ∑ j ∈ s, soundSpaceOperator (V j) (W k)) =
      ∑ j ∈ s, ∑ k ∈ s, soundSpaceOperator (V j) (W k) := Finset.sum_comm
  rw [hComm]
  abel

/-- The two rank-one couplings of the fast symbol. -/
def soundExchange (m : Space) (W : SoundState) : SoundState :=
  (W.snd • m,⟪m,W.fst⟫)

set_option maxHeartbeats 3800000 in
theorem soundSpaceOperator_phaseJet {φ : SpaceTime → ℝ} {z : SpaceTime}
    (hφ : DifferentiableAt ℝ φ z) (U W : SoundState) :
    soundSpaceOperator U ((fderiv ℝ φ z).smulRight W) =
      ⟪spatialGradient φ z,U.fst⟫ • W - U.snd • soundExchange (spatialGradient φ z) W := by
  let m := spatialGradient φ z
  let D := (fderiv ℝ φ z).smulRight W
  have hE (e : Space) : D (0,e) = ⟪m,e⟫ • W := by
    rw [show D (0,e) = (fderiv ℝ φ z (0,e)) • W from rfl,← spatialGradient_inner hφ]
  have hM : ∑ i : Fin 3, m i • axis i = m := by
    simpa [axis] using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr m
  have hG : jetGradient D = W.snd • m := by
    change (∑ i : Fin 3, (D (0,axis i)).snd • axis i) = _
    rw [← hM,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hE,inner_axis,Prod.smul_snd,smul_comm]
    simp only [smul_smul,smul_eq_mul]
  have hJ : jetDivergence D = ⟪m,W.fst⟫ := by
    change (∑ i : Fin 3, (D (0,axis i)).fst i) = _
    conv_rhs => rw [← hM]
    simp only [hE,inner_axis,Prod.smul_fst,PiLp.smul_apply,smul_eq_mul,sum_inner,real_inner_smul_left]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm W.fst (axis i),inner_axis]
  change ((D (0,U.fst)).fst - U.snd • jetGradient D,
    (D (0,U.fst)).snd - U.snd * jetDivergence D) = _
  rw [hE,hG,hJ]
  rfl

/-- With the material phase equation, the transport part of the fast
operator cancels identically. -/
theorem soundFastSymbol_of_material_phase {φ : SpaceTime → ℝ} {v : SpaceTime → Space}
    {z : SpaceTime} (hφ : DifferentiableAt ℝ φ z)
    (hPhase : materialDerivative v φ z = 0) (c : ℝ) (W : SoundState) :
    ((fderiv ℝ φ z).smulRight W) (1,0) +
      soundSpaceOperator (v z,c) ((fderiv ℝ φ z).smulRight W) =
        -c • soundExchange (spatialGradient φ z) W := by
  rw [soundSpaceOperator_phaseJet hφ]
  have h : fderiv ℝ φ z (1,0) + ⟪spatialGradient φ z,v z⟫ = 0 := by
    rw [spatialGradient_inner hφ,← map_add]
    simpa only [materialDerivative,Prod.mk_add_mk,add_zero,zero_add] using hPhase
  change fderiv ℝ φ z (1,0) • W +
    (⟪spatialGradient φ z,v z⟫ • W - c • soundExchange (spatialGradient φ z) W) =
    -c • soundExchange (spatialGradient φ z) W
  rw [← add_sub_assoc,← add_smul,h,zero_smul,zero_sub,neg_smul]

/-- The fast bilinear term with a transverse coefficient vanishes for
every angular derivative. The transverse condition is preserved in the
only other highest-order fast term. -/
theorem soundFast_triangular (m a : Space) (h : ⟪m,a⟫ = 0) (U W : SoundState) (f : ℝ) :
    ⟪m,a⟫ • W - (0:ℝ) • soundExchange m W = 0 ∧
      ⟪m,U.fst⟫ • ((f • a,0) : SoundState) - U.snd • soundExchange m (f • a,0) =
        (⟪m,U.fst⟫ • (f • a),0) := by
  have hA : soundExchange m (f • a,0) = 0 := by
    rw [soundExchange,zero_smul,real_inner_smul_right,h,mul_zero]
    rfl
  simp [h,hA]

/-- Inverse of the fast symbol on the longitudinal velocity and sound
components, with the perpendicular velocity left for the transport equation. -/
def phaseAcousticInverse (c : ℝ) (m : Space) (F : SoundState) : SoundState :=
  ((-F.snd / (c*‖m‖^2)) • m, -⟪m,F.fst⟫ / (c*‖m‖^2))

theorem soundFast_acousticInverse {c : ℝ} {m : Space} (hc : c ≠ 0) (hm : m ≠ 0)
    (F : SoundState) :
    -c • soundExchange m (phaseAcousticInverse c m F) =
      ((⟪m,F.fst⟫ / ‖m‖^2) • m,F.snd) := by
  have hn : ‖m‖ ≠ 0 := norm_ne_zero_iff.2 hm
  apply Prod.ext
  · change -c • ((-⟪m,F.fst⟫ / (c*‖m‖^2)) • m) = (⟪m,F.fst⟫ / ‖m‖^2) • m
    rw [smul_smul]
    congr 1
    field_simp [hc,hn] <;> ring
  · change -c * ⟪m,(-F.snd / (c*‖m‖^2)) • m⟫ = F.snd
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp [hc,hn] <;> ring

end ChaplyginBlowup.Acoustic
