import ChaplyginBlowup.OrderedDerivatives
import ChaplyginBlowup.AcousticGlobalFluxLimit

/-! Derive the higher-order acoustic equations and the mass constraint on an open spacetime region.
Ordered spatial derivatives commute with the time derivative, the spatial gradient, and the divergence. -/

noncomputable section

open Set Filter ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace Topology

namespace ChaplyginBlowup.Acoustic

def spatialDirection (i : Fin 3) : SpaceTime := (0, axis i)

def spatialDirections {n : ℕ} (I : Fin n → Fin 3) : List SpaceTime :=
  List.ofFn (fun k => spatialDirection (I k))

def spatialDivergence (u : SpaceTime → Space) (z : SpaceTime) : ℝ :=
  divergence (fun x => u (z.1,x)) z.2

theorem spatialGradient_coordinate {u : SpaceTime → ℝ} {z : SpaceTime}
    (hu : DifferentiableAt ℝ u z) (i : Fin 3) :
    spatialGradient u z i = directional (spatialDirection i) u z := by
  rw [← Newtonian.inner_axis]
  exact spatialGradient_inner hu _

theorem spatialGradient_contDiffOn {O : Set SpaceTime} (hO : IsOpen O)
    {u : SpaceTime → ℝ} (hu : ContDiffOn ℝ ∞ u O) : ContDiffOn ℝ ∞ (spatialGradient u) O := by
  apply (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm.contDiff.comp_contDiffOn
  apply contDiffOn_pi.mpr
  intro i
  exact (directional_contDiffOn hO (spatialDirection i) hu).congr (fun z hz =>
    spatialGradient_coordinate ((hu.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)) i)

theorem orderedDerivative_spatialGradient {O : Set SpaceTime} (hO : IsOpen O)
    (ds : List SpaceTime) {u : SpaceTime → ℝ} (hu : ContDiffOn ℝ ∞ u O) :
    EqOn (orderedDerivative ds (spatialGradient u)) (spatialGradient (orderedDerivative ds u)) O := by
  have hq (i : Fin 3) : EqOn (fun w => spatialGradient u w i) (directional (spatialDirection i) u) O :=
    fun z hz => spatialGradient_coordinate ((hu.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)) i
  intro z hz
  apply PiLp.ext
  intro i
  calc
    orderedDerivative ds (spatialGradient u) z i =
        orderedDerivative ds (fun w => spatialGradient u w i) z :=
      (orderedDerivative_map hO ds (EuclideanSpace.proj i) (spatialGradient_contDiffOn hO hu) hz).symm
    _ = orderedDerivative ds (directional (spatialDirection i) u) z :=
      orderedDerivative_congr hO ds (hq i) hz
    _ = directional (spatialDirection i) (orderedDerivative ds u) z :=
      orderedDerivative_directional hO ds (spatialDirection i) hu hz
    _ = spatialGradient (orderedDerivative ds u) z i :=
      (spatialGradient_coordinate (((orderedDerivative_contDiffOn hO ds hu).contDiffAt
        (hO.mem_nhds hz)).differentiableAt (by simp)) i).symm

theorem spatialDivergence_congr {O : Set SpaceTime} (hO : IsOpen O)
    {u v : SpaceTime → Space} (h : EqOn u v O) :
    EqOn (spatialDivergence u) (spatialDivergence v) O := by
  rintro ⟨t,x⟩ hz
  have hslice : Continuous (fun y : Space => (t,y)) := continuous_const.prodMk continuous_id
  have he : (fun y => u (t,y)) =ᶠ[𝓝 x] (fun y => v (t,y)) :=
    Filter.mem_of_superset (hslice.continuousAt.preimage_mem_nhds (hO.mem_nhds hz)) (fun y hy => h hy)
  simp only [spatialDivergence, divergence, he.fderiv_eq (𝕜 := ℝ)]

theorem spatialDivergence_contDiffOn {O : Set SpaceTime} (hO : IsOpen O)
    {u : SpaceTime → Space} (hu : ContDiffOn ℝ ∞ u O) : ContDiffOn ℝ ∞ (spatialDivergence u) O := by
  have hs : ContDiffOn ℝ ∞ (fun z => ∑ i : Fin 3, directional (spatialDirection i) u z i) O := by
    apply ContDiffOn.sum
    intro i _
    exact (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (directional_contDiffOn hO (spatialDirection i) hu)
  exact hs.congr (fun _ hz => divergence_spatial_eq
    ((hu.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)))

theorem spatialDivergence_add {u v : SpaceTime → Space} {z : SpaceTime}
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    spatialDivergence (fun w => u w + v w) z = spatialDivergence u z + spatialDivergence v z := by
  unfold spatialDivergence
  rw [divergence_spatial_eq (hu.fun_add hv), divergence_spatial_eq hu,
    divergence_spatial_eq hv, fderiv_fun_add hu hv, ← Finset.sum_add_distrib]
  rfl

theorem orderedDerivative_spatialDivergence {O : Set SpaceTime} (hO : IsOpen O)
    (ds : List SpaceTime) {u : SpaceTime → Space} (hu : ContDiffOn ℝ ∞ u O) :
    EqOn (orderedDerivative ds (spatialDivergence u)) (spatialDivergence (orderedDerivative ds u)) O := by
  let h (i : Fin 3) (z : SpaceTime) := directional (spatialDirection i) u z i
  have hh (i : Fin 3) : ContDiffOn ℝ ∞ (h i) O :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (directional_contDiffOn hO (spatialDirection i) hu)
  have he : EqOn (spatialDivergence u) (fun z => ∑ i, h i z) O :=
    fun _ hz => divergence_spatial_eq ((hu.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp))
  intro z hz
  rw [orderedDerivative_congr hO ds he hz,
    orderedDerivative_finset_sum hO ds Finset.univ h (fun i _ => hh i) hz, spatialDivergence,
    divergence_spatial_eq (((orderedDerivative_contDiffOn hO ds hu).contDiffAt
      (hO.mem_nhds hz)).differentiableAt (by simp))]
  apply Finset.sum_congr rfl
  intro i _
  exact (orderedDerivative_map hO ds (EuclideanSpace.proj i)
    (directional_contDiffOn hO (spatialDirection i) hu) hz).trans
    (congrArg (fun y : Space => y i) (orderedDerivative_directional hO ds _ hu hz))

theorem vectorFluxMap_contDiffOn {k : WithTop ℕ∞} {O : Set SpaceTime}
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ContDiffOn ℝ k c O) (hc₀ : ∀ z ∈ O, c z ≠ 0) (hv : ContDiffOn ℝ k v O) :
    ContDiffOn ℝ k (fun z => vectorFluxMap (c z) (v z)) O :=
  ((hc.inv hc₀).smul contDiffOn_const).sub (contDiffOn_const.smulRight hv)

theorem scalarFluxMap_contDiffOn {k : WithTop ℕ∞} {O : Set SpaceTime}
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ContDiffOn ℝ k c O) (hv : ContDiffOn ℝ k v O) :
    ContDiffOn ℝ k (fun z => scalarFluxMap (c z) (v z)) O :=
  ((hc.pow 3).smul contDiffOn_const).sub
    (((innerSL ℝ (E := Space)).contDiff.comp_contDiffOn hv).clm_comp contDiffOn_const)

/-- The differentiated acoustic equations with the same principal operators.
The sources are the corresponding derivatives of the original sources plus
the exact commutators of the two fluxes with the ordered derivative. -/
theorem ordered_acoustic_equations {O : Set SpaceTime} (hO : IsOpen O)
    {c ψ p f G : SpaceTime → ℝ} {v : SpaceTime → Space} (ds : List SpaceTime)
    (hc : ContDiffOn ℝ ∞ c O) (hc₀ : ∀ z ∈ O, c z ≠ 0)
    (hv : ContDiffOn ℝ ∞ v O) (hψ : ContDiffOn ℝ ∞ ψ O) (hp : ContDiffOn ℝ ∞ p O)
    (hf : ContDiffOn ℝ ∞ f O) (hG : ContDiffOn ℝ ∞ G O) :
    let U := fun z => (p z, spatialGradient ψ z)
    let A := fun z => scalarFluxMap (c z) (v z)
    let J := fun z => vectorFluxMap (c z) (v z)
    let ψI := orderedDerivative ds ψ
    let pI := orderedDerivative ds p
    let UI := fun z => (pI z, spatialGradient ψI z)
    EqOn (timePartial ψ) (fun z => A z (U z) + f z) O →
    EqOn (timePartial p) (fun z => spatialDivergence (fun w => J w (U w)) z + G z) O →
    EqOn (timePartial ψI) (fun z => A z (UI z) + (orderedDerivative ds f z + orderedCommutator ds A U z)) O ∧
    EqOn (timePartial pI) (fun z => spatialDivergence (fun w => J w (UI w)) z +
        (orderedDerivative ds G z + spatialDivergence (orderedCommutator ds J U) z)) O := by
  intro U A J ψI pI UI hφ hπ
  have hq := spatialGradient_contDiffOn hO hψ
  have hU : ContDiffOn ℝ ∞ U O := hp.prodMk hq
  have hA : ContDiffOn ℝ ∞ A O := scalarFluxMap_contDiffOn hc hv
  have hJ : ContDiffOn ℝ ∞ J O := vectorFluxMap_contDiffOn hc hc₀ hv
  have hUI : ContDiffOn ℝ ∞ UI O := (orderedDerivative_contDiffOn hO ds hp).prodMk
    (spatialGradient_contDiffOn hO (orderedDerivative_contDiffOn hO ds hψ))
  have hId : EqOn (orderedDerivative ds U) UI O := by
    intro z hz
    exact (orderedDerivative_prod hO ds hp hq hz).trans
      (congrArg (fun q => (pI z,q)) (orderedDerivative_spatialGradient hO ds hψ hz))
  have eq_mul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (B : SpaceTime → (ℝ × Space) →L[ℝ] E) :
      EqOn (orderedDerivative ds (fun w => B w (U w)))
        (fun w => B w (UI w) + orderedCommutator ds B U w) O := by
    intro z hz
    change _ = B z (UI z) + (orderedDerivative ds (fun w => B w (U w)) z - B z (orderedDerivative ds U z))
    rw [hId hz, add_sub_cancel]
  have hJB := hJ.clm_apply hU
  have hJc := orderedCommutator_contDiffOn hO ds hJ hU
  have htψ : EqOn (orderedDerivative ds (timePartial ψ)) (timePartial ψI) O :=
    orderedDerivative_directional hO ds (1,0) hψ
  have htp : EqOn (orderedDerivative ds (timePartial p)) (timePartial pI) O :=
    orderedDerivative_directional hO ds (1,0) hp
  refine ⟨?_, ?_⟩
  · intro z hz
    rw [← htψ hz, orderedDerivative_congr hO ds hφ hz,
      orderedDerivative_add hO ds (hA.clm_apply hU) hf hz]
    dsimp only
    rw [eq_mul A hz]
    exact (add_assoc _ _ _).trans (congrArg (fun r : ℝ => A z (UI z) + r) (add_comm _ _))
  · intro z hz
    rw [← htp hz, orderedDerivative_congr hO ds hπ hz,
      orderedDerivative_add hO ds (spatialDivergence_contDiffOn hO hJB) hG hz]
    dsimp only
    rw [orderedDerivative_spatialDivergence hO ds hJB hz,
      spatialDivergence_congr hO (eq_mul J) hz,
      spatialDivergence_add (((hJ.clm_apply hUI).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp))
        ((hJc.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp))]
    abel

/-- Strong form of the differentiated mass equation. Moving the density
commutator into the forcing yields the factor `ρ⁻¹` in the paper's pressure
identity. All derivatives are evaluated in the same open region. -/
theorem ordered_mass_constraint {O : Set SpaceTime} (hO : IsOpen O) (ds : List SpaceTime)
    {ρ β : SpaceTime → ℝ} {H : SpaceTime → Space}
    (hρ : ContDiffOn ℝ ∞ ρ O) (hρ₀ : ∀ z ∈ O, ρ z ≠ 0)
    (hβ : ContDiffOn ℝ ∞ β O) (hH : ContDiffOn ℝ ∞ H O)
    (h : EqOn (spatialDivergence (fun z => ρ z • (H z - spatialGradient β z))) 0 O) :
    let A := fun z => ρ z • ContinuousLinearMap.id ℝ Space
    let V := fun z => H z - spatialGradient β z
    let J := fun z => orderedDerivative ds H z + (ρ z)⁻¹ • orderedCommutator ds A V z
    EqOn (spatialDivergence (fun z => ρ z •
      (J z - spatialGradient (orderedDerivative ds β) z))) 0 O := by
  intro A V J
  let K := fun z => ρ z • (J z - spatialGradient (orderedDerivative ds β) z)
  have hq := spatialGradient_contDiffOn hO hβ
  have hA : ContDiffOn ℝ ∞ A O := hρ.smul contDiffOn_const
  have hV : ContDiffOn ℝ ∞ V O := hH.sub hq
  have he : EqOn (orderedDerivative ds (fun z => A z (V z))) K O := by
    intro z hz
    have hD : orderedDerivative ds V z =
        orderedDerivative ds H z - spatialGradient (orderedDerivative ds β) z := by
      change orderedDerivative ds (fun w => H w - spatialGradient β w) z = _
      rw [orderedDerivative_sub hO ds hH hq hz]
      dsimp only
      rw [orderedDerivative_spatialGradient hO ds hβ hz]
    calc
      orderedDerivative ds (fun w => A w (V w)) z =
          A z (orderedDerivative ds V z) + orderedCommutator ds A V z := by
        unfold orderedCommutator
        abel
      _ = K z := by
        rw [hD]
        change ρ z • (orderedDerivative ds H z - spatialGradient (orderedDerivative ds β) z) +
          orderedCommutator ds A V z = ρ z •
            ((orderedDerivative ds H z + (ρ z)⁻¹ • orderedCommutator ds A V z) -
              spatialGradient (orderedDerivative ds β) z)
        simp only [smul_sub, smul_add, smul_smul, mul_inv_cancel₀ (hρ₀ z hz), one_smul]
        exact sub_add_eq_add_sub _ _ _
  intro z hz
  change spatialDivergence K z = 0
  calc
    _ = spatialDivergence (orderedDerivative ds (fun w => A w (V w))) z :=
      (spatialDivergence_congr hO he hz).symm
    _ = orderedDerivative ds (spatialDivergence (fun w => A w (V w))) z :=
      (orderedDerivative_spatialDivergence hO ds (hA.clm_apply hV) hz).symm
    _ = 0 := by
      have hh := orderedDerivative_congr hO ds h hz
      change orderedDerivative ds (spatialDivergence (fun w => A w (V w))) z =
        orderedDerivative ds (fun _ => 0) z at hh
      simpa only [orderedDerivative_zero, Pi.zero_apply] using hh

end ChaplyginBlowup.Acoustic
