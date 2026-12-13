import ChaplyginBlowup.AcousticLinearConjugation

/-! Derive the divergence identity for the displacement by spacetime differentiation, retaining the residual in the mass equation. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

theorem materialDerivative_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O : Set SpaceTime} (hO : IsOpen O) {v : SpaceTime → Space} {u : SpaceTime → E}
    (hv : ContDiffOn ℝ ∞ v O) (hu : ContDiffOn ℝ ∞ u O) :
    ContDiffOn ℝ ∞ (materialDerivative v u) O :=
  (hu.fderiv_of_isOpen hO (m := ∞) (by simp)).clm_apply (contDiffOn_const.prodMk hv)

theorem velocityJacobian_apply {v : SpaceTime → Space} {z : SpaceTime}
    (hv : DifferentiableAt ℝ v z) (e : Space) :
    velocityJacobian v z e = directional (0,e) v z := by
  obtain ⟨t,x⟩ := z
  have h : HasFDerivAt (fun y => v (t,y)) ((fderiv ℝ v (t,x)).comp (inr ℝ ℝ Space)) x :=
    hv.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
  unfold velocityJacobian directional
  rw [h.fderiv]
  rfl

/-- A material derivative costs one joint derivative of the transported field. -/
theorem materialDerivative_contDiffOn_one_of_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O : Set SpaceTime} (hO : IsOpen O) {v : SpaceTime → Space} {u : SpaceTime → E}
    (hv : ContDiffOn ℝ 1 v O) (hu : ContDiffOn ℝ 2 u O) :
    ContDiffOn ℝ 1 (materialDerivative v u) O :=
  (hu.fderiv_of_isOpen hO (m := 1) (by norm_num)).clm_apply (contDiffOn_const.prodMk hv)

theorem jacobian_contDiffOn_one_of_two {O : Set SpaceTime} (hO : IsOpen O)
    {v : SpaceTime → Space} (hv : ContDiffOn ℝ 2 v O) :
    ContDiffOn ℝ 1 (velocityJacobian v) O := by
  have h : ContDiffOn ℝ 1 (fun z => (fderiv ℝ v z).comp (inr ℝ ℝ Space)) O :=
    (hv.fderiv_of_isOpen hO (m := 1) (by norm_num)).clm_comp contDiffOn_const
  apply h.congr
  rintro ⟨t,x⟩ hz
  exact (((hv.contDiffAt (hO.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right t x)).fderiv

private theorem directional_contDiffOn_one_of_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O : Set SpaceTime} (hO : IsOpen O) (d : SpaceTime)
    {u : SpaceTime → E} (hu : ContDiffOn ℝ 2 u O) : ContDiffOn ℝ 1 (directional d u) O :=
  (hu.fderiv_of_isOpen hO (m := 1) (by norm_num)).clm_apply contDiffOn_const

/-- The physical divergence uses one joint derivative on an open slab. -/
theorem spatialDivergence_contDiffOn_one_of_two {O : Set SpaceTime} (hO : IsOpen O)
    {u : SpaceTime → Space} (hu : ContDiffOn ℝ 2 u O) : ContDiffOn ℝ 1 (spatialDivergence u) O := by
  have hs : ContDiffOn ℝ 1 (fun z => ∑ i : Fin 3, directional (spatialDirection i) u z i) O := by
    apply ContDiffOn.sum
    intro i _
    exact (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (directional_contDiffOn_one_of_two hO (spatialDirection i) hu)
  exact hs.congr (fun _ hz => divergence_spatial_eq
    ((hu.contDiffAt (hO.mem_nhds hz)).differentiableAt (by norm_num)))

theorem directional_comm_contDiffTwo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O : Set SpaceTime} (hO : IsOpen O) (d e : SpaceTime) {u : SpaceTime → E}
    (hu : ContDiffOn ℝ 2 u O) {z : SpaceTime} (hz : z ∈ O) :
    directional d (directional e u) z = directional e (directional d u) z := by
  have hTwo : ContDiffAt ℝ 2 u z := hu.contDiffAt (hO.mem_nhds hz)
  have hD := ((hu.fderiv_of_isOpen hO (m := 1) (by norm_num)).contDiffAt
    (hO.mem_nhds hz)).differentiableAt one_ne_zero
  have he (a b : SpaceTime) : directional a (directional b u) z = fderiv ℝ (fderiv ℝ u) z a b := by
    unfold directional
    rw [fderiv_clm_apply hD (differentiableAt_const _)]
    simp
  rw [he,he]
  exact (hTwo.isSymmSndFDerivAt (by simp)).eq d e

private theorem directional_spatialDivergence_contDiffTwo {O : Set SpaceTime} (hO : IsOpen O)
    (d : SpaceTime) {u : SpaceTime → Space} (hu : ContDiffOn ℝ 2 u O) {z : SpaceTime} (hz : z ∈ O) :
    directional d (spatialDivergence u) z = spatialDivergence (directional d u) z := by
  let h (i : Fin 3) (x : SpaceTime) := directional (spatialDirection i) u x i
  have hEq : EqOn (spatialDivergence u) (fun x => ∑ i : Fin 3, h i x) O :=
    fun x hx => divergence_spatial_eq ((hu.contDiffAt (hO.mem_nhds hx)).differentiableAt (by norm_num))
  have hd := ((directional_contDiffOn_one_of_two hO d hu).contDiffAt (hO.mem_nhds hz)).differentiableAt one_ne_zero
  have hD (i : Fin 3) := ((directional_contDiffOn_one_of_two hO (spatialDirection i) hu).contDiffAt
    (hO.mem_nhds hz)).differentiableAt one_ne_zero
  have hh (i : Fin 3) : DifferentiableAt ℝ (h i) z :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).differentiableAt.comp z (hD i)
  rw [directional_congr hO d hEq hz]
  unfold spatialDivergence
  rw [divergence_spatial_eq hd]
  change fderiv ℝ (fun x => ∑ i : Fin 3,h i x) z d = ∑ i : Fin 3, directional (spatialDirection i) (directional d u) z i
  rw [fderiv_fun_sum (fun i _ => hh i),ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change directional d ((EuclideanSpace.proj i : Space →L[ℝ] ℝ) ∘ directional (spatialDirection i) u) z = _
  rw [directional_map _ _ (hD i),directional_comm_contDiffTwo hO d (spatialDirection i) hu hz]
  rfl

private theorem directional_transport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O : Set SpaceTime} (hO : IsOpen O) {b : SpaceTime → SpaceTime} {u : SpaceTime → E}
    (hb : ContDiffOn ℝ 1 b O) (hu : ContDiffOn ℝ 2 u O) {z : SpaceTime} (hz : z ∈ O)
    (e : SpaceTime) :
    directional e (fun w => fderiv ℝ u w (b w)) z =
      directional (b z) (directional e u) z + directional (directional e b z) u z := by
  have hA := hu.fderiv_of_isOpen hO (m := 1) (by norm_num)
  have hAz := (hA.contDiffAt (hO.mem_nhds hz)).differentiableAt (by norm_num)
  have hbz := (hb.contDiffAt (hO.mem_nhds hz)).differentiableAt (by norm_num)
  have hh := directional_clm_apply hAz (differentiableAt_const (b z)) e
  change directional e (directional (b z) u) z =
      directional e (fderiv ℝ u) z (b z) + fderiv ℝ u z (directional e (fun _ => b z) z) at hh
  simp only [directional, fderiv_const_apply, zero_apply, map_zero, add_zero] at hh
  have hh' : directional e (directional (b z) u) z = directional e (fderiv ℝ u) z (b z) := hh
  rw [directional_clm_apply hAz hbz, ← hh', directional_comm_contDiffTwo hO e (b z) hu hz]
  rfl

private theorem divergence_transport {O : Set SpaceTime} (hO : IsOpen O)
    {b : SpaceTime → SpaceTime} {u : SpaceTime → Space}
    (hb : ContDiffOn ℝ 1 b O) (hu : ContDiffOn ℝ 2 u O) {z : SpaceTime} (hz : z ∈ O) :
    spatialDivergence (fun w => fderiv ℝ u w (b w)) z =
      directional (b z) (spatialDivergence u) z +
        ∑ i : Fin 3, directional (directional (spatialDirection i) b z) u z i := by
  have h := (hu.fderiv_of_isOpen hO (m := 1) (by norm_num)).clm_apply hb
  have hd := directional_contDiffOn_one_of_two hO (b z) hu
  have he : directional (b z) (spatialDivergence u) z =
      spatialDivergence (directional (b z) u) z :=
    directional_spatialDivergence_contDiffTwo hO (b z) hu hz
  rw [he]
  unfold spatialDivergence
  rw [divergence_spatial_eq ((h.contDiffAt (hO.mem_nhds hz)).differentiableAt (by norm_num)),
    divergence_spatial_eq ((hd.contDiffAt (hO.mem_nhds hz)).differentiableAt (by norm_num)),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hs := directional_transport hO hb hu hz (spatialDirection i)
  rw [directional_comm_contDiffTwo hO (b z) (spatialDirection i) hu hz] at hs
  change directional (spatialDirection i) (fun w => fderiv ℝ u w (b w)) z i =
    directional (spatialDirection i) (directional (b z) u) z i +
      directional (directional (spatialDirection i) b z) u z i
  rw [hs, PiLp.add_apply]

private theorem spatial_directional_eq_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : SpaceTime → E) (z : SpaceTime) (x : Space) :
    directional (0,x) u z = ∑ j : Fin 3, x j • directional (spatialDirection j) u z := by
  have he : (∑ j : Fin 3, x j • axis j) = x := by
    simpa [axis] using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x
  have hs : (∑ j : Fin 3, x j • spatialDirection j) = (0,x) := by
    change (∑ j : Fin 3, x j • inr ℝ ℝ Space (axis j)) = inr ℝ ℝ Space x
    calc
      _ = inr ℝ ℝ Space (∑ j : Fin 3, x j • axis j) := by
        simp only [map_sum, map_smul]
      _ = _ := congrArg (inr ℝ ℝ Space) he
  conv_lhs => rw [← hs]
  simp only [directional, map_sum, map_smul]

private theorem spatialDivergence_smul {ρ : SpaceTime → ℝ} {u : SpaceTime → Space} {z : SpaceTime}
    (hρ : DifferentiableAt ℝ ρ z) (hu : DifferentiableAt ℝ u z) :
    spatialDivergence (fun w => ρ w • u w) z =
      ρ z * spatialDivergence u z + directional (0,u z) ρ z := by
  obtain ⟨t,x⟩ := z
  have hρs : HasFDerivAt (fun y => ρ (t,y))
      ((fderiv ℝ ρ (t,x)).comp (inr ℝ ℝ Space)) x :=
    hρ.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
  have hus : HasFDerivAt (fun y => u (t,y))
      ((fderiv ℝ u (t,x)).comp (inr ℝ ℝ Space)) x :=
    hu.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
  change divergence (fun y => ρ (t,y) • u (t,y)) x =
    ρ (t,x) * divergence (fun y => u (t,y)) x + directional (0,u (t,x)) ρ (t,x)
  rw [divergence_scalar_velocity hρs.differentiableAt hus.differentiableAt, hρs.fderiv]
  rfl

private theorem divergence_material_sub_jacobian {O : Set SpaceTime} (hO : IsOpen O)
    {v y : SpaceTime → Space} (hv : ContDiffOn ℝ 2 v O) (hy : ContDiffOn ℝ 2 y O) :
    EqOn (spatialDivergence (fun w => materialDerivative v y w -
      velocityJacobian v w (y w))) (fun z =>
        materialDerivative v (spatialDivergence y) z - directional (0,y z) (spatialDivergence v) z) O := by
  let b (z : SpaceTime) : SpaceTime := (1,v z)
  let a (z : SpaceTime) : SpaceTime := (0,y z)
  have hb : ContDiffOn ℝ 1 b O := contDiffOn_const.prodMk (hv.of_le (by norm_num))
  have ha : ContDiffOn ℝ 1 a O := contDiffOn_const.prodMk (hy.of_le (by norm_num))
  have hA : EqOn (fun w => velocityJacobian v w (y w)) (fun w => fderiv ℝ v w (a w)) O :=
    fun w hw => velocityJacobian_apply ((hv.contDiffAt (hO.mem_nhds hw)).differentiableAt (by norm_num)) _
  have hDy := materialDerivative_contDiffOn_one_of_two hO (hv.of_le (by norm_num)) hy
  have hAy := (jacobian_contDiffOn_one_of_two hO hv).clm_apply (hy.of_le (by norm_num))
  intro z hz
  have hsub : spatialDivergence (fun w => materialDerivative v y w - velocityJacobian v w (y w)) z =
      spatialDivergence (materialDerivative v y) z -
        spatialDivergence (fun w => velocityJacobian v w (y w)) z := by
    have hd := (hDy.contDiffAt (hO.mem_nhds hz)).differentiableAt (by norm_num)
    have he := (hAy.contDiffAt (hO.mem_nhds hz)).differentiableAt (by norm_num)
    unfold spatialDivergence
    rw [divergence_spatial_eq (hd.fun_sub he), divergence_spatial_eq hd, divergence_spatial_eq he,
      fderiv_fun_sub hd he, ← Finset.sum_sub_distrib]
    rfl
  have hp {u : SpaceTime → Space} (hu : DifferentiableAt ℝ u z) (k : ℝ) (e : SpaceTime) :
      directional e (fun w => (k,u w)) z = (0,directional e u z) := by
    change fderiv ℝ (fun w => (k,u w)) z e = (0,fderiv ℝ u z e)
    rw [((hasFDerivAt_const k z).prodMk hu.hasFDerivAt).fderiv]
    rfl
  have hb' (i : Fin 3) : directional (spatialDirection i) b z =
      (0,directional (spatialDirection i) v z) := hp
    ((hv.contDiffAt (hO.mem_nhds hz)).differentiableAt (by norm_num)) _ _
  have ha' (i : Fin 3) : directional (spatialDirection i) a z =
      (0,directional (spatialDirection i) y z) := hp
    ((hy.contDiffAt (hO.mem_nhds hz)).differentiableAt (by norm_num)) _ _
  have hcon (f g : SpaceTime → Space) (i : Fin 3) :
      directional (0,directional (spatialDirection i) g z) f z i =
        ∑ j : Fin 3, directional (spatialDirection i) g z j * directional (spatialDirection j) f z i := by
    rw [spatial_directional_eq_sum]
    change (EuclideanSpace.proj i) (∑ j : Fin 3,
      directional (spatialDirection i) g z j • directional (spatialDirection j) f z) = _
    simp only [map_sum, map_smul]
    rfl
  have hswap : (∑ i : Fin 3, directional (directional (spatialDirection i) b z) y z i) =
      ∑ i : Fin 3, directional (directional (spatialDirection i) a z) v z i := by
    simp_rw [hb', ha', hcon]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  change _ = materialDerivative v (spatialDivergence y) z - directional (0,y z) (spatialDivergence v) z
  rw [hsub, spatialDivergence_congr hO hA hz]
  change spatialDivergence (fun w => fderiv ℝ y w (b w)) z -
      spatialDivergence (fun w => fderiv ℝ v w (a w)) z =
    directional (b z) (spatialDivergence y) z - directional (a z) (spatialDivergence v) z
  rw [divergence_transport hO hb hy hz, divergence_transport hO ha hv hz, hswap]
  abel

/-- The manuscript's mass-transport identity, for an arbitrary vector field.
The background density equation is allowed to carry the residual `γ`. -/
theorem divergence_mass_displacement_of_contDiffTwo {O : Set SpaceTime} (hO : IsOpen O)
    {ρ γ : SpaceTime → ℝ} {v ξ : SpaceTime → Space}
    (hρ : ContDiffOn ℝ 2 ρ O)
    (hv : ContDiffOn ℝ 2 v O) (hξ : ContDiffOn ℝ 2 ξ O)
    (hρD : EqOn (materialDerivative v ρ) (fun z => (γ z - spatialDivergence v z)*ρ z) O) :
    let y := fun z => ρ z • ξ z
    let u := fun z => materialDerivative v ξ z + γ z • ξ z - velocityJacobian v z (ξ z)
    EqOn (spatialDivergence (fun z => ρ z • u z)) (fun z =>
      materialDerivative v (spatialDivergence y) z + spatialDivergence v z * spatialDivergence y z) O := by
  intro y u
  let J := fun z => materialDerivative v y z - velocityJacobian v z (y z)
  let K := fun z => spatialDivergence v z • y z
  have hy : ContDiffOn ℝ 2 y O := hρ.smul hξ
  have hdiv := spatialDivergence_contDiffOn_one_of_two hO hv
  have hJ : ContDiffOn ℝ 1 J O := (materialDerivative_contDiffOn_one_of_two hO (hv.of_le (by norm_num)) hy).sub
    ((jacobian_contDiffOn_one_of_two hO hv).clm_apply (hy.of_le (by norm_num)))
  have hK : ContDiffOn ℝ 1 K O := hdiv.smul (hy.of_le (by norm_num))
  have he : EqOn (fun z => ρ z • u z) (fun z => J z + K z) O := by
    intro z hz
    have hdρ := (hρ.contDiffAt (hO.mem_nhds hz)).differentiableAt (by norm_num)
    have hdξ := (hξ.contDiffAt (hO.mem_nhds hz)).differentiableAt (by norm_num)
    have hDy : materialDerivative v y z =
        ρ z • materialDerivative v ξ z + materialDerivative v ρ z • ξ z := by
      unfold materialDerivative
      change fderiv ℝ (fun w => ρ w • ξ w) z (1,v z) = _
      rw [fderiv_fun_smul hdρ hdξ, add_apply, smul_apply, smulRight_apply]
    change ρ z • (materialDerivative v ξ z + γ z • ξ z - velocityJacobian v z (ξ z)) =
      materialDerivative v y z - velocityJacobian v z (ρ z • ξ z) +
        spatialDivergence v z • (ρ z • ξ z)
    have hγρ : materialDerivative v ρ z = ρ z*γ z - spatialDivergence v z*ρ z :=
      (hρD hz).trans (by ring)
    rw [hDy,hγρ]
    simp only [map_smul,smul_sub,smul_add,smul_smul,sub_smul]
    abel
  intro z hz
  rw [spatialDivergence_congr hO he hz, spatialDivergence_add
    ((hJ.contDiffAt (hO.mem_nhds hz)).differentiableAt (by norm_num))
    ((hK.contDiffAt (hO.mem_nhds hz)).differentiableAt (by norm_num)),
    divergence_material_sub_jacobian hO hv hy hz,
    spatialDivergence_smul ((hdiv.contDiffAt (hO.mem_nhds hz)).differentiableAt (by norm_num))
      ((hy.contDiffAt (hO.mem_nhds hz)).differentiableAt (by norm_num))]
  ring

theorem divergence_mass_displacement {O : Set SpaceTime} (hO : IsOpen O)
    {ρ γ : SpaceTime → ℝ} {v ξ : SpaceTime → Space}
    (hρ : ContDiffOn ℝ ∞ ρ O)
    (hv : ContDiffOn ℝ ∞ v O) (hξ : ContDiffOn ℝ ∞ ξ O)
    (hρD : EqOn (materialDerivative v ρ) (fun z => (γ z - spatialDivergence v z)*ρ z) O) :
    let y := fun z => ρ z • ξ z
    let u := fun z => materialDerivative v ξ z + γ z • ξ z - velocityJacobian v z (ξ z)
    EqOn (spatialDivergence (fun z => ρ z • u z)) (fun z =>
      materialDerivative v (spatialDivergence y) z + spatialDivergence v z * spatialDivergence y z) O :=
  divergence_mass_displacement_of_contDiffTwo hO
    (hρ.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))
    (hv.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))
    (hξ.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))) hρD

end ChaplyginBlowup.Acoustic
