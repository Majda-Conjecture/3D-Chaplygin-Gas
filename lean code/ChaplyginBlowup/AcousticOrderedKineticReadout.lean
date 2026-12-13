import ChaplyginBlowup.AcousticPressureSpatialJets
import ChaplyginBlowup.AcousticDriveSolution

/-! Real ordered weak acoustic variables from the same kinetic trace. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 8500000 in
private theorem slabDerivative_of_energyTrace
    {T : ℝ} (hT : 0 ≤ T) {e : Space}
    (L : AcousticFibre →L[ℝ] ℝ) (X Y : Trace T EnergySpace)
    (hXY : ∀ t, IsSpatialWeakDerivative e (X t) (Y t))
    (p q : SpaceTime → AcousticFibre)
    (hp : MemLp p 2 ((timeMeasure T).prod (volume : Measure Space)))
    (hq : MemLp q 2 ((timeMeasure T).prod (volume : Measure Space)))
    (hP : ∀ (t : Icc (0:ℝ) T), (fun x => p (t,x)) =ᵐ[volume] X t)
    (hQ : ∀ (t : Icc (0:ℝ) T), (fun x => q (t,x)) =ᵐ[volume] Y t) :
    IsSlabWeakSpatialDerivative (Ioo 0 T) e (fun z => L (p z)) (fun z => L (q z)) := by
  let _ : IsLocallyFiniteMeasure (slabVolume T) := by
    unfold slabVolume
    infer_instance
  let A := L.compLpL 2 (volume : Measure Space)
  have hId : Prod.fst ⁻¹' Ioo (0:ℝ) T = Ioo 0 T ×ˢ (univ : Set Space) := by
    ext z
    simp
  have hp' : MemLp (fun z => L (p z)) 2 (slabVolume T) := by
    rw [slabVolume_eq_prod]
    exact L.lipschitz.comp_memLp L.map_zero hp
  have hq' : MemLp (fun z => L (q z)) 2 (slabVolume T) := by
    rw [slabVolume_eq_prod]
    exact L.lipschitz.comp_memLp L.map_zero hq
  apply IsSlabWeakSpatialDerivative.of_slice measurableSet_Ioo
    (f := fun t => A (traceExtension hT X t)) (f' := fun t => A (traceExtension hT Y t))
  · rw [hId]
    exact locallyIntegrableOn_of_locallyIntegrable_restrict (hp'.locallyIntegrable (by norm_num))
  · rw [hId]
    exact locallyIntegrableOn_of_locallyIntegrable_restrict (hq'.locallyIntegrable (by norm_num))
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with t ht
    let s : Icc (0:ℝ) T := ⟨t,Ioo_subset_Icc_self ht⟩
    have hX : traceExtension hT X t = X s := by
      change X (projIcc 0 T hT t) = X s
      rw [projIcc_of_mem hT s.property]
    have hY : traceExtension hT Y t = Y s := by
      change Y (projIcc 0 T hT t) = Y s
      rw [projIcc_of_mem hT s.property]
    rw [hX,hY]
    refine ⟨(hXY s).compLpL L,?_,?_⟩
    · exact (L.coeFn_compLpL (X s)).trans ((hP s).mono (fun _ h => congrArg L h.symm))
    · exact (L.coeFn_compLpL (Y s)).trans ((hQ s).mono (fun _ h => congrArg L h.symm))

set_option maxHeartbeats 18000000 in
/-- Read the ordered weak acoustic variables from the finite kinetic trace
of the selected drive, keeping its original scalar, gradient and potential
at order zero. The kinetic representatives agree on every closed slice. -/
theorem AcousticDriveSolution.exists_ordered_variables_of_kineticTrace
    {T : ℝ} {hT : 0 < T} {m : ℕ}
    {c f : SpaceTime → ℝ} {v J : SpaceTime → Space}
    (Y : AcousticDriveSolution T hT c v f J)
    (W : List Space → Trace T EnergySpace)
    (hW₀ : W [] = Y.energyTrace)
    (hW : ∀ t, HasSpatialWeakDerivativesTo m (fun l => W l t)) :
    ∃ U : List Space → Variables ℝ, U [] = Y.state ∧
      (∀ l, l.length ≤ m → (U l).Sobolev (timeMeasure T)) ∧
      (∀ l, MemLp (U l).kineticPair 2 ((timeMeasure T).prod (volume : Measure Space))) ∧
      (∀ l (t : Icc (0:ℝ) T), (fun x => (U l).kineticPair (t,x)) =ᵐ[volume] W l t) ∧
      ∀ l e, l.length < m →
        IsSlabWeakSpatialDerivative (Ioo 0 T) e (U l).p (U (e::l)).p ∧
        IsSlabWeakSpatialDerivative (Ioo 0 T) e (U l).potential (U (e::l)).potential ∧
        ∀ i : Fin 3, IsSlabWeakSpatialDerivative (Ioo 0 T) e
          (fun z => (U l).q z i) (fun z => (U (e::l)).q z i) := by
  classical
  let τ := timeMeasure T
  let μ := τ.prod (volume : Measure Space)
  let K := productL2Slices (E := AcousticFibre) (μ := τ) (ν := (volume : Measure Space))
  let V (l : List Space) := traceToLp hT.le (W l)
  choose P hPa hPs using fun l : List Space => exists_joint_energyTrace_representative hT.le (W l)
  let F (l : List Space) := if l = [] then Y.state.kineticPair else P l
  have hF (l : List Space) : MemLp (F l) 2 μ := by
    by_cases hl : l = []
    · simpa only [F,if_pos hl] using Y.state_l2
    · exact (memLp_congr_ae ((by simpa only [F,if_neg hl] using hPa l) :
        F l =ᵐ[μ] K.symm (V l))).mpr (Lp.memLp _)
  have hFs (l : List Space) (t : Icc (0:ℝ) T) : (fun x => F l (t,x)) =ᵐ[volume] W l t := by
    by_cases hl : l = []
    · subst l
      simpa only [F,if_pos rfl,hW₀] using Y.trace_rep t
    · have h := hPs l t
      change (fun x => P l (t,x)) =ᵐ[volume] W l (projIcc 0 T hT.le t) at h
      rw [projIcc_of_mem hT.le t.property] at h
      simpa only [F,if_neg hl] using h
  let q (l : List Space) (z : SpaceTime) := (F l z).snd
  let p (l : List Space) (z : SpaceTime) := (F l z).fst
  let L := acousticVectorL2.compLpL 2 τ
  let D (l : List Space) := L (V l)
  have hD (l : List Space) (e : Space) (hl : l.length < m) :
      ∀ᵐ t ∂τ, IsSpatialWeakDerivative e (D l t) (D (e::l) t) := by
    filter_upwards [acousticVectorL2.coeFn_compLpL (V l),acousticVectorL2.coeFn_compLpL (V (e::l)),
      traceToLp_ae hT.le (W l),traceToLp_ae hT.le (W (e::l))] with t hx hy hx' hy'
    change D l t = acousticVectorL2 (V l t) at hx
    change D (e::l) t = acousticVectorL2 (V (e::l) t) at hy
    change V l t = W l (projIcc 0 T hT.le t) at hx'
    change V (e::l) t = W (e::l) (projIcc 0 T hT.le t) at hy'
    rw [hx,hy,hx',hy']
    exact (hW (projIcc 0 T hT.le t) l e hl).compLpL (WithLp.sndL 2 ℝ ℝ Space)
  have hQ (l : List Space) : ∀ᵐ t ∂τ, (D l t : Space → Space) =ᵐ[volume] fun x => q l (t,x) := by
    filter_upwards [acousticVectorL2.coeFn_compLpL (V l),traceToLp_ae hT.le (W l),
      ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t h₁ h₂ ht
    let s : Icc (0:ℝ) T := ⟨t,Ioc_subset_Icc_self ht⟩
    change D l t = acousticVectorL2 (V l t) at h₁
    change V l t = W l (projIcc 0 T hT.le t) at h₂
    rw [h₁,h₂,projIcc_of_mem hT.le s.property]
    exact (acousticVectorL2_ae (W l s)).trans ((hFs l s).mono fun _ hx =>
      congrArg (fun u : AcousticFibre => u.snd) hx.symm)
  have hq (l : List Space) : MemLp (q l) 2 μ :=
    (WithLp.sndL 2 ℝ ℝ Space).lipschitz.comp_memLp (WithLp.sndL 2 ℝ ℝ Space).map_zero (hF l)
  have hp (l : List Space) : MemLp (p l) 2 μ :=
    (WithLp.fstL 2 ℝ ℝ Space).lipschitz.comp_memLp (WithLp.fstL 2 ℝ ℝ Space).map_zero (hF l)
  have hq₀ : q [] = Y.state.q := by funext z; simp only [q,F]; rfl
  have hBase := hQ []
  rw [hq₀] at hBase
  have hBaseL2 : MemLp Y.state.q 2 μ := by simpa only [hq₀] using hq []
  obtain ⟨Z,hZ₀,hZS,_,hZq,hZd⟩ :=
    exists_pressurePotential_spatialJets m Y.state Y.state_sobolev hBaseL2 D hD hBase
  let U (l : List Space) : Variables ℝ := ⟨p l,q l,(Z l).potential⟩
  have hU₀ : U [] = Y.state := by simp only [U,p,F,hq₀,hZ₀]; rfl
  have hEnergy (l : List Space) : (U l).kineticPair = F l := by
    funext z
    exact WithLp.toLp_ofLp 2 (F l z)
  refine ⟨U,hU₀,?_,fun l => by rw [hEnergy l]; exact hF l,?_,?_⟩
  · intro l hl
    refine ⟨(hp l).1,(hq l).1,(hZS l hl).potential_meas,?_⟩
    filter_upwards [(hZS l hl).slices,hQ l,hZq l] with t ht hqt hZt
    obtain ⟨g,hg,hψ⟩ := ht
    exact ⟨g,hqt.symm.trans (hZt.trans hg),hψ⟩
  · intro l t
    rw [hEnergy l]
    exact hFs l t
  · intro l e hl
    refine ⟨?_,hZd l e hl,?_⟩
    · exact slabDerivative_of_energyTrace hT.le (WithLp.fstL 2 ℝ ℝ Space) (W l) (W (e::l))
        (fun t => hW t l e hl) (F l) (F (e::l)) (hF l) (hF (e::l)) (hFs l) (hFs (e::l))
    · intro i
      exact slabDerivative_of_energyTrace hT.le
        ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp (WithLp.sndL 2 ℝ ℝ Space))
        (W l) (W (e::l)) (fun t => hW t l e hl)
        (F l) (F (e::l)) (hF l) (hF (e::l)) (hFs l) (hFs (e::l))

end ChaplyginBlowup.Acoustic
