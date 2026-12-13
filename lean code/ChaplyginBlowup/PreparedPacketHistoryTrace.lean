import ChaplyginBlowup.ClosedBackgroundSobolevPath
import ChaplyginBlowup.ManuscriptNewtonHistoryTrace

/-! Restrict the actual approximate state to the history interval, and
subtract the same parent there in the unweighted physical Sobolev space. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

private theorem exists_unweightedSoundValueTrace {T : ℝ} {hT : 0 < T}
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (Pc : ClosedBackgroundSobolevPath hT c 1) (Pv : ClosedBackgroundSobolevPath hT v 0) :
    ∃ U : List Space → Trace T EnergySpace,
      (∀ n t, HasSpatialWeakDerivativesTo n (fun w => U w t)) ∧
      ∀ t, (U [] t : Space → AcousticFibre) =ᵐ[volume] fun x => soundPerturbation v c (t,x) := by
  let C := energyPairMap.comp (inl ℝ ℝ Space)
  let V := energyPairMap.comp (inr ℝ ℝ Space)
  let CL := C.compLpL 2 (volume : Measure Space)
  let VL := V.compLpL 2 (volume : Measure Space)
  let U (w : List Space) := CL.compLeftContinuous ℝ (Icc 0 T) (Pc.value w)+
    VL.compLeftContinuous ℝ (Icc 0 T) (Pv.value w)
  refine ⟨U,?_,?_⟩
  · intro n t w e hw
    exact ((Pc.valueSpatial n t w e hw).compLpL C).add ((Pv.valueSpatial n t w e hw).compLpL V)
  · intro t
    filter_upwards [Pc.represents t,Pv.represents t,C.coeFn_compLpL (Pc.value [] t),
      V.coeFn_compLpL (Pv.value [] t),Lp.coeFn_add (CL (Pc.value [] t)) (VL (Pv.value [] t))]
      with x hc hv hCL hVL hAdd
    change (CL (Pc.value [] t)+VL (Pv.value [] t)) x = _
    rw [hAdd,Pi.add_apply,hCL,hVL,hc,hv,sub_zero]
    change energyPairMap (c (t,x)-1,0)+energyPairMap (0,v (t,x)) = energyPairMap (c (t,x)-1,v (t,x))
    rw [← map_add,show (c (t,x)-1,0)+(0,v (t,x)) = (c (t,x)-1,v (t,x)) by simp]

/-- The history increment of the finite approximate state is represented
by actual continuous time traces at every unweighted Sobolev order. -/
theorem exists_preparedPacket_historyTrace_of_closed_paths {S Told T : ℝ}
    {hOldTime : 0 < Told} {hTime : 0 < T} (hSOld : S ≤ Told) (hST : S ≤ T)
    {cOld c : SpaceTime → ℝ} {vOld v : SpaceTime → Space}
    (PcOld : ClosedBackgroundSobolevPath hOldTime cOld 1) (PvOld : ClosedBackgroundSobolevPath hOldTime vOld 0)
    (Pc : ClosedBackgroundSobolevPath hTime c 1) (Pv : ClosedBackgroundSobolevPath hTime v 0) :
    ∃ A : List Space → Trace S EnergySpace,
      (∀ n t, HasSpatialWeakDerivativesTo n (fun w => A w t)) ∧
      ∀ t, (A [] t : Space → AcousticFibre) =ᵐ[volume] fun x =>
        soundPerturbation v c (t,x)-soundPerturbation vOld cOld (t,x) := by
  obtain ⟨U,hU,hRep⟩ := exists_unweightedSoundValueTrace Pc Pv
  obtain ⟨V,hV,hOld⟩ := exists_unweightedSoundValueTrace PcOld PvOld
  let j (t : Icc (0:ℝ) S) : Icc (0:ℝ) T := ⟨t.1,t.2.1,t.2.2.trans hST⟩
  let jOld (t : Icc (0:ℝ) S) : Icc (0:ℝ) Told := ⟨t.1,t.2.1,t.2.2.trans hSOld⟩
  let inc : C(Icc (0:ℝ) S,Icc (0:ℝ) T) :=
    ⟨j,continuous_subtype_val.subtype_mk fun t => ⟨t.2.1,t.2.2.trans hST⟩⟩
  let incOld : C(Icc (0:ℝ) S,Icc (0:ℝ) Told) :=
    ⟨jOld,continuous_subtype_val.subtype_mk fun t => ⟨t.2.1,t.2.2.trans hSOld⟩⟩
  let A (w : List Space) := (U w).comp inc-(V w).comp incOld
  refine ⟨A,?_,?_⟩
  · intro n t w e hw
    exact (hU n (j t) w e hw).sub (hV n (jOld t) w e hw)
  · intro t
    filter_upwards [hRep (j t),hOld (jOld t),Lp.coeFn_sub (U [] (j t)) (V [] (jOld t))] with x hu hv ha
    change (U [] (j t)-V [] (jOld t)) x = _
    rw [ha,Pi.sub_apply,hu,hv]

end ChaplyginBlowup.Acoustic
