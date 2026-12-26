module

public import BernoulliFamilyRamAudit
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

namespace BaselineAudit

open UDG UDG.Ram UDG.Spec MeasureTheory ProbabilityTheory
open scoped ENNReal

public theorem isProbabilityMeasure_fairTape : IsProbabilityMeasure fairTape := ⟨fairTape_univ⟩

open Classical in

@[expose] public noncomputable def bernFirstStop (m r : ℕ) (tape : BitTape) : ℕ :=
  if h : ∃ i, tape ∈ bernStopSet m r i then Nat.find h else 0

public theorem bernStopSet_unique {m r i j : ℕ} {tape : BitTape} (hi : tape ∈ bernStopSet m r i)
    (hj : tape ∈ bernStopSet m r j) : i = j := by
  by_contra ne
  exact Set.disjoint_left.mp (bernStopSet_disjoint m r ne) hi hj

public theorem bernFirstStop_eq_of_mem {m r i : ℕ} {tape : BitTape} (hi : tape ∈ bernStopSet m r i) :
    bernFirstStop m r tape = i := by
  classical
  have h : ∃ i, tape ∈ bernStopSet m r i := ⟨i, hi⟩
  unfold bernFirstStop
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact bernStopSet_unique (Nat.find_spec h) hi

public theorem bernFirstStop_of_not {m r : ℕ} {tape : BitTape} (h : ¬ ∃ i, tape ∈ bernStopSet m r i) :
    bernFirstStop m r tape = 0 := by
  unfold bernFirstStop
  rw [dite_eq_right_of_eq_false (eq_false h)]

public theorem bernFirstStop_preimage (m r i : ℕ) :
    bernFirstStop m r ⁻¹' {i} =
      bernStopSet m r i ∪ ({_tape | i = 0} ∩ (⋃ j, bernStopSet m r j)ᶜ) := by
  ext tape
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
    Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion]
  by_cases h : ∃ j, tape ∈ bernStopSet m r j
  · obtain ⟨j, hj⟩ := h
    rw [bernFirstStop_eq_of_mem hj]
    constructor
    · rintro rfl
      exact Or.inl hj
    · rintro (hi | ⟨_, hn⟩)
      · exact bernStopSet_unique hj hi
      · exact absurd ⟨j, hj⟩ hn
  · rw [bernFirstStop_of_not h]
    constructor
    · rintro rfl
      exact Or.inr ⟨rfl, h⟩
    · rintro (hi | ⟨h0, _⟩)
      · exact absurd ⟨i, hi⟩ h
      · exact h0.symm

public theorem measurable_bernFirstStop (m r : ℕ) : Measurable (bernFirstStop m r) := by
  refine measurable_to_countable' fun i ↦ ?_
  rw [bernFirstStop_preimage]
  exact (measurableSet_bernStopSet m r i).union
    ((MeasurableSet.const _).inter (MeasurableSet.iUnion fun j ↦ measurableSet_bernStopSet m r j).compl)

@[expose] public noncomputable def bernAfterFirst (m r : ℕ) (tape : BitTape) : BitTape :=
  shiftTape (bernFirstStop m r tape + 1) tape

public theorem measurable_bernAfterFirst (m r : ℕ) : Measurable (bernAfterFirst m r) := by
  intro E hE
  have eq : bernAfterFirst m r ⁻¹' E =
      ⋃ i, bernFirstStop m r ⁻¹' {i} ∩ shiftTape (i + 1) ⁻¹' E := by
    ext tape
    simp [bernAfterFirst]
  rw [eq]
  exact MeasurableSet.iUnion fun i ↦
    (measurable_bernFirstStop m r (measurableSet_singleton i)).inter (measurable_shiftTape (i + 1) hE)

@[expose] public noncomputable def bernOutcome (m r j : ℕ) (tape : BitTape) : Bool :=
  bernDigit m r (bernFirstStop m r ((bernAfterFirst m r)^[j] tape))

public theorem measurable_bernOutcome (m r j : ℕ) : Measurable (bernOutcome m r j) :=
  (measurable_from_nat (f := bernDigit m r)).comp
    ((measurable_bernFirstStop m r).comp ((measurable_bernAfterFirst m r).iterate j))

public theorem bernOutcome_of_mem_bernEvent (m r : ℕ) :
    ∀ (bs : List Bool) (tape : BitTape), tape ∈ bernEvent m r bs →
      ∀ j (h : j < bs.length), bernOutcome m r j tape = bs[j]
  | [], _, _, j, h => absurd h (by simp)
  | b :: bs, tape, mem, j, h => by
    rw [bernEvent, Set.mem_iUnion] at mem
    obtain ⟨i, ⟨hi, hb⟩, rest⟩ := mem
    have hb' : bernDigit m r i = b := hb
    have next : bernAfterFirst m r tape = shiftTape (i + 1) tape := by
      rw [bernAfterFirst, bernFirstStop_eq_of_mem hi]
    cases j with
    | zero =>
      simp only [bernOutcome, Function.iterate_zero, id_eq, bernFirstStop_eq_of_mem hi, hb',
        List.getElem_cons_zero]
    | succ j =>
      have ih := bernOutcome_of_mem_bernEvent m r bs _ rest j (by simpa using h)
      rw [List.getElem_cons_succ, ← ih, ← next]
      simp only [bernOutcome, Function.iterate_succ_apply]

public theorem bernOutcome_ae_eq_bernEvent (m r : ℕ) (bs : List Bool) :
    {tape | ∀ j (h : j < bs.length), bernOutcome m r j tape = bs[j]} =ᵐ[fairTape] bernEvent m r bs := by
  refine Filter.eventuallyEqSet_iff.mpr ?_
  filter_upwards [ae_exists_bernEvent m r bs.length] with tape ⟨bs', len', mem'⟩
  have outs := bernOutcome_of_mem_bernEvent m r bs' tape mem'
  constructor
  · intro h
    have eq : bs = bs' := List.ext_getElem len'.symm fun j h1 h2 ↦ (h j h1).symm.trans (outs j h2)
    rw [eq]
    exact mem'
  · exact bernOutcome_of_mem_bernEvent m r bs tape

public theorem fairTape_bernOutcome_eq (m r : ℕ) (bs : List Bool) :
    fairTape {tape | ∀ j (h : j < bs.length), bernOutcome m r j tape = bs[j]} =
      (bs.map (bernProb m r)).prod := by
  rw [measure_congr (bernOutcome_ae_eq_bernEvent m r bs), fairTape_bernEvent]

@[expose] public noncomputable def bernLaw (m r : ℕ) : Measure Bool :=
  bernProb m r true • Measure.dirac true + bernProb m r false • Measure.dirac false

public theorem bernLaw_singleton (m r : ℕ) (b : Bool) : bernLaw m r {b} = bernProb m r b := by
  cases b <;> simp [bernLaw]

public theorem isProbabilityMeasure_bernLaw (m r : ℕ) : IsProbabilityMeasure (bernLaw m r) :=
  ⟨by simp [bernLaw, bernProb_add]⟩

@[expose] public noncomputable def bernOutcomeVec (m r N : ℕ) (tape : BitTape) : Fin N → Bool :=
  fun j ↦ bernOutcome m r j tape

public theorem measurable_bernOutcomeVec (m r N : ℕ) : Measurable (bernOutcomeVec m r N) :=
  measurable_pi_iff.mpr fun j ↦ measurable_bernOutcome m r j

public theorem map_bernOutcomeVec (m r N : ℕ) :
    fairTape.map (bernOutcomeVec m r N) = Measure.pi (fun _ : Fin N ↦ bernLaw m r) := by
  have := isProbabilityMeasure_bernLaw m r
  refine Measure.ext_iff_singleton.mpr fun f ↦ ?_
  rw [Measure.map_apply (measurable_bernOutcomeVec m r N) (measurableSet_singleton f),
    Measure.pi_singleton]
  simp_rw [bernLaw_singleton]
  have eq : bernOutcomeVec m r N ⁻¹' {f} =
      {tape | ∀ j (h : j < (List.ofFn f).length), bernOutcome m r j tape = (List.ofFn f)[j]} := by
    ext tape
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, List.length_ofFn,
      List.getElem_ofFn, funext_iff, bernOutcomeVec]
    exact ⟨fun h j hj ↦ h ⟨j, hj⟩, fun h j ↦ h j j.isLt⟩
  rw [eq, fairTape_bernOutcome_eq, List.map_ofFn, List.prod_ofFn]
  rfl

public theorem map_bernOutcome (m r j : ℕ) : fairTape.map (bernOutcome m r j) = bernLaw m r := by
  have := isProbabilityMeasure_bernLaw m r
  have comp : bernOutcome m r j = Function.eval (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1)) ∘
      bernOutcomeVec m r (j + 1) := rfl
  rw [comp, ← Measure.map_map (measurable_pi_apply _) (measurable_bernOutcomeVec m r (j + 1)),
    map_bernOutcomeVec, Measure.pi_map_eval]
  have univ : bernLaw m r {false, true} = 1 := by
    rw [show ({false, true} : Set Bool) = Set.univ by ext b; cases b <;> simp]
    exact measure_univ
  simp [univ]

public theorem fairTape_bernOutcome (m r j : ℕ) (b : Bool) :
    fairTape (bernOutcome m r j ⁻¹' {b}) = bernProb m r b := by
  rw [← Measure.map_apply (measurable_bernOutcome m r j) (measurableSet_singleton b),
    map_bernOutcome, bernLaw_singleton]

public theorem fairTape_bernOutcome_false {m r : ℕ} (pos : 0 < m) (le : r ≤ m) (j : ℕ) :
    fairTape (bernOutcome m r j ⁻¹' {false}) = ENNReal.ofReal (1 - (r : ℝ) / m) := by
  rw [fairTape_bernOutcome, bernProb_false pos le]

public theorem fairTape_bernOutcome_true {m r : ℕ} (pos : 0 < m) (le : r ≤ m) (j : ℕ) :
    fairTape (bernOutcome m r j ⁻¹' {true}) = ENNReal.ofReal ((r : ℝ) / m) := by
  rw [fairTape_bernOutcome, bernProb_true pos le]

public theorem iIndepFun_bernOutcome (m r N : ℕ) :
    iIndepFun (fun j : Fin N ↦ bernOutcome m r j) fairTape := by
  have := isProbabilityMeasure_fairTape
  rw [iIndepFun_iff_map_fun_eq_pi_map fun j : Fin N ↦ (measurable_bernOutcome m r j).aemeasurable]
  simp_rw [map_bernOutcome]
  exact map_bernOutcomeVec m r N

public theorem iIndepFun_bernOutcome_nat (m r : ℕ) :
    iIndepFun (fun j : ℕ ↦ bernOutcome m r j) fairTape := by
  rw [iIndepFun_iff_finset]
  intro S
  have lt (j : S) : (j : ℕ) < S.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) j.2)
  have inj : Function.Injective fun j : S ↦ (⟨j, lt j⟩ : Fin (S.sup id + 1)) := fun a b h ↦
    Subtype.ext (congrArg Fin.val h)
  exact (iIndepFun_bernOutcome m r (S.sup id + 1)).precomp (g := fun j : S ↦ (⟨j, lt j⟩ : Fin (S.sup id + 1))) inj

public theorem iIndepSet_bernOutcome_true (m r : ℕ) :
    iIndepSet (fun j : ℕ ↦ bernOutcome m r j ⁻¹' {true}) fairTape := by
  have := isProbabilityMeasure_fairTape
  rw [iIndepSet_iff_meas_biInter fun j ↦ measurable_bernOutcome m r j (measurableSet_singleton true)]
  intro S
  exact (iIndepFun_bernOutcome_nat m r).measure_inter_preimage_eq_mul S
    (sets := fun _ ↦ {true}) fun _ _ ↦ measurableSet_singleton true

public theorem bernFamilyProgram_output_eq_bernOutcome {w m r work p n : ℕ} (σ : Store w)
    (pos : 0 < m) (le : r ≤ m) (fits : 2 * m < 2 ^ w) (apart : work + 2 ≤ p)
    (room : p + n < 2 ^ w) (st : BernFamilyState σ m r work p n) :
    ∀ᵐ tape ∂fairTape, ∀ k final cursor,
      Exec tape (bernFamilyProgram work) σ 0 k (.normal final cursor) →
        ∀ j < n, final.memory (BitVec.ofNat w (p + j)) =
          some (.word (bitWord w (bernOutcome m r j tape))) := by
  filter_upwards [ae_exists_bernEvent m r n] with tape ⟨bs, len, mem⟩
  intro k final cursor run j hj
  subst len
  have mem0 : shiftTape 0 tape ∈ bernEvent m r bs := by rwa [shiftTape_zero]
  obtain ⟨k', out, c', run', _, outs, _⟩ :=
    bernFamily_exec (tape := tape) pos le fits bs σ 0 p apart room st mem0
  have same := (Outcome.normal.inj (run.deterministic run').2).1
  subst same
  rw [outs j hj, bernOutcome_of_mem_bernEvent m r bs tape mem j hj]

public theorem sampleTable_law {w n ρ work p N : ℕ} (σ : Store w) (pos : 0 < n) (le : ρ ≤ n)
    (fits : 2 * n < 2 ^ w) (apart : work + 2 ≤ p) (room : p + N < 2 ^ w)
    (st : BernFamilyState σ n ρ work p N) :
    (∀ᵐ tape ∂fairTape, ∃ k final cursor,
      Exec tape (bernFamilyProgram work) σ 0 k (.normal final cursor)) ∧
    (∀ᵐ tape ∂fairTape, ∀ k final cursor,
      Exec tape (bernFamilyProgram work) σ 0 k (.normal final cursor) →
        ∀ j < N, final.memory (BitVec.ofNat w (p + j)) =
          some (.word (bitWord w (bernOutcome n ρ j tape)))) ∧
    iIndepFun (fun j : Fin N ↦ bernOutcome n ρ j) fairTape ∧
    (∀ j, Measurable (bernOutcome n ρ j)) ∧
    (∀ j, fairTape (bernOutcome n ρ j ⁻¹' {false}) = ENNReal.ofReal (1 - (ρ : ℝ) / n)) :=
  ⟨bernFamilyProgram_ae_terminates σ pos le fits apart room st,
    bernFamilyProgram_output_eq_bernOutcome σ pos le fits apart room st,
    iIndepFun_bernOutcome n ρ N, measurable_bernOutcome n ρ,
    fairTape_bernOutcome_false pos le⟩

#print axioms bernStopSet_unique
#print axioms bernFirstStop_eq_of_mem
#print axioms bernFirstStop_of_not
#print axioms bernFirstStop_preimage
#print axioms measurable_bernFirstStop
#print axioms measurable_bernAfterFirst
#print axioms measurable_bernOutcome
#print axioms bernOutcome_of_mem_bernEvent
#print axioms bernOutcome_ae_eq_bernEvent
#print axioms fairTape_bernOutcome_eq
#print axioms isProbabilityMeasure_fairTape
#print axioms bernLaw_singleton
#print axioms isProbabilityMeasure_bernLaw
#print axioms measurable_bernOutcomeVec
#print axioms map_bernOutcomeVec
#print axioms map_bernOutcome
#print axioms fairTape_bernOutcome
#print axioms fairTape_bernOutcome_false
#print axioms fairTape_bernOutcome_true
#print axioms iIndepFun_bernOutcome
#print axioms iIndepFun_bernOutcome_nat
#print axioms iIndepSet_bernOutcome_true
#print axioms bernFamilyProgram_output_eq_bernOutcome
#print axioms sampleTable_law

end BaselineAudit
