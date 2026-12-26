module

public import RamStruct
public import RandomCostRules
public import ExpectedCostAudit

namespace UDG.Ram

open MeasureTheory

@[expose] public def Outcome.shiftCursor {w : ℕ} (offset : ℕ) : Outcome w → Outcome w
  | .normal store cursor => .normal store (offset + cursor)
  | .returned result => .returned result

namespace Exec

variable {w : ℕ} {tape : BitTape} {st : Stmt} {σ : Store w} {c k : ℕ} {out : Outcome w}

public theorem shift {t : ℕ} (run : Exec (Spec.shiftTape t tape) st σ c k out) :
    Exec tape st σ (t + c) k (out.shiftCursor t) := by
  induction run with
  | prim h e => exact .prim h e
  | primRead h e resume =>
    simpa only [Outcome.shiftCursor, ← Nat.add_assoc] using
      (Exec.primRead h e (by simpa only [Spec.shiftTape] using resume) :
        Exec tape _ _ _ _ _)
  | ret e => exact .ret e
  | retInf => exact .retInf
  | seqNormal _ _ ih₁ ih₂ => exact .seqNormal ih₁ ih₂
  | seqReturned _ ih => exact .seqReturned ih
  | iteZeroNormal h _ ih => exact .iteZeroNormal h ih
  | iteZeroReturned h _ ih => exact .iteZeroReturned h ih
  | iteNonzero h nz _ ih => exact .iteNonzero h nz ih
  | loopExit h => exact .loopExit h
  | loopNormal h nz _ _ ih₁ ih₂ => exact .loopNormal h nz ih₁ ih₂
  | loopReturned h nz _ ih => exact .loopReturned h nz ih

private theorem normal_congr_aux (run : Exec tape st σ c k out) :
    match out with
    | .returned _ => True
    | .normal σ' c' => c ≤ c' ∧ ∀ other : BitTape,
        (∀ i, c ≤ i → i < c' → tape i = other i) →
        Exec other st σ c k (.normal σ' c') := by
  induction run with
  | prim h e => exact ⟨le_rfl, fun _ _ ↦ .prim h e⟩
  | primRead h e resume =>
    exact ⟨Nat.le_succ _, fun _ agree ↦
      .primRead h e (by rwa [← agree _ le_rfl (Nat.lt_succ_self _)])⟩
  | ret | retInf | seqReturned | iteZeroReturned | loopReturned => trivial
  | @seqNormal a d σ σ₁ c c₁ k₁ k₂ out _ _ ih₁ ih₂ =>
    cases out with
    | returned => trivial
    | normal =>
      exact ⟨ih₁.1.trans ih₂.1, fun other agree ↦ .seqNormal
        (ih₁.2 other (fun i lo hi ↦ agree i lo (hi.trans_le ih₂.1)))
        (ih₂.2 other (fun i lo hi ↦ agree i (ih₁.1.trans lo) hi))⟩
  | iteZeroNormal h _ ih =>
    exact ⟨ih.1, fun other agree ↦ .iteZeroNormal h (ih.2 other agree)⟩
  | @iteNonzero t x y σ c k out v h nz _ ih =>
    cases out with
    | returned => trivial
    | normal => exact ⟨ih.1, fun other agree ↦ .iteNonzero h nz (ih.2 other agree)⟩
  | loopExit h => exact ⟨le_rfl, fun _ _ ↦ .loopExit h⟩
  | @loopNormal t body σ σ₁ c c₁ k₁ k₂ out v h nz _ _ ih₁ ih₂ =>
    cases out with
    | returned => trivial
    | normal =>
      exact ⟨ih₁.1.trans ih₂.1, fun other agree ↦ .loopNormal h nz
        (ih₁.2 other (fun i lo hi ↦ agree i lo (hi.trans_le ih₂.1)))
        (ih₂.2 other (fun i lo hi ↦ agree i (ih₁.1.trans lo) hi))⟩

public theorem normal_congr_read_prefix {σ' : Store w} {c' : ℕ} {other : BitTape}
    (run : Exec tape st σ c k (.normal σ' c'))
    (agree : ∀ i, c ≤ i → i < c' → tape i = other i) :
    Exec other st σ c k (.normal σ' c') :=
  (normal_congr_aux run).2 other agree

private theorem store_eq_of_at_eq {a b : Store w} {pc : ℕ} (h : a.at pc = b.at pc) :
    a = b :=
  congrArg MachineState.store h

public theorem deterministic (run : Exec tape st σ c k out) :
    ∀ {k' out'}, Exec tape st σ c k' out' → k = k' ∧ out = out' := by
  induction run <;> intro _ _ other <;> cases other <;>
    grind [store_eq_of_at_eq]

@[expose] public def normalPrefixCell (st : Stmt) (initial : Store w)
    (word : Σ t : ℕ, Fin t → Bool) : Set (Fin word.1 → Bool) :=
  {bits | bits = word.2 ∧ ∃ k final,
    Exec (Spec.extendTapePrefix word.2) st initial 0 k (.normal final word.1)}

public theorem mem_normalPrefixCell_iff {initial : Store w} (word : Σ t : ℕ, Fin t → Bool) :
    Spec.tapePrefix word.1 tape ∈ normalPrefixCell st initial word ↔
      Spec.tapePrefix word.1 tape = word.2 ∧ ∃ k final,
        Exec tape st initial 0 k (.normal final word.1) := by
  change (_ ∧ ∃ k final, Exec (Spec.extendTapePrefix word.2) st initial 0 k
    (.normal final word.1)) ↔ _
  have agrees (eq : Spec.tapePrefix word.1 tape = word.2) (i : ℕ) (hi : i < word.1) :
      tape i = Spec.extendTapePrefix word.2 i := by
    simpa [Spec.tapePrefix, Spec.extendTapePrefix, hi] using congrFun eq ⟨i, hi⟩
  constructor
  · rintro ⟨eq, k, final, run⟩
    exact ⟨eq, k, final, run.normal_congr_read_prefix (fun i _ hi ↦ (agrees eq i hi).symm)⟩
  · rintro ⟨eq, k, final, run⟩
    exact ⟨eq, k, final, run.normal_congr_read_prefix (fun i _ hi ↦ agrees eq i hi)⟩

public theorem measurableSet_normalPrefixCell (st : Stmt) (initial : Store w)
    (word : Σ t : ℕ, Fin t → Bool) : MeasurableSet (normalPrefixCell st initial word) :=
  (Set.to_countable _).measurableSet

public theorem pairwiseDisjoint_normalPrefixCells (st : Stmt) (initial : Store w) :
    Pairwise (fun a b : (Σ t : ℕ, Fin t → Bool) ↦
      Disjoint (Spec.tapePrefix a.1 ⁻¹' normalPrefixCell st initial a)
        (Spec.tapePrefix b.1 ⁻¹' normalPrefixCell st initial b)) := by
  intro a b distinct
  apply Set.disjoint_left.mpr
  intro tape ha hb
  obtain ⟨ha, _, _, ra⟩ := (mem_normalPrefixCell_iff a).mp ha
  obtain ⟨hb, _, _, rb⟩ := (mem_normalPrefixCell_iff b).mp hb
  have cursor := (Outcome.normal.inj (ra.deterministic rb).2).2
  obtain ⟨t, bits₁⟩ := a
  obtain ⟨u, bits₂⟩ := b
  change t = u at cursor
  subst u
  exact distinct (congrArg (Sigma.mk t) (ha.symm.trans hb))

public theorem ae_mem_normalPrefixCells (st : Stmt) (initial : Store w)
    (terminates : ∀ᵐ tape ∂Spec.fairTape, ∃ k final cursor,
      Exec tape st initial 0 k (.normal final cursor)) :
    ∀ᵐ tape ∂Spec.fairTape, tape ∈ ⋃ word : (Σ t : ℕ, Fin t → Bool),
      Spec.tapePrefix word.1 ⁻¹' normalPrefixCell st initial word := by
  filter_upwards [terminates] with tape ⟨k, final, cursor, run⟩
  let word : Σ t : ℕ, Fin t → Bool := ⟨cursor, Spec.tapePrefix cursor tape⟩
  exact Set.mem_iUnion.mpr ⟨word, (mem_normalPrefixCell_iff word).mpr ⟨rfl, k, final, run⟩⟩

#print axioms shift
#print axioms normal_congr_read_prefix
#print axioms deterministic
#print axioms mem_normalPrefixCell_iff
#print axioms measurableSet_normalPrefixCell
#print axioms pairwiseDisjoint_normalPrefixCells
#print axioms ae_mem_normalPrefixCells

end Exec
end UDG.Ram
