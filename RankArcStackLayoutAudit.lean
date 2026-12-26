module

public import RankArcStackRamAudit

namespace BaselineAudit

open UDG.Ram Set

@[expose] public def RankArcStackCells {w : ℕ} (base : ℕ) (memory : BitVec w → Option (Value w)) :
    List (BitVec w × BitVec w) → Prop
  | [] => True
  | (node, inherited) :: tail =>
    memory (BitVec.ofNat w (base + 2 * tail.length)) = some (.word node) ∧
    memory (BitVec.ofNat w (base + 2 * tail.length + 1)) = some (.word inherited) ∧
    RankArcStackCells base memory tail

public theorem RankArcStackCells.congr {w base : ℕ} {old new : BitVec w → Option (Value w)}
    {items : List (BitVec w × BitVec w)}
    (layout : RankArcStackCells base old items)
    (preserved : ∀ address ∈ Ico base (base + 2 * items.length),
      new (BitVec.ofNat w address) = old (BitVec.ofNat w address)) :
    RankArcStackCells base new items := by
  induction items with
  | nil => trivial
  | cons head tail ih =>
    rcases head with ⟨node, inherited⟩
    rcases layout with ⟨nodeCell, bitCell, tailCells⟩
    have nodePreserved := preserved (base + 2 * tail.length) ⟨by omega, by simp only [List.length_cons]; omega⟩
    have bitPreserved := preserved (base + 2 * tail.length + 1) ⟨by omega, by simp only [List.length_cons]; omega⟩
    refine ⟨nodePreserved.trans nodeCell, bitPreserved.trans bitCell, ih tailCells ?_⟩
    intro address mem
    exact preserved address ⟨mem.1, by have upper := mem.2; simp; omega⟩

@[expose] public def RankArcStackReady {w : ℕ} (base : ℕ)
    (items : List (BitVec w × BitVec w)) (σ : Store w) : Prop :=
  σ.reg 5 = some (.word (BitVec.ofNat w (base + 2 * items.length))) ∧
  RankArcStackCells base σ.memory items

public theorem pushRankArcStack_steps {w base : ℕ} {items : List (BitVec w × BitVec w)}
    {node inherited : BitVec w} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (fits : base + 2 * (items.length + 1) < 2 ^ w)
    (stack : RankArcStackReady base items σ)
    (nodeReg : σ.reg 4 = some (.word node)) (ancestor : σ.reg 6 = some (.word inherited)) :
    ∃ out, Exec tape pushRankArcWork σ cursor 5 (.normal out cursor) ∧
      Steps (machineStep pushRankArcWork.toProgram) tape (σ.at 0) cursor 5
        (out.at pushRankArcWork.size) cursor ∧
      RankArcStackReady base ((node, inherited) :: items) out ∧
      (∀ address : ℕ, address < 2 ^ w →
        address ∉ Ico (base + 2 * items.length) (base + 2 * items.length + 2) →
        out.memory (BitVec.ofNat w address) = σ.memory (BitVec.ofNat w address)) ∧
      ∀ r, r ≠ 5 → r ≠ 7 → out.reg r = σ.reg r := by
  let top := base + 2 * items.length
  have topFits : top + 2 < 2 ^ w := by dsimp [top]; omega
  obtain ⟨out, run, steps, next, written, registers⟩ :=
    pushRankArcWork_steps (tape := tape) (cursor := cursor) topFits stack.1 nodeReg ancestor
  have noAlias {a b : ℕ} (af : a < 2 ^ w) (bf : b < 2 ^ w) (ne : a ≠ b) :
      BitVec.ofNat w a ≠ BitVec.ofNat w b := by
    intro eq
    apply ne
    simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt af, Nat.mod_eq_of_lt bf] using congrArg BitVec.toNat eq
  have preserved (address : ℕ) (cap : address < 2 ^ w)
      (fresh : address ∉ Ico top (top + 2)) :
      out.memory (BitVec.ofNat w address) = σ.memory (BitVec.ofNat w address) := by
    have first : address ≠ top := fun h ↦ fresh ⟨by omega, by omega⟩
    have second : address ≠ top + 1 := fun h ↦ fresh ⟨by omega, by omega⟩
    simp [written, noAlias cap (by omega : top < 2 ^ w) first,
      noAlias cap (by omega : top + 1 < 2 ^ w) second]
  have firstDistinct := noAlias (a := top) (b := top + 1) (by omega) (by omega) (by omega)
  refine ⟨out, run, steps, ⟨?_, ?_⟩, preserved, registers⟩
  · simpa [top, Nat.mul_add, Nat.add_assoc] using next
  · change out.memory (BitVec.ofNat w top) = _ ∧
      out.memory (BitVec.ofNat w (top + 1)) = _ ∧ RankArcStackCells base out.memory items
    refine ⟨by simp [written, firstDistinct], by simp [written], stack.2.congr ?_⟩
    intro address mem
    have upper : address < top := mem.2
    exact preserved address (by omega) (fun hit ↦ by have lower := hit.1; omega)

public theorem popRankArcStack_steps {w base : ℕ} {items : List (BitVec w × BitVec w)}
    {node inherited : BitVec w} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (fits : base + 2 * (items.length + 1) < 2 ^ w)
    (stack : RankArcStackReady base ((node, inherited) :: items) σ) :
    ∃ out, Exec tape popRankArcWork σ cursor 5 (.normal out cursor) ∧
      Steps (machineStep popRankArcWork.toProgram) tape (σ.at 0) cursor 5
        (out.at popRankArcWork.size) cursor ∧
      RankArcStackReady base items out ∧
      out.reg 4 = some (.word node) ∧ out.reg 6 = some (.word inherited) ∧
      out.memory = σ.memory ∧
      ∀ r, r ≠ 4 → r ≠ 5 → r ≠ 6 → r ≠ 7 → out.reg r = σ.reg r := by
  let top := base + 2 * items.length
  have topFits : top + 2 < 2 ^ w := by dsimp [top]; omega
  have pointer : σ.reg 5 = some (.word (BitVec.ofNat w (top + 2))) := by
    simpa [top, Nat.mul_add, Nat.add_assoc] using stack.1
  rcases stack.2 with ⟨nodeCell, bitCell, tailCells⟩
  obtain ⟨out, run, steps, nodeReg, ancestor, next, memory, registers⟩ :=
    popRankArcWork_steps (tape := tape) (cursor := cursor) topFits pointer nodeCell bitCell
  exact ⟨out, run, steps, ⟨next, by rwa [memory]⟩, nodeReg, ancestor, memory, registers⟩

#print axioms RankArcStackCells.congr
#print axioms pushRankArcStack_steps
#print axioms popRankArcStack_steps

end BaselineAudit
