module

public import MedianVisitRamAudit

namespace BaselineAudit
open UDG.Ram

public abbrev Mem (w : ℕ) := BitVec w → Option (Value w)

@[expose] public def MemSpec {w : ℕ} (st : Stmt) (m : Mem w) (Q : ℕ → Mem w → Prop) : Prop :=
  ∀ (tape : BitTape) (cursor : ℕ) (σ : Store w), σ.memory = m →
    ∃ (k : ℕ) (out : Store w), Exec tape st σ cursor k (.normal out cursor) ∧ Q k out.memory

public abbrev Writes {w : ℕ} (k₀ : ℕ) (m₀ : Mem w) : ℕ → Mem w → Prop := fun k m' ↦ k = k₀ ∧ m' = m₀

public theorem MemSpec.bind {w : ℕ} {a d : Stmt} {m : Mem w} {Q₁ Q : ℕ → Mem w → Prop}
    (ha : MemSpec a m Q₁)
    (hd : ∀ k₁ m₁, Q₁ k₁ m₁ → MemSpec d m₁ (fun k₂ m₂ ↦ Q (k₁ + k₂) m₂)) :
    MemSpec (.seq a d) m Q := by
  intro tape cursor σ hσ
  obtain ⟨k₁, s₁, e₁, q₁⟩ := ha tape cursor σ hσ
  obtain ⟨k₂, s₂, e₂, q₂⟩ := hd k₁ s₁.memory q₁ tape cursor s₁ rfl
  exact ⟨k₁ + k₂, s₂, Exec.seqNormal e₁ e₂, q₂⟩

public theorem MemSpec.mono {w : ℕ} {st : Stmt} {m : Mem w} {Q₁ Q : ℕ → Mem w → Prop}
    (h : MemSpec st m Q₁) (imp : ∀ k m', Q₁ k m' → Q k m') : MemSpec st m Q := by
  intro tape cursor σ hσ
  obtain ⟨k, out, e, q⟩ := h tape cursor σ hσ
  exact ⟨k, out, e, imp k _ q⟩

public theorem MemSpec.of_exec {w : ℕ} {st : Stmt} {m m' : Mem w} {k : ℕ}
    (h : ∀ (tape : BitTape) (cursor : ℕ) (σ : Store w), σ.memory = m →
      ∃ out : Store w, Exec tape st σ cursor k (.normal out cursor) ∧ out.memory = m') :
    MemSpec st m (Writes k m') := by
  intro tape cursor σ hσ
  obtain ⟨out, e, hm⟩ := h tape cursor σ hσ
  exact ⟨k, out, e, rfl, hm⟩

syntax "cell_read" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| cell_read) => `(tactic|
      first
      | assumption
      | ((simp (disch := omega) only [cellUpdate_other, cellUpdate_same, Nat.add_zero, one_mul]) <;>
          first | rfl | assumption))
  | `(tactic| cell_read [$ls,*]) => `(tactic|
      first
      | assumption
      | ((simp (disch := omega) only [$ls,*, cellUpdate_other, cellUpdate_same, Nat.add_zero,
            one_mul]) <;> first | rfl | assumption))

macro "mstep " e:term : tactic => `(tactic| (refine MemSpec.bind $e ?_; intro _ _ h; obtain ⟨h1, h2⟩ := h; subst h1 h2))

macro "mlast " e:term : tactic =>
  `(tactic| (refine MemSpec.mono $e ?_; intro _ _ h; obtain ⟨h1, h2⟩ := h; subst h1 h2; beta_reduce))

section adapters
variable {w : ℕ} {m : Mem w}

public theorem halveCell_spec {dst aSlot a : ℕ}
    (aCell : m (BitVec.ofNat w aSlot) = some (.word (BitVec.ofNat w a)))
    (aFits : aSlot < 2 ^ w := by omega) (twoFits : 2 < 2 ^ w := by omega)
    (dstFits : dst < 2 ^ w := by omega) (aLt : a < 2 ^ w := by omega) :
    MemSpec (halveCell dst aSlot) m (Writes 6 (cellUpdate m dst (.word (BitVec.ofNat w (a / 2))))) :=
  .of_exec fun _ _ _ hσ ↦ by subst hσ; exact halveCell_exec aFits twoFits dstFits aLt aCell

public theorem bumpCell_spec {dst aSlot bSlot mult a b : ℕ}
    (aCell : m (BitVec.ofNat w aSlot) = some (.word (BitVec.ofNat w a)))
    (bCell : m (BitVec.ofNat w bSlot) = some (.word (BitVec.ofNat w b)))
    (twoFits : 2 < 2 ^ w := by omega) (aFits : aSlot < 2 ^ w := by omega)
    (bFits : bSlot < 2 ^ w := by omega) (dstFits : dst < 2 ^ w := by omega) :
    MemSpec (bumpCell dst aSlot bSlot mult) m
      (Writes (mult + 7) (cellUpdate m dst (.word (BitVec.ofNat w (a + mult * b))))) :=
  .of_exec fun _ _ _ hσ ↦ by subst hσ; exact bumpCell_exec twoFits aFits bFits dstFits aCell bCell

public theorem derefRealCell_spec {ptrSlot off dst p : ℕ} {x : ℝ}
    (ptr : m (BitVec.ofNat w ptrSlot) = some (.word (BitVec.ofNat w p)))
    (cell : m (BitVec.ofNat w (p + off)) = some (.real x))
    (ptrFits : ptrSlot < 2 ^ w := by omega) (offFits : off < 2 ^ w := by omega)
    (dstFits : dst < 2 ^ w := by omega) :
    MemSpec (derefRealCell ptrSlot off dst) m (Writes 7 (cellUpdate m dst (.real x))) :=
  .of_exec fun _ _ _ hσ ↦ by subst hσ; exact derefRealCell_exec ptrFits offFits dstFits ptr cell

public theorem copyWordCell_spec {src dst : ℕ} {v : BitVec w}
    (cell : m (BitVec.ofNat w src) = some (.word v))
    (srcFits : src < 2 ^ w := by omega) (dstFits : dst < 2 ^ w := by omega) :
    MemSpec (copyWordCell src dst) m (Writes 4 (cellUpdate m dst (.word v))) :=
  .of_exec fun _ _ _ hσ ↦ by subst hσ; exact copyWordCell_exec srcFits dstFits cell

public theorem subCells_spec {dst aSlot bSlot a b : ℕ}
    (aCell : m (BitVec.ofNat w aSlot) = some (.word (BitVec.ofNat w a)))
    (bCell : m (BitVec.ofNat w bSlot) = some (.word (BitVec.ofNat w b)))
    (aFits : aSlot < 2 ^ w := by omega) (bFits : bSlot < 2 ^ w := by omega)
    (dstFits : dst < 2 ^ w := by omega) (bLt : b < 2 ^ w := by omega) (le : b ≤ a := by omega) :
    MemSpec (subCells dst aSlot bSlot) m
      (Writes 7 (cellUpdate m dst (.word (BitVec.ofNat w (a - b))))) :=
  .of_exec fun _ _ _ hσ ↦ by subst hσ; exact subCells_exec aFits bFits dstFits bLt le aCell bCell

public theorem addConstCell_spec {dst aSlot k a : ℕ}
    (aCell : m (BitVec.ofNat w aSlot) = some (.word (BitVec.ofNat w a)))
    (aFits : aSlot < 2 ^ w := by omega) (kFits : k < 2 ^ w := by omega)
    (dstFits : dst < 2 ^ w := by omega) :
    MemSpec (addConstCell dst aSlot k) m
      (Writes 6 (cellUpdate m dst (.word (BitVec.ofNat w (a + k))))) :=
  .of_exec fun _ _ _ hσ ↦ by subst hσ; exact addConstCell_exec aFits kFits dstFits aCell

public theorem subConstCell_spec {dst aSlot k a : ℕ}
    (aCell : m (BitVec.ofNat w aSlot) = some (.word (BitVec.ofNat w a)))
    (aFits : aSlot < 2 ^ w := by omega) (kFits : k < 2 ^ w := by omega)
    (dstFits : dst < 2 ^ w := by omega) (le : k ≤ a := by omega) :
    MemSpec (subConstCell dst aSlot k) m
      (Writes 6 (cellUpdate m dst (.word (BitVec.ofNat w (a - k))))) :=
  .of_exec fun _ _ _ hσ ↦ by subst hσ; exact subConstCell_exec aFits kFits dstFits le aCell

public theorem storeWordDeref_spec {src ptrSlot off p : ℕ} {v : BitVec w}
    (cell : m (BitVec.ofNat w src) = some (.word v))
    (ptr : m (BitVec.ofNat w ptrSlot) = some (.word (BitVec.ofNat w p)))
    (srcFits : src < 2 ^ w := by omega) (ptrFits : ptrSlot < 2 ^ w := by omega)
    (offFits : off < 2 ^ w := by omega) :
    MemSpec (storeWordDeref src ptrSlot off) m (Writes 7 (cellUpdate m (p + off) (.word v))) :=
  .of_exec fun _ _ _ hσ ↦ by subst hσ; exact storeWordDeref_exec srcFits ptrFits offFits cell ptr

end adapters

public theorem ofNat_word_ne_zero {w a : ℕ} (pos : 0 < a) (fits : a < 2 ^ w) : BitVec.ofNat w a ≠ 0 := by
  intro h
  have := congrArg BitVec.toNat h
  simp [Nat.mod_eq_of_lt fits] at this
  omega

@[expose] public def iteCell (slot : ℕ) (x y : Stmt) : Stmt :=
  .seq (loadRankArcControl 0 7 slot) (.ite 0 x y)

public theorem MemSpec.iteCell_zero {w slot : ℕ} {x y : Stmt} {m : Mem w} {Q : ℕ → Mem w → Prop}
    (cell : m (BitVec.ofNat w slot) = some (.word 0))
    (hx : MemSpec x m (fun k m' ↦ Q (k + 4) m')) (fits : slot < 2 ^ w := by omega) :
    MemSpec (iteCell slot x y) m Q := by
  intro tape cursor σ hσ; subst hσ
  obtain ⟨s1, e1, r0, m1, -⟩ := loadRankArcControl_exec (σ := σ) (tape := tape) (cursor := cursor)
    0 7 fits cell
  obtain ⟨k, out, e, q⟩ := hx tape cursor s1 m1
  exact ⟨2 + (k + 2), out, Exec.seqNormal e1 (Exec.iteZeroNormal r0 e),
    by rw [show 2 + (k + 2) = k + 4 by omega]; exact q⟩

public theorem MemSpec.iteCell_nonzero {w slot : ℕ} {x y : Stmt} {m : Mem w} {Q : ℕ → Mem w → Prop}
    {v : BitVec w} (cell : m (BitVec.ofNat w slot) = some (.word v)) (nonzero : v ≠ 0)
    (hy : MemSpec y m (fun k m' ↦ Q (k + 3) m')) (fits : slot < 2 ^ w := by omega) :
    MemSpec (iteCell slot x y) m Q := by
  intro tape cursor σ hσ; subst hσ
  obtain ⟨s1, e1, r0, m1, -⟩ := loadRankArcControl_exec (σ := σ) (tape := tape) (cursor := cursor)
    0 7 fits cell
  obtain ⟨k, out, e, q⟩ := hy tape cursor s1 m1
  exact ⟨2 + (k + 1), out, Exec.seqNormal e1 (Exec.iteNonzero r0 nonzero e),
    by rw [show 2 + (k + 1) = k + 3 by omega]; exact q⟩

@[expose] public def whileCell (slot : ℕ) (body : Stmt) : Stmt :=
  .seq (loadRankArcControl 6 7 slot) (.loop 6 (.seq body (loadRankArcControl 6 7 slot)))

public theorem MemSpec.whileCell {w : ℕ} {G : Type} {slot : ℕ} {body : Stmt}
    (Inv : G → Mem w → Prop) (μ Φ : G → ℕ) (fits : slot < 2 ^ w)
    (guard : ∀ g m, Inv g m → ∃ v, m (BitVec.ofNat w slot) = some (.word v))
    (step : ∀ g m v, Inv g m → m (BitVec.ofNat w slot) = some (.word v) → v ≠ 0 →
      MemSpec body m (fun k m' ↦ ∃ g', Inv g' m' ∧ μ g' < μ g ∧ k + 4 + Φ g' ≤ Φ g))
    {g : G} {m : Mem w} (start : Inv g m) :
    MemSpec (whileCell slot body) m
      (fun k m' ↦ ∃ g', Inv g' m' ∧ m' (BitVec.ofNat w slot) = some (.word 0) ∧ k ≤ Φ g + 3) := by
  intro tape cursor σ hσ; subst hσ
  have aux : ∀ (n : ℕ) (g : G) (σ : Store w), μ g ≤ n → Inv g σ.memory →
      σ.reg 6 = σ.memory (BitVec.ofNat w slot) →
      ∃ (k : ℕ) (out : Store w),
        Exec tape (.loop 6 (.seq body (loadRankArcControl 6 7 slot))) σ cursor k
          (.normal out cursor) ∧
        k ≤ Φ g + 1 ∧ ∃ g', Inv g' out.memory ∧
          out.memory (BitVec.ofNat w slot) = some (.word 0) := by
    intro n
    induction n with
    | zero =>
      intro g σ hμ hI hr
      obtain ⟨v, hv⟩ := guard g _ hI
      by_cases hz : v = 0
      · subst hz; exact ⟨1, σ, Exec.loopExit (by rw [hr, hv]), by omega, g, hI, hv⟩
      · obtain ⟨k, s1, e1, g', hI', hlt, hc⟩ := step g _ v hI hv hz tape cursor σ rfl
        omega
    | succ n ih =>
      intro g σ hμ hI hr
      obtain ⟨v, hv⟩ := guard g _ hI
      by_cases hz : v = 0
      · subst hz; exact ⟨1, σ, Exec.loopExit (by rw [hr, hv]), by omega, g, hI, hv⟩
      · obtain ⟨k, s1, e1, g', hI', hlt, hc⟩ := step g _ v hI hv hz tape cursor σ rfl
        obtain ⟨v', hv'⟩ := guard g' _ hI'
        obtain ⟨s2, e2, r6, m2, -⟩ := loadRankArcControl_exec (σ := s1) (tape := tape)
          (cursor := cursor) 6 7 fits hv'
        obtain ⟨k3, out, e3, hk3, post⟩ := ih g' s2 (by omega) (by rw [m2]; exact hI')
          (by rw [r6, m2, hv'])
        exact ⟨(k + 2) + 2 + k3, out,
          Exec.loopNormal (by rw [hr, hv]) hz (Exec.seqNormal e1 e2) e3, by omega, post⟩
  obtain ⟨v, hv⟩ := guard g _ start
  obtain ⟨s1, e1, r6, m1, -⟩ := loadRankArcControl_exec (σ := σ) (tape := tape) (cursor := cursor)
    6 7 fits hv
  obtain ⟨k, out, e, hk, g', hI, hz⟩ := aux (μ g) g s1 le_rfl (by rw [m1]; exact start)
    (by rw [r6, m1, hv])
  exact ⟨2 + k, out, Exec.seqNormal e1 e, g', hI, hz, by omega⟩

#print axioms MemSpec.bind
#print axioms MemSpec.mono
#print axioms MemSpec.of_exec
#print axioms halveCell_spec
#print axioms bumpCell_spec
#print axioms derefRealCell_spec
#print axioms copyWordCell_spec
#print axioms subCells_spec
#print axioms addConstCell_spec
#print axioms subConstCell_spec
#print axioms storeWordDeref_spec
#print axioms ofNat_word_ne_zero
#print axioms MemSpec.iteCell_zero
#print axioms MemSpec.iteCell_nonzero
#print axioms MemSpec.whileCell

end BaselineAudit
