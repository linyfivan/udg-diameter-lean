module

public import MemSpecLayoutAudit
public import Imp03SubGroundAudit

namespace ImproveAudit

open BaselineAudit UDG.Ram

@[expose] public def scatterBody (C δ : ℕ) : Stmt :=
  .seq (derefWordCell (C + 1) 0 (C + 3))
  (.seq (bumpCell (C + 4) (C + 5) (C + 3) 1)
  (.seq (storeWordDeref (C + 2) (C + 4) 0)
  (.seq (addConstCell (C + 1) (C + 1) 1)
  (.seq (addConstCell (C + 2) (C + 2) δ) (subConstCell C C 1)))))

@[expose] public def scatterProgram (C δ : ℕ) : Stmt := whileCell C (scatterBody C δ)

@[expose] public def invPosProgram (C : ℕ) : Stmt := scatterProgram C 1

@[expose] public def invPosClearProgram (C : ℕ) : Stmt := scatterProgram C 0

@[expose] public def fillBody (C : ℕ) : Stmt :=
  .seq (storeWordDeref (C + 2) (C + 1) 0)
  (.seq (addConstCell (C + 1) (C + 1) 1) (subConstCell C C 1))

@[expose] public def fillProgram (C : ℕ) : Stmt := whileCell C (fillBody C)

@[expose] public def ScatterInv {w : ℕ} (C A P N n s0 δ : ℕ) (ids : ℕ → ℕ) (m : Mem w) (i : ℕ)
    (m' : Mem w) : Prop :=
  i ≤ N ∧
  m' (BitVec.ofNat w C) = some (.word (BitVec.ofNat w i)) ∧
  m' (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w (A + (N - i)))) ∧
  m' (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w (s0 + δ * (N - i)))) ∧
  m' (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w P)) ∧
  (∀ j, j < N - i → m' (BitVec.ofNat w (P + ids j)) =
    some (.word (BitVec.ofNat w (s0 + δ * j)))) ∧
  (∀ p, p < n → (∀ j, j < N - i → ids j ≠ p) →
    m' (BitVec.ofNat w (P + p)) = m (BitVec.ofNat w (P + p))) ∧
  Keeps (C + 6) P (P + n) m m' ∧ Same 0 C m m'

private theorem scatter_value_succ (s0 δ t : ℕ) : s0 + δ * t + δ = s0 + δ * (t + 1) := by
  rw [Nat.mul_succ]; omega

public theorem scatterBody_spec {w C A P N n s0 δ i : ℕ} {ids : ℕ → ℕ} {m m₁ : Mem w}
    (ctrl : C + 6 ≤ A) (below : A + N ≤ P) (fits : P + n < 2 ^ w)
    (deltaFits : δ < 2 ^ w) (idsLt : ∀ j, j < N → ids j < n)
    (distinct : ∀ i j, i < N → j < N → ids i = ids j → i = j)
    (idsCells : ∀ j, j < N → m (BitVec.ofNat w (A + j)) = some (.word (BitVec.ofNat w (ids j))))
    (inv : ScatterInv C A P N n s0 δ ids m (i + 1) m₁) :
    MemSpec (scatterBody C δ) m₁ fun k m' ↦ ScatterInv C A P N n s0 δ ids m i m' ∧ k ≤ 40 := by
  obtain ⟨hi, hc, hs, hv, hb, hit, miss, f, same⟩ := inv
  have tN : N - (i + 1) < N := by omega
  have idt := idsLt _ tN
  have rd : m₁ (BitVec.ofNat w (A + (N - (i + 1)) + 0)) =
      some (.word (BitVec.ofNat w (ids (N - (i + 1))))) := by
    rw [Nat.add_zero, f.read (by omega) (by omega) (Or.inl (by omega))]
    exact idsCells _ tN
  unfold scatterBody
  mstep derefWordCell_spec hs rd
  mstep bumpCell_spec (mult := 1) (a := P) (b := ids (N - (i + 1))) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (p := P + 1 * ids (N - (i + 1))) (by cell_read) (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mlast subConstCell_spec (by cell_read)
  refine ⟨⟨by omega, by cell_read, ?_, ?_, by cell_read, ?_, ?_, ?_, ?_⟩, by omega⟩
  · cell_read [show A + (N - (i + 1)) + 1 = A + (N - i) by omega]
  · rw [show N - i = N - (i + 1) + 1 by omega, ← scatter_value_succ]
    cell_read
  · intro j hj
    by_cases hjt : j = N - (i + 1)
    · subst hjt
      cell_read
    · have jt : j < N - (i + 1) := by omega
      have idj := idsLt j (by omega)
      have ne : ids j ≠ ids (N - (i + 1)) := fun e ↦ hjt (distinct _ _ (by omega) tN e)
      have := hit j jt
      cell_read
  · intro p hp hmiss
    have ne : ids (N - (i + 1)) ≠ p := hmiss _ (by omega)
    have := miss p hp (fun j hj ↦ hmiss j (by omega))
    cell_read
  · refine Keeps.update ?_ (by omega) (by omega)
    refine Keeps.update ?_ (by omega) (by omega)
    refine Keeps.update ?_ (by omega) (by omega)
    refine Keeps.update ?_ (by omega) (by omega)
    refine Keeps.update ?_ (by omega) (by omega)
    refine Keeps.update ?_ (by omega) (by omega)
    exact f
  · refine Same.update ?_ (by omega) (by omega)
    refine Same.update ?_ (by omega) (by omega)
    refine Same.update ?_ (by omega) (by omega)
    refine Same.update ?_ (by omega) (by omega)
    refine Same.update ?_ (by omega) (by omega)
    refine Same.update ?_ (by omega) (by omega)
    exact same

public theorem scatter_spec {w C A P N n s0 δ : ℕ} {ids : ℕ → ℕ} {m : Mem w}
    (ctrl : C + 6 ≤ A) (below : A + N ≤ P) (fits : P + n < 2 ^ w)
    (deltaFits : δ < 2 ^ w) (idsLt : ∀ j, j < N → ids j < n)
    (distinct : ∀ i j, i < N → j < N → ids i = ids j → i = j)
    (cntCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w N)))
    (srcCell : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w A)))
    (valCell : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w s0)))
    (baseCell : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w P)))
    (idsCells : ∀ j, j < N → m (BitVec.ofNat w (A + j)) = some (.word (BitVec.ofNat w (ids j)))) :
    MemSpec (scatterProgram C δ) m fun k m' ↦
      (∀ j, j < N → m' (BitVec.ofNat w (P + ids j)) =
        some (.word (BitVec.ofNat w (s0 + δ * j)))) ∧
      (∀ p, p < n → (∀ j, j < N → ids j ≠ p) →
        m' (BitVec.ofNat w (P + p)) = m (BitVec.ofNat w (P + p))) ∧
      Keeps (C + 6) P (P + n) m m' ∧ Same 0 C m m' ∧ k ≤ 44 * N + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 40)
    (ScatterInv C A P N n s0 δ ids m) (by omega) ?_ ?_ (N := N) ?_) ?_
  · rintro i m' ⟨hi, hc, -⟩
    exact ⟨by omega, hc⟩
  · intro i m₁ inv
    exact scatterBody_spec ctrl below fits deltaFits idsLt distinct idsCells inv
  · refine ⟨le_rfl, cntCell, by simpa using srcCell, by simpa using valCell, baseCell,
      fun j hj ↦ by omega, fun p _ _ ↦ rfl, Keeps.refl _ _ _ m, Same.refl _ _ _⟩
  · rintro k m' ⟨⟨-, -, -, -, -, hit, miss, f, same⟩, hk⟩
    exact ⟨fun j hj ↦ hit j (by omega), fun p hp h ↦ miss p hp (fun j hj ↦ h j (by omega)),
      f, same, by omega⟩

@[expose] public def FillInv {w : ℕ} (C P n z : ℕ) (m : Mem w) (i : ℕ) (m' : Mem w) : Prop :=
  i ≤ n ∧
  m' (BitVec.ofNat w C) = some (.word (BitVec.ofNat w i)) ∧
  m' (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w (P + (n - i)))) ∧
  m' (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w z)) ∧
  (∀ p, p < n - i → m' (BitVec.ofNat w (P + p)) = some (.word (BitVec.ofNat w z))) ∧
  Keeps (C + 3) P (P + n) m m' ∧ Same 0 C m m'

public theorem fillProgram_spec {w C P n z : ℕ} {m : Mem w}
    (ctrl : C + 3 ≤ P) (fits : P + n < 2 ^ w)
    (cntCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w n)))
    (curCell : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w P)))
    (valCell : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w z))) :
    MemSpec (fillProgram C) m fun k m' ↦
      (∀ p, p < n → m' (BitVec.ofNat w (P + p)) = some (.word (BitVec.ofNat w z))) ∧
      Keeps (C + 3) P (P + n) m m' ∧ Same 0 C m m' ∧ k ≤ 23 * n + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 19) (FillInv C P n z m) (by omega) ?_ ?_
    (N := n) ?_) ?_
  · rintro i m' ⟨hi, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hi, hc, hs, hv, done, f, same⟩
    unfold fillBody
    mstep storeWordDeref_spec (p := P + (n - (i + 1))) hv hs
    mstep addConstCell_spec (by cell_read)
    mlast subConstCell_spec (by cell_read)
    refine ⟨⟨by omega, by cell_read, ?_, by cell_read, ?_, ?_, ?_⟩, by omega⟩
    · cell_read [show P + (n - (i + 1)) + 1 = P + (n - i) by omega]
    · intro p hp
      by_cases hpd : p = n - (i + 1)
      · subst hpd; cell_read
      · have := done p (by omega)
        cell_read
    · refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      exact f
    · refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      exact same
  · exact ⟨le_rfl, cntCell, by simpa using curCell, valCell, fun p hp ↦ by omega,
      Keeps.refl _ _ _ m, Same.refl _ _ _⟩
  · rintro k m' ⟨⟨-, -, -, -, done, f, same⟩, hk⟩
    exact ⟨fun p hp ↦ done p (by omega), f, same, by omega⟩

@[expose] public noncomputable def invPosFn (ids : ℕ → ℕ) (N z p : ℕ) : ℕ := by
  classical
  exact if h : ∃ j, j < N ∧ ids j = p then Nat.find h else z

public theorem invPosFn_hit {ids : ℕ → ℕ} {N z j : ℕ} (hj : j < N)
    (distinct : ∀ i j, i < N → j < N → ids i = ids j → i = j) : invPosFn ids N z (ids j) = j := by
  classical
  have h : ∃ j', j' < N ∧ ids j' = ids j := ⟨j, hj, rfl⟩
  unfold invPosFn
  rw [dite_eq_left_of_eq_true (eq_true h)]
  obtain ⟨lt, eq⟩ := Nat.find_spec h
  exact distinct _ _ lt hj eq

public theorem invPosFn_miss {ids : ℕ → ℕ} {N z p : ℕ} (miss : ∀ j, j < N → ids j ≠ p) :
    invPosFn ids N z p = z := by
  classical
  unfold invPosFn
  have hn : ¬ ∃ j, j < N ∧ ids j = p := fun ⟨j, hj, e⟩ ↦ miss j hj e
  rw [dite_eq_right_of_eq_false (eq_false hn)]

@[expose] public def CleanWords {w : ℕ} (P n z : ℕ) (m : Mem w) : Prop :=
  ∀ p, p < n → m (BitVec.ofNat w (P + p)) = some (.word (BitVec.ofNat w z))

@[expose] public def InvPosWords {w : ℕ} (P n z N : ℕ) (ids : ℕ → ℕ) (m : Mem w) : Prop :=
  ∀ p, p < n → m (BitVec.ofNat w (P + p)) = some (.word (BitVec.ofNat w (invPosFn ids N z p)))

public theorem invPosProgram_spec {w C A P N n z : ℕ} {ids : ℕ → ℕ} {m : Mem w}
    (ctrl : C + 6 ≤ A) (below : A + N ≤ P) (fits : P + n < 2 ^ w)
    (idsLt : ∀ j, j < N → ids j < n)
    (distinct : ∀ i j, i < N → j < N → ids i = ids j → i = j)
    (clean : CleanWords P n z m)
    (cntCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w N)))
    (srcCell : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w A)))
    (valCell : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w 0)))
    (baseCell : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w P)))
    (idsCells : ∀ j, j < N → m (BitVec.ofNat w (A + j)) = some (.word (BitVec.ofNat w (ids j)))) :
    MemSpec (invPosProgram C) m fun k m' ↦
      InvPosWords P n z N ids m' ∧ Keeps (C + 6) P (P + n) m m' ∧ Same 0 C m m' ∧
        k ≤ 44 * N + 3 := by
  refine MemSpec.mono (scatter_spec (δ := 1) ctrl below fits (by omega) idsLt distinct cntCell srcCell
    valCell baseCell idsCells) ?_
  rintro k m' ⟨hit, miss, f, same, hk⟩
  refine ⟨fun p hp ↦ ?_, f, same, hk⟩
  by_cases h : ∃ j, j < N ∧ ids j = p
  · obtain ⟨j, hj, rfl⟩ := h
    rw [hit j hj, invPosFn_hit hj distinct]
    simp
  · have hm : ∀ j, j < N → ids j ≠ p := fun j hj e ↦ h ⟨j, hj, e⟩
    rw [miss p hp hm, invPosFn_miss hm]
    exact clean p hp

public theorem invPosClearProgram_spec {w C A P N n z : ℕ} {ids : ℕ → ℕ} {m : Mem w}
    (ctrl : C + 6 ≤ A) (below : A + N ≤ P) (fits : P + n < 2 ^ w)
    (idsLt : ∀ j, j < N → ids j < n)
    (distinct : ∀ i j, i < N → j < N → ids i = ids j → i = j)
    (others : ∀ p, p < n → (∀ j, j < N → ids j ≠ p) →
      m (BitVec.ofNat w (P + p)) = some (.word (BitVec.ofNat w z)))
    (cntCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w N)))
    (srcCell : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w A)))
    (valCell : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w z)))
    (baseCell : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w P)))
    (idsCells : ∀ j, j < N → m (BitVec.ofNat w (A + j)) = some (.word (BitVec.ofNat w (ids j)))) :
    MemSpec (invPosClearProgram C) m fun k m' ↦
      CleanWords P n z m' ∧ Keeps (C + 6) P (P + n) m m' ∧ Same 0 C m m' ∧
        k ≤ 44 * N + 3 := by
  refine MemSpec.mono (scatter_spec (δ := 0) ctrl below fits (by omega) idsLt distinct cntCell srcCell
    valCell baseCell idsCells) ?_
  rintro k m' ⟨hit, miss, f, same, hk⟩
  refine ⟨fun p hp ↦ ?_, f, same, hk⟩
  by_cases h : ∃ j, j < N ∧ ids j = p
  · obtain ⟨j, hj, rfl⟩ := h
    rw [hit j hj]
    simp
  · have hm : ∀ j, j < N → ids j ≠ p := fun j hj e ↦ h ⟨j, hj, e⟩
    rw [miss p hp hm]
    exact others p hp hm

public theorem InvPosWords.others {w P n z N : ℕ} {ids : ℕ → ℕ} {m : Mem w}
    (h : InvPosWords P n z N ids m) :
    ∀ p, p < n → (∀ j, j < N → ids j ≠ p) →
      m (BitVec.ofNat w (P + p)) = some (.word (BitVec.ofNat w z)) := by
  intro p hp hm
  rw [h p hp, invPosFn_miss hm]

public theorem invPos_subGround {lam mu : ℕ → ℕ} {N N' z : ℕ} (sentinel : N' ≤ z)
    (muDistinct : ∀ i j, i < N' → j < N' → mu i = mu j → i = j)
    (lamInj : ∀ i i', i < N → i' < N → lam i = lam i' → i = i')
    (muIn : ∀ j, j < N' → ∃ i, i < N ∧ lam i = mu j) :
    SubGround lam mu N N' (invPosFn mu N' z) where
  pos_mu j hj := invPosFn_hit hj muDistinct
  lam_inj := lamInj
  pos_lam i _ hk := by
    classical
    by_cases h : ∃ j, j < N' ∧ mu j = lam i
    · obtain ⟨j, hj, e⟩ := h
      rw [← e, invPosFn_hit hj muDistinct]
    · rw [invPosFn_miss (fun j hj e ↦ h ⟨j, hj, e⟩)] at hk
      omega
  mu_in j hj := by
    obtain ⟨i, hi, e⟩ := muIn j hj
    exact ⟨i, hi, e⟩

#print axioms scatterBody_spec
#print axioms scatter_spec
#print axioms fillProgram_spec
#print axioms invPosFn_hit
#print axioms invPosFn_miss
#print axioms invPosProgram_spec
#print axioms invPosClearProgram_spec
#print axioms InvPosWords.others
#print axioms invPos_subGround

end ImproveAudit
