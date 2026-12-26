module

public import SmallN74AllPairsAudit

namespace BaselineAudit
open UDG.Ram

@[expose] public noncomputable def totFlag {n : ℕ} (G : SimpleGraph (Fin n)) (s : Fin n) : Bool :=
  anyBelow (fun v ↦ decide (apDist G s v = n)) n

public theorem totFlag_iff {n : ℕ} (G : SimpleGraph (Fin n)) (s : Fin n) :
    totFlag G s = true ↔ ∃ v : Fin n, ¬ G.Reachable s v := by
  unfold totFlag
  simp only [anyBelow_iff, decide_eq_true_eq, apDist_eq_iff]
  constructor
  · rintro ⟨v, -, h⟩
    exact ⟨v, h⟩
  · rintro ⟨v, h⟩
    exact ⟨v, v.isLt, h⟩

public theorem totFlag_eq_true_iff {n : ℕ} (G : SimpleGraph (Fin n)) (s : Fin n) :
    totFlag G s = true ↔ ¬ G.Connected := by
  rw [totFlag_iff]
  constructor
  · rintro ⟨v, h⟩ c
    exact h (c.preconnected s v)
  · intro nc
    by_contra h
    have r : ∀ v : Fin n, G.Reachable s v := fun v ↦ by
      by_contra hv
      exact h ⟨v, hv⟩
    exact nc ((SimpleGraph.connected_iff G).mpr ⟨fun u v ↦ (r u).symm.trans (r v), ⟨s⟩⟩)

public theorem totFlag_eq_false_iff {n : ℕ} (G : SimpleGraph (Fin n)) (s : Fin n) :
    totFlag G s = false ↔ G.Connected := by
  rw [← Bool.not_eq_true, totFlag_eq_true_iff, not_not]

@[expose] public def totalScan74 (bfs : Stmt) : Stmt :=
  .seq (subCells 177 dir74N dir74N)
  (.seq (subCells 178 dir74N dir74N)
  (.seq (subCells 179 dir74N dir74N)
  (.seq (copyWordCell dir74N 180)
  (.seq (addConstCell 181 (dir74Base .bfsWork) 16)
  (.seq (subCells 182 180 180)
  (.seq (whileCell 180 apSeedBody)
  (.seq (storeWordDeref dir74N (dir74Base .bfsWork) 0)
  (.seq bfs
  (.seq (copyWordCell dir74N 180)
  (.seq (addConstCell 181 (dir74Base .bfsWork) 17)
  (.seq (bumpCell 181 181 dir74N 1) (whileCell 180 apScanBody))))))))))))

@[expose] public def total74 (bfs : Stmt) : Stmt :=
  .seq (totalScan74 bfs) (iteCell 179 skipStmt .retInf)

@[expose] public def TotalFrame74 (n : ℕ) (a : ℕ) : Prop :=
  a < 128 ∨ (177 ≤ a ∧ a < 185) ∨ (256 ≤ a ∧ a < seg n) ∨
    (regionBase n .bfsWork ≤ a ∧ a < regionBase n .bfsWork + seg n)

public theorem totalScan74_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T)
    {n : ℕ} (hn : 0 < n) {ctx : Section74Context n} {m : Mem (wordWidth 96 n)}
    (dir : Dir74 m n ctx.Δ) (input : InputAt m (regionBase n .input) ctx.point)
    (ready : Ready n ctx m) :
    MemSpec (totalScan74 bfs) m fun k m' ↦
      m' (BitVec.ofNat _ 179) = some (.word (bitWord _ (totFlag ctx.graph ⟨0, hn⟩))) ∧
      Ready n ctx m' ∧ FrameOn (TotalFrame74 n) m m' ∧ k ≤ T n + 87 * n + 69 := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have fits := static74_fits n
  have mb := bfs74_mailbox n
  have hN : dir74N = 193 := rfl
  have hdW : dir74Base .bfsWork = 228 := rfl
  obtain ⟨dN, -, -, -, dB⟩ := id dir
  have dW := dB .bfsWork
  unfold totalScan74
  mstep subCells_spec (by vr_read dN) (by vr_read dN)
  mstep subCells_spec (by vr_read dN) (by vr_read dN)
  mstep subCells_spec (by vr_read dN) (by vr_read dN)
  mstep copyWordCell_spec (by vr_read dN)
  mstep addConstCell_spec (by vr_read dW)
  mstep subCells_spec (by vr_read) (by vr_read)

  refine MemSpec.bind (apSeedLoop_spec (Sd := regionBase n .bfsWork + 16) (si := 0)
    hn (by omega) (by omega) (by vr_val) (by vr_val) (by vr_val) (by vr_val)) ?_
  rintro k₄ m₄ ⟨marks, f₄, c₄⟩
  have r178 : Holds m₄ 178 0 := by
    unfold Holds
    rw [f₄.read (i := 178) (by omega) (by omega)]
    vr_val
  have r179 : Holds m₄ 179 0 := by
    unfold Holds
    rw [f₄.read (i := 179) (by omega) (by omega)]
    vr_val
  have n4 : m₄ (BitVec.ofNat _ dir74N) = some (.word (BitVec.ofNat _ n)) := by
    rw [f₄.read (i := dir74N) (by omega) (by omega)]
    vr_read dN
  have w4 : m₄ (BitVec.ofNat _ (dir74Base .bfsWork)) =
      some (.word (BitVec.ofNat _ (regionBase n .bfsWork))) := by
    rw [f₄.read (i := dir74Base .bfsWork) (by omega) (by omega)]
    vr_read dW
  mstep storeWordDeref_spec (p := regionBase n .bfsWork) n4 w4

  have fA : FrameOn (fun a ↦ (177 ≤ a ∧ a < 185) ∨
      (regionBase n .bfsWork ≤ a ∧ a < regionBase n .bfsWork + 16 + n)) m
      (cellUpdate m₄ (regionBase n .bfsWork + 0) (.word (BitVec.ofNat _ n))) := by
    refine FrameOn.update ?_ (by omega) (by omega)
    refine FrameOn.trans ?_ (f₄.mono fun a h ↦ by omega)
    vr_frame
  have dir₅ : Dir74 (cellUpdate m₄ (regionBase n .bfsWork + 0) (.word (BitVec.ofNat _ n))) n
      ctx.Δ := dir.of_same (fA.same fun a h1 h2 ↦ by
        simp only [low74Dir, cstackBase] at h1 h2; omega) (by unfold cstackBase; omega)
  have input₅ := input.of_frame fA (by omega) (fun a h1 h2 ↦ by omega)
  have ready₅ := hbfs.ready_frame ctx m _ ready
    (fA.same fun a h1 h2 ↦ by simp only [low74Dir, cstackBase] at h1 h2 ⊢; omega)
    (fA.same fun a h1 h2 ↦ by omega) (fA.same fun a h1 h2 ↦ by omega)
    (fA.same fun a h1 h2 ↦ by omega)
  have depth : Holds (cellUpdate m₄ (regionBase n .bfsWork + 0) (.word (BitVec.ofNat _ n)))
      (bfsDepth74 n) n := by
    unfold Holds bfsDepth74
    rw [Nat.add_zero, cellUpdate_same]
  let s : Fin n := ⟨0, hn⟩
  have seedCells : ∀ v : Fin n,
      Holds (cellUpdate m₄ (regionBase n .bfsWork + 0) (.word (BitVec.ofNat _ n)))
        (bfsSeed74 n + v) (if v ∈ ({s} : Finset (Fin n)) then 1 else 0) := by
    intro v
    have mv := marks v
    unfold Holds bfsSeed74
    rw [cellUpdate_other _ _ (by omega) (by omega) (by omega)]
    by_cases hv : (v : ℕ) = 0
    · have mem : v ∈ ({s} : Finset (Fin n)) := by simp [s, Fin.ext_iff, hv]
      have e1 : (if (v : ℕ) = 0 then 1 else 0) = 1 := by simp [hv]
      simp only [mem, ↓reduceIte]
      rw [e1] at mv
      exact mv
    · have mem : v ∉ ({s} : Finset (Fin n)) := by simp [s, Fin.ext_iff, hv]
      have e0 : (if (v : ℕ) = 0 then 1 else 0) = 0 := by simp [hv]
      simp only [mem, ↓reduceIte]
      rw [e0] at mv
      exact mv
  refine MemSpec.bind (hbfs.spec ctx _ {s} n (by omega) dir₅ input₅ ready₅ depth seedCells) ?_
  rintro c₆ m₆ ⟨dist, ready₆, sLow, sMid, sHigh, cB⟩
  have fBfs := FrameOn.of_bfs sLow sMid sHigh
  have dir₆ : Dir74 m₆ n ctx.Δ := dir₅.of_same
    (sLow.mono (by unfold low74Query low74Dir; omega) le_rfl) (by unfold cstackBase; omega)
  obtain ⟨dN6, -, -, -, dB6⟩ := dir₆
  have dW6 := dB6 .bfsWork
  have keep : ∀ a, 177 ≤ a → a < 180 → m₆ (BitVec.ofNat _ a) = m₄ (BitVec.ofNat _ a) := by
    intro a h1 h2
    rw [sLow.read (by omega) (by unfold low74Query; omega) (by unfold cstackBase; omega),
      cellUpdate_other _ _ (by omega) (by omega) (by omega)]
  mstep copyWordCell_spec (by vr_read dN6)
  mstep addConstCell_spec (by vr_read dW6)
  mstep bumpCell_spec (by vr_read) (by vr_read dN6)

  have dCells : ∀ v : Fin n, Holds (cellUpdate (cellUpdate (cellUpdate m₆ 180
      (.word (BitVec.ofNat _ n))) 181 (.word (BitVec.ofNat _ (regionBase n .bfsWork + 17))))
      181 (.word (BitVec.ofNat _ (regionBase n .bfsWork + 17 + 1 * n))))
      (regionBase n .bfsWork + 17 + 1 * n + v) (apDist ctx.graph s v) := by
    intro v
    have dv := dist v
    rw [Finset.coe_singleton] at dv
    simp (disch := omega) only [Holds, cellUpdate_other]
    rw [show regionBase n .bfsWork + 17 + 1 * n + v = bfsDist74 n + v by unfold bfsDist74; omega]
    exact dv
  refine MemSpec.mono (apScanLoop_spec (Dd := regionBase n .bfsWork + 17 + 1 * n)
    (d := apDist ctx.graph s) (M := 0) (F := false) (by omega) (by omega)
    (fun v ↦ apDist_le _ s v) (Nat.zero_le n) (by vr_read dN6) dCells (by vr_val) (by vr_read)
    (by vr_read ((keep 178 (by omega) (by omega)).trans r178))
    (by vr_read ((keep 179 (by omega) (by omega)).trans r179))) ?_
  rintro k₁₀ m₁₀ ⟨-, fl10, f10, c10⟩
  have fC : FrameOn (fun a ↦ 177 ≤ a ∧ a < 185) m₆ m₁₀ := by
    refine FrameOn.trans ?_ (f10.mono fun a h ↦ by omega)
    vr_frame
  refine ⟨?_, ?_, ?_, by omega⟩
  · rw [Bool.false_or] at fl10
    exact fl10
  · exact hbfs.ready_frame ctx m₆ _ ready₆
      (fC.same fun a h1 h2 ↦ by simp only [low74Dir, cstackBase] at h1 h2 ⊢; omega)
      (fC.same fun a h1 h2 ↦ by omega) (fC.same fun a h1 h2 ↦ by omega)
      (fC.same fun a h1 h2 ↦ by unfold bfsPrivate74 at h1; omega)
  · unfold TotalFrame74
    exact (fA.mono fun a h ↦ by omega).trans
      ((fBfs.mono fun a h ↦ by omega).trans (fC.mono fun a h ↦ by omega))

public theorem total74_returns_top
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T)
    {n : ℕ} (hn : 0 < n) {ctx : Section74Context n} {m : Mem (wordWidth 96 n)}
    (dir : Dir74 m n ctx.Δ) (input : InputAt m (regionBase n .input) ctx.point)
    (ready : Ready n ctx m) (disc : ¬ ctx.graph.Connected)
    (tape : BitTape) (cursor : ℕ) (σ : Store (wordWidth 96 n)) (hσ : σ.memory = m) :
    ∃ k, Exec tape (total74 bfs) σ cursor k (.returned ⊤) ∧ k ≤ T n + 87 * n + 74 := by
  obtain ⟨k₁, s₁, e₁, fl, -, -, hk⟩ :=
    totalScan74_spec hbfs hn dir input ready tape cursor σ hσ
  have fits := static74_fits n
  have low := low_le_seg n
  obtain ⟨-, -, -, bB, -⟩ := static74_bases n
  rw [(totFlag_eq_true_iff ctx.graph ⟨0, hn⟩).mpr disc] at fl
  obtain ⟨s₂, e₂, r0, -, -⟩ := loadRankArcControl_exec (σ := s₁) (tape := tape)
    (cursor := cursor) 0 7 (by omega) fl
  unfold total74 iteCell
  exact ⟨_, Exec.seqNormal e₁ (Exec.seqNormal e₂
    (Exec.iteNonzero r0 (one_ne_zero_bitvec (by omega)) Exec.retInf)), by omega⟩

public theorem total74_exactDiameter
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T)
    {n : ℕ} (hn : 0 < n) (point : UDG.Spec.Input n) (E Δ : ℕ) {m : Mem (wordWidth 96 n)}
    (dir : Dir74 m n Δ)
    (input : InputAt m (regionBase n .input) (Section74Context.ofInput point E Δ).point)
    (ready : Ready n (Section74Context.ofInput point E Δ) m)
    (disc : ¬ (UDG.Spec.unitDiskGraph point).Connected)
    (tape : BitTape) (cursor : ℕ) (σ : Store (wordWidth 96 n)) (hσ : σ.memory = m) :
    ∃ k, Exec tape (total74 bfs) σ cursor k (.returned (UDG.Spec.exactDiameter point)) ∧
      k ≤ T n + 87 * n + 74 := by
  rw [UDG.Spec.exactDiameter_disconnected hn point disc]
  refine total74_returns_top hbfs hn (ctx := Section74Context.ofInput point E Δ) dir input ready
    ?_ tape cursor σ hσ
  rw [Section74Context.ofInput_graph]
  exact disc

public theorem total74_connected_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T)
    {n : ℕ} (hn : 0 < n) {ctx : Section74Context n} {m : Mem (wordWidth 96 n)}
    (dir : Dir74 m n ctx.Δ) (input : InputAt m (regionBase n .input) ctx.point)
    (ready : Ready n ctx m) (conn : ctx.graph.Connected) :
    MemSpec (total74 bfs) m fun k m' ↦
      ctx.graph.Connected ∧ Ready n ctx m' ∧ FrameOn (TotalFrame74 n) m m' ∧
        k ≤ T n + 87 * n + 74 := by
  have fits := static74_fits n
  have low := low_le_seg n
  obtain ⟨-, -, -, bB, -⟩ := static74_bases n
  unfold total74
  refine MemSpec.bind (totalScan74_spec hbfs hn dir input ready) ?_
  rintro k₁ m₁ ⟨fl, ready₁, f₁, hk⟩
  rw [(totFlag_eq_false_iff ctx.graph ⟨0, hn⟩).mpr conn] at fl
  refine MemSpec.iteCell_zero fl (MemSpec.mono (skipStmt_spec m₁) ?_)
  rintro k m' ⟨rfl, rfl⟩
  exact ⟨conn, ready₁, f₁, by omega⟩

public theorem total74_ofInput_connected_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T)
    {n : ℕ} (hn : 0 < n) (point : UDG.Spec.Input n) (E Δ : ℕ) {m : Mem (wordWidth 96 n)}
    (dir : Dir74 m n Δ)
    (input : InputAt m (regionBase n .input) (Section74Context.ofInput point E Δ).point)
    (ready : Ready n (Section74Context.ofInput point E Δ) m)
    (conn : (UDG.Spec.unitDiskGraph point).Connected) :
    MemSpec (total74 bfs) m fun k m' ↦
      (Section74Context.ofInput point E Δ).graph.Connected ∧
        Ready n (Section74Context.ofInput point E Δ) m' ∧ FrameOn (TotalFrame74 n) m m' ∧
        k ≤ T n + 87 * n + 74 :=
  total74_connected_spec hbfs hn (ctx := Section74Context.ofInput point E Δ) dir input ready
    (by rw [Section74Context.ofInput_graph]; exact conn)

public theorem total74_ofInput_cases
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T)
    {n : ℕ} (hn : 0 < n) (point : UDG.Spec.Input n) (E Δ : ℕ) {m : Mem (wordWidth 96 n)}
    (dir : Dir74 m n Δ)
    (input : InputAt m (regionBase n .input) (Section74Context.ofInput point E Δ).point)
    (ready : Ready n (Section74Context.ofInput point E Δ) m)
    (tape : BitTape) (cursor : ℕ) (σ : Store (wordWidth 96 n)) (hσ : σ.memory = m) :
    (¬ (UDG.Spec.unitDiskGraph point).Connected ∧
      ∃ k, Exec tape (total74 bfs) σ cursor k (.returned (UDG.Spec.exactDiameter point)) ∧
        k ≤ T n + 87 * n + 74) ∨
    ((Section74Context.ofInput point E Δ).graph.Connected ∧
      ∃ k out, Exec tape (total74 bfs) σ cursor k (.normal out cursor) ∧
        Ready n (Section74Context.ofInput point E Δ) out.memory ∧
        FrameOn (TotalFrame74 n) m out.memory ∧ k ≤ T n + 87 * n + 74) := by
  by_cases conn : (UDG.Spec.unitDiskGraph point).Connected
  · right
    obtain ⟨k, out, e, c, r, f, hk⟩ :=
      total74_ofInput_connected_spec hbfs hn point E Δ dir input ready conn tape cursor σ hσ
    exact ⟨c, k, out, e, r, f, hk⟩
  · left
    exact ⟨conn, total74_exactDiameter hbfs hn point E Δ dir input ready conn tape cursor σ hσ⟩

#print axioms totFlag_iff
#print axioms totFlag_eq_true_iff
#print axioms totFlag_eq_false_iff
#print axioms totalScan74_spec
#print axioms total74_returns_top
#print axioms total74_exactDiameter
#print axioms total74_connected_spec
#print axioms total74_ofInput_connected_spec
#print axioms total74_ofInput_cases

end BaselineAudit
