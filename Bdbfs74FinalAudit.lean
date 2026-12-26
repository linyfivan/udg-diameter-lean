module

public import Bdbfs74RowAudit
public import Ldd74TablesAudit
public import Bfs74SeedsAudit
public import Static74FrameAudit

namespace BaselineAudit
open UDG.Ram

section Logic

variable {n : ℕ} (G : SimpleGraph (Fin n)) (L : StaticData74 n)

@[expose] public noncomputable def bdEcc74 (j : ℕ) : ℕ :=
  finExt (fun i : Fin L.B ↦ StaticData74.ecc G (L.bdAt i)) j

@[expose] public noncomputable def bdMax74 (k : ℕ) : ℕ := (Finset.range k).sup (bdEcc74 G L)

public theorem bdMax74_zero : bdMax74 G L 0 = 0 := by simp [bdMax74]

public theorem bdMax74_succ (k : ℕ) :
    bdMax74 G L (k + 1) = max (bdMax74 G L k) (bdEcc74 G L k) := by
  unfold bdMax74
  rw [Finset.range_add_one, Finset.sup_insert]
  exact sup_comm _ _

public theorem bdEcc74_of_lt {j : ℕ} (hj : j < L.B) :
    bdEcc74 G L j = StaticData74.ecc G (L.bdAt ⟨j, hj⟩) := by
  simp [bdEcc74, finExt, hj]

public theorem bdMax74_B : bdMax74 G L L.B = L.E G := by
  apply le_antisymm
  · apply Finset.sup_le
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [bdEcc74_of_lt G L hj']
    exact Finset.le_sup (f := StaticData74.ecc G) ((L.mem_bd).mpr ⟨_, rfl⟩)
  · unfold StaticData74.E StaticData74.bd
    rw [Finset.sup_image]
    apply Finset.sup_le
    intro i _
    have := Finset.le_sup (f := bdEcc74 G L) (Finset.mem_range.mpr i.isLt)
    rw [bdEcc74_of_lt G L i.isLt] at this
    exact this

variable {G}

public theorem ecc_le74 (conn : G.Connected) (v : Fin n) : StaticData74.ecc G v ≤ n :=
  Finset.sup_le fun t _ ↦ (dist_lt_of_reachable (conn.preconnected v t)).le

public theorem bdEcc74_le (conn : G.Connected) (j : ℕ) : bdEcc74 G L j ≤ n := by
  unfold bdEcc74 finExt
  split
  · exact ecc_le74 conn _
  · exact Nat.zero_le _

public theorem bdMax74_le (conn : G.Connected) (k : ℕ) : bdMax74 G L k ≤ n :=
  Finset.sup_le fun j _ ↦ bdEcc74_le L conn j

variable (G)

@[expose] public noncomputable def lrFlag74 (Δ p : ℕ) : ℕ :=
  finExt (fun q : Fin L.count ↦
    if Δ ^ 2 ≤ (L.piece q).card ∧ L.E G < L.eP G q + Δ then 1 else 0) p

public theorem largeCount_eq_sum74 (Δ : ℕ) :
    L.largeCount G Δ = ∑ q ∈ Finset.range L.count, lrFlag74 G L Δ q := by
  unfold StaticData74.largeCount lrFlag74
  rw [Finset.card_filter, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp [finExt, q.isLt]

end Logic

@[expose] public def bfInit74 : Stmt :=
  .seq (storeConstCell 0 176) (.seq (storeConstCell 0 189) (.seq (copyWordCell 205 188)
  (.seq (addConstCell 190 193 1) (.seq (storeConstCell 12 191)
  (.seq (order74OpCells .mul 190 190 191) (.seq (addConstCell 190 190 16)
    (order74OpCells .add 190 190 227)))))))

@[expose] public def bfTail74 : Stmt :=
  .seq (order74OpCells .lt 179 189 178) (.seq (order74OpCells .le 180 178 189)
  (.seq (order74OpCells .mul 179 179 178) (.seq (order74OpCells .mul 180 180 189)
  (.seq (order74OpCells .add 189 179 180) (.seq (order74OpCells .add 181 190 176)
  (.seq (storeWordDeref 178 181 0) (.seq (addConstCell 176 176 1) (subConstCell 188 188 1))))))))

@[expose] public def bfSetupA74 : Stmt :=
  .seq (copyWordCell 204 188) (.seq (storeConstCell 0 176) (.seq (addConstCell 182 193 1)
  (.seq (subCells 191 190 182) (subCells 183 191 182))))

@[expose] public def bfBodyA74 : Stmt :=
  .seq (order74OpCells .add 177 183 176) (.seq (derefWordCell 177 0 178)
  (.seq (order74OpCells .add 177 190 178) (.seq (derefWordCell 177 0 179)
  (.seq (order74OpCells .add 177 191 176) (.seq (storeWordDeref 179 177 0)
  (.seq (addConstCell 176 176 1) (subConstCell 188 188 1)))))))

@[expose] public def bfSetupB74 : Stmt :=
  .seq (copyWordCell 204 188) (.seq (storeConstCell 0 176) (.seq (addConstCell 182 193 1)
  (.seq (subCells 184 183 182) (.seq (subCells 184 184 182)
  (.seq (order74OpCells .mul 185 196 196) (storeConstCell 0 186))))))

@[expose] public def bfBodyB74 : Stmt :=
  .seq (order74OpCells .add 177 191 176) (.seq (derefWordCell 177 0 178)
  (.seq (order74OpCells .add 177 184 176) (.seq (derefWordCell 177 0 179)
  (.seq (order74OpCells .le 179 185 179) (.seq (order74OpCells .add 178 178 196)
  (.seq (order74OpCells .lt 178 189 178) (.seq (order74OpCells .mul 187 179 178)
  (.seq (order74OpCells .add 186 186 187) (.seq (order74OpCells .add 178 178 178)
  (.seq (order74OpCells .add 178 179 178) (.seq (order74OpCells .add 177 190 176)
  (.seq (storeWordDeref 178 177 0) (.seq (addConstCell 176 176 1)
    (subConstCell 188 188 1))))))))))))))

@[expose] public def bfDir74 : Stmt :=
  .seq (copyWordCell 189 201) (.seq (storeConstCell 4 177)
  (.seq (order74OpCells .mul 177 177 196) (.seq (order74OpCells .le 178 177 189)
  (.seq (order74OpCells .lt 179 189 177) (.seq (order74OpCells .mul 178 178 189)
  (.seq (order74OpCells .mul 179 179 177) (.seq (order74OpCells .add 178 178 179)
  (.seq (subCells 202 178 177) (.seq (order74OpCells .add 179 189 196)
  (.seq (subCells 203 179 202) (copyWordCell 186 207)))))))))))

@[expose] public def bfLoop74 (bfs : Stmt) : Stmt := whileCell 188 (.seq (bdRow74 bfs) bfTail74)

@[expose] public def bfFinish74 : Stmt :=
  .seq bfSetupA74 (.seq (whileCell 188 bfBodyA74)
  (.seq bfSetupB74 (.seq (whileCell 188 bfBodyB74) bfDir74)))

@[expose] public def bdFinal74 (bfs : Stmt) : Stmt :=
  .seq (.seq bfInit74 (bfLoop74 bfs)) bfFinish74

section Blocks

variable {w : ℕ} {m : Mem w}

public theorem bfInit74_spec {B n S : ℕ} (fits : 256 < 2 ^ w)
    (cB : Holds m 205 B) (cN : Holds m 193 n) (cS : Holds m 227 S) :
    MemSpec bfInit74 m fun k m' ↦ Holds m' 176 0 ∧ Holds m' 189 0 ∧ Holds m' 188 B ∧
      Holds m' 190 (S + 16 + 12 * (n + 1)) ∧
      FrameOn (fun a ↦ 176 ≤ a ∧ a < 192) m m' ∧ k = 39 := by
  unfold bfInit74
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep copyWordCell_spec (v := BitVec.ofNat w B) (by vr_read cB)
  mstep addConstCell_spec (by vr_read cN)
  mstep storeConstCell_spec
  mstep order74MulCells_spec (by cell_read) (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mlast order74AddCells_spec (by cell_read) (by vr_read cS)
  exact ⟨by vr_val, by vr_val, by vr_val, by vr_val, by vr_frame, by omega⟩

public theorem bfTail74_spec {i r E0 e Pb : ℕ}
    (lay : 256 ≤ Pb) (fit : Pb + i < 2 ^ w) (eLt : e < 2 ^ w) (E0Lt : E0 < 2 ^ w)
    (c176 : Holds m 176 i) (c188 : Holds m 188 (r + 1)) (c189 : Holds m 189 E0)
    (c190 : Holds m 190 Pb) (c178 : Holds m 178 e) :
    MemSpec bfTail74 m fun k m' ↦
      Holds m' 176 (i + 1) ∧ Holds m' 188 r ∧ Holds m' 189 (max E0 e) ∧ Holds m' 190 Pb ∧
      Holds m' (Pb + i) e ∧
      FrameOn (fun a ↦ (176 ≤ a ∧ a < 182) ∨ a = 188 ∨ a = 189 ∨ a = Pb + i) m m' ∧ k = 61 := by
  have hmax : (if E0 < e then 1 else 0) * e + (if e ≤ E0 then 1 else 0) * E0 = max E0 e := by
    rcases Nat.lt_or_ge E0 e with h | h
    · have h' : ¬ e ≤ E0 := by omega
      simp [h, h', max_eq_right h.le]
    · have h' : ¬ E0 < e := by omega
      simp [h, h']
  unfold bfTail74
  mstep dict74LtCells_spec (a := E0) (b := e) (e := if E0 < e then 1 else 0) c189 c178 E0Lt eLt rfl
  mstep dict74LeCells_spec (a := e) (b := E0) (e := if e ≤ E0 then 1 else 0)
    (by vr_read c178) (by vr_read c189) eLt E0Lt rfl
  mstep order74MulCells_spec (by cell_read) (by vr_read c178)
  mstep order74MulCells_spec (by cell_read) (by vr_read c189)
  mstep order74AddCells_spec (by cell_read) (by cell_read)
  mstep order74AddCells_spec (by vr_read c190) (by vr_read c176)
  mstep storeWordDeref_spec (p := Pb + i) (by vr_read c178) (by cell_read)
  mstep addConstCell_spec (by vr_read c176)
  mlast subConstCell_spec (by vr_read c188)
  refine ⟨by vr_val, by vr_val, ?_, by vr_read c190, by vr_read, by vr_frame, by omega⟩
  simp (disch := omega) only [Holds, cellUpdate_other, cellUpdate_same, Nat.add_zero]
  exact holds_word_congr hmax

public theorem bfSetupA74_spec {K n B12 : ℕ} (fits : 256 < 2 ^ w) (two : 2 * (n + 1) ≤ B12)
    (c204 : Holds m 204 K) (c193 : Holds m 193 n) (c190 : Holds m 190 B12)
    (nLt : n + 1 < 2 ^ w) :
    MemSpec bfSetupA74 m fun k m' ↦ Holds m' 188 K ∧ Holds m' 176 0 ∧
      Holds m' 191 (B12 - (n + 1)) ∧ Holds m' 183 (B12 - 2 * (n + 1)) ∧
      FrameOn (fun a ↦ a = 176 ∨ a = 182 ∨ a = 183 ∨ a = 188 ∨ a = 191) m m' ∧ k = 27 := by
  unfold bfSetupA74
  mstep copyWordCell_spec (v := BitVec.ofNat w K) (by vr_read c204)
  mstep storeConstCell_spec
  mstep addConstCell_spec (by vr_read c193)
  mstep subCells_spec (by vr_read c190) (by cell_read)
  mlast subCells_spec (by cell_read) (by cell_read)
  exact ⟨by vr_val, by vr_val, by vr_val, by vr_val, by vr_frame, by omega⟩

public theorem bfSetupB74_spec {K n B10 Δ : ℕ} (fits : 256 < 2 ^ w) (two : 2 * (n + 1) ≤ B10)
    (c204 : Holds m 204 K) (c193 : Holds m 193 n) (c183 : Holds m 183 B10)
    (c196 : Holds m 196 Δ) (nLt : n + 1 < 2 ^ w) :
    MemSpec bfSetupB74 m fun k m' ↦ Holds m' 188 K ∧ Holds m' 176 0 ∧
      Holds m' 184 (B10 - 2 * (n + 1)) ∧ Holds m' 185 (Δ * Δ) ∧ Holds m' 186 0 ∧
      FrameOn (fun a ↦ a = 176 ∨ a = 182 ∨ (184 ≤ a ∧ a < 187) ∨ a = 188) m m' ∧ k = 37 := by
  unfold bfSetupB74
  mstep copyWordCell_spec (v := BitVec.ofNat w K) (by vr_read c204)
  mstep storeConstCell_spec
  mstep addConstCell_spec (by vr_read c193)
  mstep subCells_spec (by vr_read c183) (by cell_read)
  mstep subCells_spec (by cell_read) (by cell_read)
  mstep order74MulCells_spec (by vr_read c196) (by vr_read c196)
  mlast storeConstCell_spec
  exact ⟨by vr_val, by vr_val, by vr_val, by vr_val, by vr_val, by vr_frame, by omega⟩

public theorem bfDir74_spec {E Δ c : ℕ} (fits : 4 * E + 4 * Δ + 256 < 2 ^ w)
    (c189 : Holds m 189 E) (c196 : Holds m 196 Δ) (c186 : Holds m 186 c) :
    MemSpec bfDir74 m fun k m' ↦
      Holds m' 201 E ∧ Holds m' 202 (E - 4 * Δ) ∧ Holds m' 203 (windowRounds E Δ) ∧
      Holds m' 207 c ∧
      FrameOn (fun a ↦ (177 ≤ a ∧ a < 180) ∨ a = 201 ∨ a = 202 ∨ a = 203 ∨ a = 207) m m' ∧
      k = 74 := by
  have hmx : (if 4 * Δ ≤ E then 1 else 0) * E + (if E < 4 * Δ then 1 else 0) * (4 * Δ) =
      E - 4 * Δ + 4 * Δ := by
    rcases Nat.lt_or_ge E (4 * Δ) with h | h
    · have h' : ¬ 4 * Δ ≤ E := by omega
      simp only [h, h', ite_true, ite_false]; omega
    · have h' : ¬ E < 4 * Δ := by omega
      simp only [h, h', ite_true, ite_false]; omega
  unfold bfDir74
  mstep copyWordCell_spec (v := BitVec.ofNat w E) (by vr_read c189)
  mstep storeConstCell_spec
  mstep order74MulCells_spec (by cell_read) (by vr_read c196)
  mstep dict74LeCells_spec (a := 4 * Δ) (b := E) (e := if 4 * Δ ≤ E then 1 else 0)
    (by vr_read) (by vr_read c189) (by omega) (by omega) rfl
  mstep dict74LtCells_spec (a := E) (b := 4 * Δ) (e := if E < 4 * Δ then 1 else 0)
    (by vr_read c189) (by vr_read) (by omega) (by omega) rfl
  mstep order74MulCells_spec (by cell_read) (by vr_read c189)
  mstep order74MulCells_spec (by cell_read) (by cell_read)
  mstep order74AddCells_spec (by cell_read) (by cell_read)
  mstep subCells_spec (a := E - 4 * Δ + 4 * Δ) (b := 4 * Δ)
    (by simp (disch := omega) only [cellUpdate_same]
        exact holds_word_congr hmx) (by cell_read)
  mstep order74AddCells_spec (by vr_read c189) (by vr_read c196)
  mstep subCells_spec (a := E + Δ) (b := E - 4 * Δ + 4 * Δ - 4 * Δ) (by cell_read) (by cell_read)
  mlast copyWordCell_spec (v := BitVec.ofNat w c) (by vr_read c186)
  refine ⟨by vr_val, by vr_val, ?_, by vr_val, by vr_frame, by omega⟩
  unfold windowRounds
  vr_val

public theorem bfLoopA74_spec {K N B10 B11 B12 : ℕ} {idx val : ℕ → ℕ}
    (ctl : 256 ≤ B10) (lay1 : B10 + K ≤ B11) (lay2 : B11 + K ≤ B12) (fit : B12 + N < 2 ^ w)
    (idxLt : ∀ p, p < K → idx p < N)
    (hidx : ∀ p, p < K → Holds m (B10 + p) (idx p))
    (hval : ∀ j, j < N → Holds m (B12 + j) (val j))
    (c188 : Holds m 188 K) (c176 : Holds m 176 0) (c183 : Holds m 183 B10)
    (c190 : Holds m 190 B12) (c191 : Holds m 191 B11) :
    MemSpec (whileCell 188 bfBodyA74) m fun k m' ↦
      (∀ p, p < K → Holds m' (B11 + p) (val (idx p))) ∧
      FrameOn (fun a ↦ (176 ≤ a ∧ a < 180) ∨ a = 188 ∨ (B11 ≤ a ∧ a < B11 + K)) m m' ∧
      k ≤ 58 * K + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 54)
    (fun r m' ↦ r ≤ K ∧ Holds m' 188 r ∧ Holds m' 176 (K - r) ∧
      (∀ p, p < K - r → Holds m' (B11 + p) (val (idx p))) ∧
      FrameOn (fun a ↦ (176 ≤ a ∧ a < 180) ∨ a = 188 ∨ (B11 ≤ a ∧ a < B11 + K)) m m')
    (by omega) ?_ ?_ (N := K) ?_) ?_
  · rintro r m' ⟨hle, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro r m₁ ⟨hle, hcnt, hp, done, f⟩
    have pk : K - (r + 1) < K := by omega
    have il := idxLt _ pk
    have rd : ∀ a v, a < 2 ^ w →
        ¬ ((176 ≤ a ∧ a < 180) ∨ a = 188 ∨ (B11 ≤ a ∧ a < B11 + K)) →
        Holds m a v → Holds m₁ a v := fun a v fa na hv ↦ (f.read fa na).trans hv
    have r183 := rd 183 B10 (by omega) (by omega) c183
    have r190 := rd 190 B12 (by omega) (by omega) c190
    have r191 := rd 191 B11 (by omega) (by omega) c191
    have ri := rd _ _ (by omega) (by omega) (hidx _ pk)
    have rv := rd _ _ (by omega) (by omega) (hval _ il)
    unfold bfBodyA74
    mstep order74AddCells_spec r183 hp
    mstep derefWordCell_spec (p := B10 + (K - (r + 1))) (by cell_read) (by vr_read ri)
    mstep order74AddCells_spec (by vr_read r190) (by cell_read)
    mstep derefWordCell_spec (p := B12 + idx (K - (r + 1))) (by cell_read) (by vr_read rv)
    mstep order74AddCells_spec (by vr_read r191) (by vr_read hp)
    mstep storeWordDeref_spec (p := B11 + (K - (r + 1))) (by cell_read) (by cell_read)
    mstep addConstCell_spec (by vr_read hp)
    mlast subConstCell_spec (by vr_read hcnt)
    refine ⟨⟨by omega, by vr_val, by vr_val, ?_, ?_⟩, by omega⟩
    · intro p hp'
      by_cases h : p = K - (r + 1)
      · subst h
        vr_read
      · have := done p (by omega)
        vr_read this
    · vr_frame
  · exact ⟨le_rfl, c188, by rw [Nat.sub_self]; exact c176, fun p hp ↦ by omega, FrameOn.refl _ _⟩
  · rintro k m' ⟨⟨-, -, -, done, f⟩, hk⟩
    exact ⟨fun p hp ↦ done p (by omega), f, by omega⟩

public theorem bfLoopB74_spec {K B8 B11 B12 E Δ A : ℕ} {ep sz : ℕ → ℕ}
    (ctl : 256 ≤ B8) (lay1 : B8 + K ≤ B11) (lay2 : B11 + K ≤ B12) (fit : B12 + K < 2 ^ w)
    (epLt : ∀ p, p < K → ep p + Δ < 2 ^ w) (szLt : ∀ p, p < K → sz p < 2 ^ w)
    (ALt : A < 2 ^ w) (ELt : E < 2 ^ w)
    (hep : ∀ p, p < K → Holds m (B11 + p) (ep p)) (hsz : ∀ p, p < K → Holds m (B8 + p) (sz p))
    (c188 : Holds m 188 K) (c176 : Holds m 176 0) (c184 : Holds m 184 B8)
    (c185 : Holds m 185 A) (c186 : Holds m 186 0) (c189 : Holds m 189 E)
    (c190 : Holds m 190 B12) (c191 : Holds m 191 B11) (c196 : Holds m 196 Δ) :
    MemSpec (whileCell 188 bfBodyB74) m fun k m' ↦
      (∀ p, p < K → Holds m' (B12 + p)
        ((if A ≤ sz p then 1 else 0) + 2 * (if E < ep p + Δ then 1 else 0))) ∧
      Holds m' 186 (∑ q ∈ Finset.range K,
        (if A ≤ sz q then 1 else 0) * (if E < ep q + Δ then 1 else 0)) ∧
      FrameOn (fun a ↦ (176 ≤ a ∧ a < 180) ∨ (186 ≤ a ∧ a < 189) ∨ (B12 ≤ a ∧ a < B12 + K))
        m m' ∧
      k ≤ 107 * K + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 103)
    (fun r m' ↦ r ≤ K ∧ Holds m' 188 r ∧ Holds m' 176 (K - r) ∧
      (∀ p, p < K - r → Holds m' (B12 + p)
        ((if A ≤ sz p then 1 else 0) + 2 * (if E < ep p + Δ then 1 else 0))) ∧
      Holds m' 186 (∑ q ∈ Finset.range (K - r),
        (if A ≤ sz q then 1 else 0) * (if E < ep q + Δ then 1 else 0)) ∧
      FrameOn (fun a ↦ (176 ≤ a ∧ a < 180) ∨ (186 ≤ a ∧ a < 189) ∨ (B12 ≤ a ∧ a < B12 + K))
        m m')
    (by omega) ?_ ?_ (N := K) ?_) ?_
  · rintro r m' ⟨hle, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro r m₁ ⟨hle, hcnt, hp, done, acc, f⟩
    have pk : K - (r + 1) < K := by omega
    have eL := epLt _ pk
    have sL := szLt _ pk
    have rd : ∀ a v, a < 2 ^ w →
        ¬ ((176 ≤ a ∧ a < 180) ∨ (186 ≤ a ∧ a < 189) ∨ (B12 ≤ a ∧ a < B12 + K)) →
        Holds m a v → Holds m₁ a v := fun a v fa na hv ↦ (f.read fa na).trans hv
    have r184 := rd 184 B8 (by omega) (by omega) c184
    have r185 := rd 185 A (by omega) (by omega) c185
    have r189 := rd 189 E (by omega) (by omega) c189
    have r190 := rd 190 B12 (by omega) (by omega) c190
    have r191 := rd 191 B11 (by omega) (by omega) c191
    have r196 := rd 196 Δ (by omega) (by omega) c196
    have re := rd _ _ (by omega) (by omega) (hep _ pk)
    have rs := rd _ _ (by omega) (by omega) (hsz _ pk)
    unfold bfBodyB74
    mstep order74AddCells_spec r191 hp
    mstep derefWordCell_spec (p := B11 + (K - (r + 1))) (by cell_read) (by vr_read re)
    mstep order74AddCells_spec (by vr_read r184) (by vr_read hp)
    mstep derefWordCell_spec (p := B8 + (K - (r + 1))) (by cell_read) (by vr_read rs)
    mstep dict74LeCells_spec (a := A) (b := sz (K - (r + 1)))
      (e := if A ≤ sz (K - (r + 1)) then 1 else 0) (by vr_read r185) (by vr_read) ALt sL rfl
    mstep order74AddCells_spec (by vr_read) (by vr_read r196)
    mstep dict74LtCells_spec (a := E) (b := ep (K - (r + 1)) + Δ)
      (e := if E < ep (K - (r + 1)) + Δ then 1 else 0) (by vr_read r189) (by vr_read) ELt eL rfl
    mstep order74MulCells_spec (by cell_read) (by cell_read)
    mstep order74AddCells_spec (by vr_read acc) (by cell_read)
    mstep order74AddCells_spec (by cell_read) (by cell_read)
    mstep order74AddCells_spec (by cell_read) (by cell_read)
    mstep order74AddCells_spec (by vr_read r190) (by vr_read hp)
    mstep storeWordDeref_spec (p := B12 + (K - (r + 1))) (by cell_read) (by cell_read)
    mstep addConstCell_spec (by vr_read hp)
    mlast subConstCell_spec (by vr_read hcnt)
    refine ⟨⟨by omega, by vr_val, by vr_val, ?_, ?_, ?_⟩, by omega⟩
    · intro p hp'
      by_cases h : p = K - (r + 1)
      · subst h
        vr_val
      · have := done p (by omega)
        vr_read this
    · rw [show K - r = K - (r + 1) + 1 by omega, Finset.sum_range_succ]
      vr_val
    · vr_frame
  · refine ⟨le_rfl, c188, by rw [Nat.sub_self]; exact c176, fun p hp ↦ by omega, ?_,
      FrameOn.refl _ _⟩
    rw [Nat.sub_self, Finset.sum_range_zero]
    exact c186
  · rintro k m' ⟨⟨-, -, -, done, acc, f⟩, hk⟩
    rw [Nat.sub_zero] at acc
    exact ⟨fun p hp ↦ done p (by omega), acc, f, by omega⟩

public theorem bfFinish74_spec {S n K N E Δ : ℕ} {idx val sz : ℕ → ℕ}
    (hS : 256 ≤ S) (hK : K ≤ n) (hE : E ≤ n) (hΔ : Δ ≤ n)
    (fit : S + 16 + 13 * (n + 1) + n * n + 4 * n < 2 ^ w)
    (idxLt : ∀ p, p < K → idx p < N) (hN : N ≤ n) (valLe : ∀ j, j < N → val j ≤ n)
    (szLe : ∀ p, p < K → sz p ≤ n)
    (hidx : ∀ p, p < K → Holds m (S + 16 + 10 * (n + 1) + p) (idx p))
    (hval : ∀ j, j < N → Holds m (S + 16 + 12 * (n + 1) + j) (val j))
    (hsz : ∀ p, p < K → Holds m (S + 16 + 8 * (n + 1) + p) (sz p))
    (c204 : Holds m 204 K) (c193 : Holds m 193 n) (c189 : Holds m 189 E)
    (c190 : Holds m 190 (S + 16 + 12 * (n + 1))) (c196 : Holds m 196 Δ) :
    MemSpec bfFinish74 m fun k m' ↦
      (∀ p, p < K → Holds m' (S + 16 + 11 * (n + 1) + p) (val (idx p))) ∧
      (∀ p, p < K → Holds m' (S + 16 + 12 * (n + 1) + p)
        ((if Δ * Δ ≤ sz p then 1 else 0) + 2 * (if E < val (idx p) + Δ then 1 else 0))) ∧
      Holds m' 201 E ∧ Holds m' 202 (E - 4 * Δ) ∧ Holds m' 203 (windowRounds E Δ) ∧
      Holds m' 207 (∑ q ∈ Finset.range K,
        (if Δ * Δ ≤ sz q then 1 else 0) * (if E < val (idx q) + Δ then 1 else 0)) ∧
      FrameOn (fun a ↦ (176 ≤ a ∧ a < 192) ∨ a = 201 ∨ a = 202 ∨ a = 203 ∨ a = 207 ∨
        (S + 16 + 11 * (n + 1) ≤ a ∧ a < S + 16 + 13 * (n + 1))) m m' ∧
      k ≤ 310 * (n + 1) := by
  have ΔΔ : Δ * Δ ≤ n * n := Nat.mul_le_mul hΔ hΔ
  unfold bfFinish74
  refine MemSpec.bind (bfSetupA74_spec (by omega) (by omega) c204 c193 c190 (by omega)) ?_
  rintro k₁ m₁ ⟨a188, a176, a191, a183, f₁, rfl⟩
  rw [show S + 16 + 12 * (n + 1) - (n + 1) = S + 16 + 11 * (n + 1) by omega] at a191
  rw [show S + 16 + 12 * (n + 1) - 2 * (n + 1) = S + 16 + 10 * (n + 1) by omega] at a183
  have rd₁ : ∀ a v, a < 2 ^ w → ¬ (a = 176 ∨ a = 182 ∨ a = 183 ∨ a = 188 ∨ a = 191) →
      Holds m a v → Holds m₁ a v :=
    fun a v fa na hv ↦ (f₁.read fa na).trans hv
  refine MemSpec.bind (bfLoopA74_spec (K := K) (N := N) (idx := idx) (val := val)
    (by omega) (by omega) (by omega) (by omega) idxLt
    (fun p hp ↦ rd₁ _ _ (by omega) (by omega) (hidx p hp))
    (fun j hj ↦ rd₁ _ _ (by omega) (by omega) (hval j hj))
    a188 a176 a183 (rd₁ _ _ (by omega) (by omega) c190) a191) ?_
  rintro k₂ m₂ ⟨pe, f₂, c₂⟩
  have rd₂ : ∀ a v, a < 2 ^ w → ¬ ((176 ≤ a ∧ a < 184) ∨ a = 188 ∨ a = 191) →
      ¬ (S + 16 + 11 * (n + 1) ≤ a ∧ a < S + 16 + 11 * (n + 1) + K) → Holds m a v →
      Holds m₂ a v :=
    fun a v fa na nb hv ↦ (f₂.read fa (by omega)).trans (rd₁ a v fa (by omega) hv)
  refine MemSpec.bind (bfSetupB74_spec (K := K) (n := n) (Δ := Δ) (by omega) (by omega)
    (rd₂ _ _ (by omega) (by omega) (by omega) c204)
    (rd₂ _ _ (by omega) (by omega) (by omega) c193)
    ((f₂.read (by omega) (by omega)).trans a183)
    (rd₂ _ _ (by omega) (by omega) (by omega) c196) (by omega)) ?_
  rintro k₃ m₃ ⟨b188, b176, b184, b185, b186, f₃, rfl⟩
  rw [show S + 16 + 10 * (n + 1) - 2 * (n + 1) = S + 16 + 8 * (n + 1) by omega] at b184
  have rd₃ : ∀ a v, a < 2 ^ w → ¬ (a = 176 ∨ a = 182 ∨ (184 ≤ a ∧ a < 187) ∨ a = 188) →
      Holds m₂ a v → Holds m₃ a v :=
    fun a v fa na hv ↦ (f₃.read fa na).trans hv
  refine MemSpec.bind (bfLoopB74_spec (K := K) (E := E) (Δ := Δ) (A := Δ * Δ)
    (ep := fun p ↦ val (idx p)) (sz := sz)
    (by omega) (by omega) (by omega) (by omega)
    (fun p hp ↦ by have := valLe _ (idxLt p hp); omega)
    (fun p hp ↦ by have := szLe p hp; omega) (by omega) (by omega)
    (fun p hp ↦ rd₃ _ _ (by omega) (by omega) (pe p hp))
    (fun p hp ↦ rd₃ _ _ (by omega) (by omega)
      (rd₂ _ _ (by omega) (by omega) (by omega) (hsz p hp)))
    b188 b176 b184 b185 b186
    (rd₃ _ _ (by omega) (by omega) (rd₂ _ _ (by omega) (by omega) (by omega) c189))
    (rd₃ _ _ (by omega) (by omega) (rd₂ _ _ (by omega) (by omega) (by omega) c190))
    (rd₃ _ _ (by omega) (by omega) ((f₂.read (by omega) (by omega)).trans a191))
    (rd₃ _ _ (by omega) (by omega) (rd₂ _ _ (by omega) (by omega) (by omega) c196))) ?_
  rintro k₄ m₄ ⟨pf, cnt, f₄, c₄⟩
  have rd₄ : ∀ a v, a < 2 ^ w → ¬ ((176 ≤ a ∧ a < 180) ∨ (186 ≤ a ∧ a < 189) ∨
      (S + 16 + 12 * (n + 1) ≤ a ∧ a < S + 16 + 12 * (n + 1) + K)) → Holds m₃ a v →
      Holds m₄ a v := fun a v fa na hv ↦ (f₄.read fa na).trans hv
  refine MemSpec.mono (bfDir74_spec (E := E) (Δ := Δ) (by omega)
    (rd₄ _ _ (by omega) (by omega)
      (rd₃ _ _ (by omega) (by omega) (rd₂ _ _ (by omega) (by omega) (by omega) c189)))
    (rd₄ _ _ (by omega) (by omega)
      (rd₃ _ _ (by omega) (by omega) (rd₂ _ _ (by omega) (by omega) (by omega) c196)))
    cnt) ?_
  rintro k₅ m₅ ⟨d201, d202, d203, d207, f₅, rfl⟩
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, d201, d202, d203, d207, ?_, by omega⟩
  · have := pe p hp
    rw [Holds, f₅.read (by omega) (by omega), f₄.read (by omega) (by omega),
      f₃.read (by omega) (by omega)]
    exact this
  · have := pf p hp
    rw [Holds, f₅.read (by omega) (by omega)]
    exact this
  · exact (f₁.mono fun a h ↦ by omega).trans ((f₂.mono fun a h ↦ by omega).trans
      ((f₃.mono fun a h ↦ by omega).trans ((f₄.mono fun a h ↦ by omega).trans
        (f₅.mono fun a h ↦ by omega))))

end Blocks

@[expose] public def RowsAt74 {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (m : Mem (wordWidth 96 n)) (i : Fin L.B) : Prop :=
  (∀ t : Fin n, Holds m (regionBase n .staticData + stD n + (i : ℕ) * n + t)
    (ctx.graph.dist (L.bdAt i) t)) ∧
  (∃ ord : List ℕ,
    IsStableOrder (fun t ↦ if h : t < n then ctx.graph.dist (L.bdAt i) ⟨t, h⟩ else 0) n ord ∧
    ∀ q (h : q < ord.length),
      Holds m (regionBase n .staticData + stL n + (i : ℕ) * n + q) ord[q]) ∧
  (∀ r, r ≤ n → Holds m (regionBase n .staticData + stO n + (i : ℕ) * (n + 1) + r)
    (Finset.univ.filter fun t ↦ ctx.graph.dist (L.bdAt i) t < r).card)

public theorem RowsAt74.of_frame {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {W : ℕ → Prop} {m m' : Mem (wordWidth 96 n)} {i : Fin L.B}
    (h : RowsAt74 ctx L m i) (f : FrameOn W m m') (hi : (i : ℕ) < n)
    (off : (∀ t, t < n → ¬ W (regionBase n .staticData + stD n + (i : ℕ) * n + t)) ∧
      (∀ q, q < n → ¬ W (regionBase n .staticData + stL n + (i : ℕ) * n + q)) ∧
      (∀ r, r ≤ n → ¬ W (regionBase n .staticData + stO n + (i : ℕ) * (n + 1) + r))) :
    RowsAt74 ctx L m' i := by
  obtain ⟨o1, o2, o3⟩ := off
  obtain ⟨d, ⟨ord, so, cells⟩, l⟩ := h
  have fits := static74_fits n
  refine ⟨fun t ↦ ?_, ⟨ord, so, fun q hq ↦ ?_⟩, fun r hr ↦ ?_⟩
  · have := static74_cell_lt (stD_cell_lt hi t.isLt)
    rw [Holds, f.read (by omega) (o1 t t.isLt)]
    exact d t
  · have hq' : q < n := so.length ▸ hq
    have := static74_cell_lt (stL_cell_lt hi hq')
    rw [Holds, f.read (by omega) (o2 q hq')]
    exact cells q hq
  · have := static74_cell_lt (stO_cell_lt hi hr)
    rw [Holds, f.read (by omega) (o3 r hr)]
    exact l r hr

@[expose] public def BdFinal74Frame (n : ℕ) (a : ℕ) : Prop :=
  a < 128 ∨ (176 ≤ a ∧ a < 192) ∨ a = 201 ∨ a = 202 ∨ a = 203 ∨ a = 207 ∨
    (256 ≤ a ∧ a < seg n) ∨
    (regionBase n .staticData + stVec n 11 ≤ a ∧ a < regionBase n .staticData + stVec n 13) ∨
    (regionBase n .staticData + stD n ≤ a ∧ a < regionBase n .staticData + static74Cells n) ∨
    (regionBase n .bfsWork ≤ a ∧ a < regionBase n .bfsWork + seg n)

public theorem finExt_lt74 {N : ℕ} (f : Fin N → ℕ) {p : ℕ} (hp : p < N) :
    finExt f p = f ⟨p, hp⟩ := by
  unfold finExt
  simp [hp]

public theorem Ldd74StaticAt.of_frame74 {n : ℕ} {L : StaticData74 n} {W : ℕ → Prop}
    {m m' : Mem (wordWidth 96 n)} (h : Ldd74StaticAt m L) (f : FrameOn W m m')
    (cN : L.count ≤ n) (bN : L.B ≤ n) (gN : L.G ≤ n)
    (dirOff : ∀ a, 204 ≤ a → a < 207 → ¬ W a)
    (vecOff : ∀ k i, (1 ≤ k ∧ k < 11) ∨ (13 ≤ k ∧ k < 19) → i ≤ n →
      ¬ W (regionBase n .staticData + stVec n k + i)) :
    Ldd74StaticAt m' L := by
  have fits := static74_fits n
  have vec : ∀ k i v, (1 ≤ k ∧ k < 11) ∨ (13 ≤ k ∧ k < 19) → i ≤ n →
      Holds m (regionBase n .staticData + stVec n k + i) v →
      Holds m' (regionBase n .staticData + stVec n k + i) v := fun k i v hk hi hv ↦ by
    have := static74_cell_lt (stVec_lt (n := n) (k := k) (by omega) hi)
    rw [Holds, f.read (by omega) (vecOff k i hk hi)]
    exact hv
  have dr : ∀ a v, 204 ≤ a → a < 207 → Holds m a v → Holds m' a v := fun a v h1 h2 hv ↦ by
    have := low_le_seg n
    have := seg_lt n
    rw [Holds, f.read (by omega) (dirOff a h1 h2)]
    exact hv
  exact ⟨fun v ↦ vec 1 v _ (by omega) v.isLt.le (h.pieceOf v),
    fun v ↦ vec 2 v _ (by omega) v.isLt.le (h.bdIdx v),
    fun v ↦ vec 3 v _ (by omega) v.isLt.le (h.member v),
    fun v ↦ vec 4 v _ (by omega) v.isLt.le (h.memberPos v),
    fun v ↦ vec 5 v _ (by omega) v.isLt.le (h.grpOf v),
    fun i ↦ vec 6 i _ (by omega) (i.isLt.trans_le bN).le (h.bdList i),
    fun p ↦ vec 7 p _ (by omega) (p.isLt.trans_le cN).le (h.pStart p),
    fun p ↦ vec 8 p _ (by omega) (p.isLt.trans_le cN).le (h.pSize p),
    fun p ↦ vec 9 p _ (by omega) (p.isLt.trans_le cN).le (h.pRep p),
    fun p ↦ vec 10 p _ (by omega) (p.isLt.trans_le cN).le (h.pRepIdx p),
    fun p ↦ vec 13 p _ (by omega) (p.isLt.trans_le cN).le (h.pBdStart p),
    fun p ↦ vec 14 p _ (by omega) (p.isLt.trans_le cN).le (h.pBdCount p),
    fun p ↦ vec 15 p _ (by omega) (p.isLt.trans_le cN).le (h.pGrpStart p),
    fun p ↦ vec 16 p _ (by omega) (p.isLt.trans_le cN).le (h.pGrpCount p),
    fun g ↦ vec 17 g _ (by omega) (g.isLt.trans_le gN).le (h.grpStart g),
    fun g ↦ vec 18 g _ (by omega) (g.isLt.trans_le gN).le (h.grpSize g),
    dr _ _ (by decide) (by decide) h.pieces, dr _ _ (by decide) (by decide) h.bdCount,
    dr _ _ (by decide) (by decide) h.groups⟩

public theorem bdFinal74Frame_not_vec {n k i : ℕ} (hk : k < 11 ∨ (13 ≤ k ∧ k < 44))
    (hi : i ≤ n) : ¬ BdFinal74Frame n (regionBase n .staticData + stVec n k + i) := by
  obtain ⟨-, -, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have cap := static74_cell_lt (stVec_lt (n := n) (k := k) (by omega) hi)
  have h11 : stVec n 11 = 16 + 11 * (n + 1) := rfl
  have h13 : stVec n 13 = 16 + 13 * (n + 1) := rfl
  have hD : stD n = 16 + 44 * (n + 1) := rfl
  have hk' : stVec n k = 16 + k * (n + 1) := rfl
  unfold BdFinal74Frame
  rcases hk with hk | ⟨h1, h2⟩
  · have : k * (n + 1) ≤ 10 * (n + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  · have : 13 * (n + 1) ≤ k * (n + 1) := Nat.mul_le_mul_right _ h1
    have : k * (n + 1) ≤ 43 * (n + 1) := Nat.mul_le_mul_right _ (by omega)
    omega

@[expose] public def BdLoop74Inv {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (m : Mem (wordWidth 96 n)) (r : ℕ) (m₁ : Mem (wordWidth 96 n)) : Prop :=
  r ≤ L.B ∧ Holds m₁ 188 r ∧ Holds m₁ 176 (L.B - r) ∧
  Holds m₁ 189 (bdMax74 ctx.graph L (L.B - r)) ∧
  Holds m₁ 190 (regionBase n .staticData + stVec n 12) ∧
  (∀ j, j < L.B - r →
    Holds m₁ (regionBase n .staticData + stVec n 12 + j) (bdEcc74 ctx.graph L j)) ∧
  (∀ i : Fin L.B, (i : ℕ) < L.B - r → RowsAt74 ctx L m₁ i) ∧
  BfsReady74 ctx.point m₁ ∧ FrameOn (BdFinal74Frame n) m m₁

public theorem bfLoopStep74 {bfs : Stmt} {T : ℕ → ℕ} (hcore : BfsCore74 bfs T)
    {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n} {m m₁ : Mem (wordWidth 96 n)}
    {r : ℕ} (dir : Dir74 m n ctx.Δ) (input : InputAt m (regionBase n .input) ctx.point)
    (valid : L.Valid ctx.point ctx.Δ) (lddAt : Ldd74StaticAt m L)
    (inv : BdLoop74Inv ctx L m (r + 1) m₁) :
    MemSpec (.seq (bdRow74 bfs) bfTail74) m₁ fun k m₂ ↦
      BdLoop74Inv ctx L m r m₂ ∧ k ≤ T n + 360 * (n + 1) + 61 := by
  obtain ⟨hle, c188, c176, c189, c190, scr, rows, rdy, f⟩ := inv
  obtain ⟨i, hi⟩ : ∃ i, L.B - (r + 1) = i := ⟨_, rfl⟩
  rw [hi] at c176 c189 scr rows
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have fits := static74_fits n
  have q := quadratic_le_seg n
  have two : 100 * (n + 1) ≤ seg n := by nlinarith
  have cap := static74Cells_le_seg n
  have bN := valid.B_le
  have conn : ctx.graph.Connected := valid.connected
  have e6 : stVec n 6 = 16 + 6 * (n + 1) := rfl
  have e11 : stVec n 11 = 16 + 11 * (n + 1) := rfl
  have e12 : stVec n 12 = 16 + 12 * (n + 1) := rfl
  have e13 : stVec n 13 = 16 + 13 * (n + 1) := rfl
  have eD : stD n = 16 + 44 * (n + 1) := rfl
  have eL : stL n = stD n + n * n := rfl
  have eO : stO n = stL n + n * n := rfl
  have eC : static74Cells n = stO n + n * (n + 1) := rfl
  have hiB : i < L.B := by omega
  have hin : i < n := by omega
  have a1 : (i + 1) * n ≤ n * n := Nat.mul_le_mul_right _ hin
  have a3 : (i + 1) * (n + 1) ≤ n * (n + 1) := Nat.mul_le_mul_right _ hin
  rw [Nat.add_mul, Nat.one_mul] at a1 a3
  have pv : bfsPrivate74 n = regionBase n .bfsWork + 16 + 2 * (n + 1) := rfl
  have dir₁ : Dir74 m₁ n ctx.Δ :=
    tbDir74_of_frame dir f (by omega) fun a h ↦ by unfold BdFinal74Frame; omega
  have input₁ : InputAt m₁ (regionBase n .input) ctx.point :=
    input.of_frame f (by omega) fun a h1 h2 ↦ by unfold BdFinal74Frame; omega
  have bCell : Holds m₁ (regionBase n .staticData + stVec n 6 + i) (L.bdAt ⟨i, hiB⟩) := by
    rw [Holds, f.read (by omega) (by unfold BdFinal74Frame; omega)]
    exact lddAt.bdList ⟨i, hiB⟩
  refine MemSpec.bind (bdRow74_core_spec hcore (L.bdAt ⟨i, hiB⟩) dir₁ input₁ rdy conn hin c176
    bCell) ?_
  rintro k₁ m₂ ⟨⟨dist₂, ord₂, lay₂, ecc₂, i₂, f₂⟩, rdy₂, ck₁⟩
  have nl : ∀ a v, 188 ≤ a → a < 256 → Holds m₁ a v → Holds m₂ a v := fun a v h1 h2 hv ↦
    (f₂.read (by omega) (bdRowFrame74_not_low (Or.inr ⟨h1, h2⟩))).trans hv
  have eLe := ecc_le74 conn (L.bdAt ⟨i, hiB⟩)
  have mLe := bdMax74_le L conn i
  refine MemSpec.mono (bfTail74_spec (i := i) (r := r)
    (Pb := regionBase n .staticData + stVec n 12) (by omega) (by omega) (by omega) (by omega)
    i₂ (nl _ _ (by omega) (by omega) c188) (nl _ _ (by omega) (by omega) c189)
    (nl _ _ (by omega) (by omega) c190) ecc₂) ?_
  rintro k₂ m₃ ⟨t176, t188, t189, t190, tPb, f₃, ck₂⟩
  have hB1 : i + 1 = L.B - r := by omega
  refine ⟨⟨by omega, t188, hB1 ▸ t176, ?_, t190, ?_, ?_, ?_, ?_⟩, by omega⟩
  · rw [← hB1, bdMax74_succ, bdEcc74_of_lt _ _ hiB]
    exact t189
  · intro j hj
    by_cases hji : j = i
    · subst hji
      rw [bdEcc74_of_lt _ _ hiB]
      exact tPb
    · have old := scr j (by omega)
      rw [Holds, f₃.read (by omega) (by omega),
        f₂.read (by omega) (bdRowFrame74_not_vec (by omega) (by omega))]
      exact old
  · intro i' hi'
    have hi'n : (i' : ℕ) < n := i'.isLt.trans_le bN
    have b1 : ((i' : ℕ) + 1) * n ≤ n * n := Nat.mul_le_mul_right _ hi'n
    have b3 : ((i' : ℕ) + 1) * (n + 1) ≤ n * (n + 1) := Nat.mul_le_mul_right _ hi'n
    rw [Nat.add_mul, Nat.one_mul] at b1 b3
    have off3 : (∀ t, t < n → ¬ ((176 ≤ regionBase n .staticData + stD n + (i' : ℕ) * n + t ∧
          regionBase n .staticData + stD n + (i' : ℕ) * n + t < 182) ∨
          regionBase n .staticData + stD n + (i' : ℕ) * n + t = 188 ∨
          regionBase n .staticData + stD n + (i' : ℕ) * n + t = 189 ∨
          regionBase n .staticData + stD n + (i' : ℕ) * n + t =
            regionBase n .staticData + stVec n 12 + i)) ∧
        (∀ q, q < n → ¬ ((176 ≤ regionBase n .staticData + stL n + (i' : ℕ) * n + q ∧
          regionBase n .staticData + stL n + (i' : ℕ) * n + q < 182) ∨
          regionBase n .staticData + stL n + (i' : ℕ) * n + q = 188 ∨
          regionBase n .staticData + stL n + (i' : ℕ) * n + q = 189 ∨
          regionBase n .staticData + stL n + (i' : ℕ) * n + q =
            regionBase n .staticData + stVec n 12 + i)) ∧
        (∀ r, r ≤ n → ¬ ((176 ≤ regionBase n .staticData + stO n + (i' : ℕ) * (n + 1) + r ∧
          regionBase n .staticData + stO n + (i' : ℕ) * (n + 1) + r < 182) ∨
          regionBase n .staticData + stO n + (i' : ℕ) * (n + 1) + r = 188 ∨
          regionBase n .staticData + stO n + (i' : ℕ) * (n + 1) + r = 189 ∨
          regionBase n .staticData + stO n + (i' : ℕ) * (n + 1) + r =
            regionBase n .staticData + stVec n 12 + i)) :=
      ⟨fun t _ ↦ by omega, fun q _ ↦ by omega, fun r _ ↦ by omega⟩
    by_cases hii : (i' : ℕ) = i
    · have e : i' = ⟨i, hiB⟩ := Fin.ext hii
      subst e
      exact RowsAt74.of_frame (W := fun a ↦ (176 ≤ a ∧ a < 182) ∨ a = 188 ∨ a = 189 ∨
        a = regionBase n .staticData + stVec n 12 + i) ⟨dist₂, ord₂, lay₂⟩ f₃ hin off3
    · have nr := bdRowFrame74_not_rows hin hi'n hii
      exact (RowsAt74.of_frame (rows i' (by omega)) f₂ hi'n nr).of_frame f₃ hi'n off3
  · exact BfsReady74.of_frameOn rdy₂ f₃ fun a h1 h2 ↦ by omega
  · refine f.trans ((f₂.mono fun a h ↦ ?_).trans (f₃.mono fun a h ↦ ?_))
    · unfold BdRowFrame74 at h
      unfold BdFinal74Frame
      omega
    · unfold BdFinal74Frame
      omega

public theorem bfLoopPhase74_spec {bfs : Stmt} {T : ℕ → ℕ} (hcore : BfsCore74 bfs T)
    {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n} {m : Mem (wordWidth 96 n)}
    (dir : Dir74 m n ctx.Δ) (input : InputAt m (regionBase n .input) ctx.point)
    (ready : BfsReady74 ctx.point m) (valid : L.Valid ctx.point ctx.Δ)
    (lddAt : Ldd74StaticAt m L) :
    MemSpec (.seq bfInit74 (bfLoop74 bfs)) m fun k m₁ ↦
      BdLoop74Inv ctx L m 0 m₁ ∧ k ≤ L.B * (T n + 360 * (n + 1)) + 65 * L.B + 42 := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have fits := static74_fits n
  have pv : bfsPrivate74 n = regionBase n .bfsWork + 16 + 2 * (n + 1) := rfl
  obtain ⟨dN, -, -, -, dB⟩ := id dir
  have dS : Holds m 227 (regionBase n .staticData) := dB .staticData
  refine MemSpec.bind (bfInit74_spec (B := L.B) (n := n) (S := regionBase n .staticData)
    (by omega) lddAt.bdCount dN dS) ?_
  rintro k₀ m₀ ⟨i0, e0, b0, p0, f0, rfl⟩
  unfold bfLoop74
  refine MemSpec.mono (MemSpec.countdown_const (c := T n + 360 * (n + 1) + 61)
    (BdLoop74Inv ctx L m) (by omega) ?_ ?_ (N := L.B) ?_) ?_
  · rintro r m' ⟨hle, hc, -⟩
    exact ⟨by have := valid.B_le; omega, hc⟩
  · intro r m' inv
    exact bfLoopStep74 hcore dir input valid lddAt inv
  · refine ⟨le_rfl, b0, by rw [Nat.sub_self]; exact i0,
      by rw [Nat.sub_self, bdMax74_zero]; exact e0, ?_, fun j hj ↦ by omega,
      fun i hi ↦ by omega, BfsReady74.of_frameOn ready f0 fun a h1 h2 ↦ by omega,
      f0.mono fun a h ↦ by unfold BdFinal74Frame; omega⟩
    have e : regionBase n .staticData + stVec n 12 = regionBase n .staticData + 16 + 12 * (n + 1) :=
      by unfold stVec; ring
    rw [e]
    exact p0
  · rintro k m' ⟨inv, hk⟩
    refine ⟨inv, ?_⟩
    have : (T n + 360 * (n + 1) + 61 + 4) * L.B = L.B * (T n + 360 * (n + 1)) + 65 * L.B := by
      ring
    omega

public structure BdFinal74Post {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (m m' : Mem (wordWidth 96 n)) : Prop where
  rows : ∀ i : Fin L.B, RowsAt74 ctx L m' i
  pEcc : ∀ p : Fin L.count,
    Holds m' (regionBase n .staticData + stVec n 11 + p) (L.eP ctx.graph p)
  pFlags : ∀ p : Fin L.count,
    Holds m' (regionBase n .staticData + stVec n 12 + p) (L.pieceFlags ctx p)
  E : Holds m' dir74E (L.E ctx.graph)
  r0 : Holds m' dir74R0 (L.E ctx.graph - 4 * ctx.Δ)
  rounds : Holds m' dir74Rounds (windowRounds (L.E ctx.graph) ctx.Δ)
  large : Holds m' dir74Large (L.largeCount ctx.graph ctx.Δ)
  ldd : Ldd74StaticAt m' L
  ready : BfsReady74 ctx.point m'
  dir : Dir74 m' n ctx.Δ
  input : InputAt m' (regionBase n .input) ctx.point
  frame : FrameOn (BdFinal74Frame n) m m'

public theorem rep_scratch74 {n : ℕ} {G : SimpleGraph (Fin n)} {L : StaticData74 n}
    {point : Fin n → ℝ × ℝ} {Δ : ℕ} (valid : L.Valid point Δ) (p : Fin L.count) :
    L.bdIndexSucc (L.rep p) - 1 < L.B ∧ bdEcc74 G L (L.bdIndexSucc (L.rep p) - 1) = L.eP G p := by
  obtain ⟨i, hi, at_i⟩ := valid.rep_index p
  rw [hi, Nat.add_sub_cancel]
  refine ⟨i.isLt, ?_⟩
  rw [bdEcc74_of_lt G L i.isLt]
  unfold StaticData74.eP
  rw [← at_i]

public theorem bdFinal74_spec {bfs : Stmt} {T : ℕ → ℕ} (hcore : BfsCore74 bfs T)
    {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n} {m : Mem (wordWidth 96 n)}
    (dir : Dir74 m n ctx.Δ) (input : InputAt m (regionBase n .input) ctx.point)
    (ready : BfsReady74 ctx.point m) (valid : L.Valid ctx.point ctx.Δ)
    (lddAt : Ldd74StaticAt m L) (hΔn : ctx.Δ ≤ n) :
    MemSpec (bdFinal74 bfs) m fun k m' ↦
      BdFinal74Post ctx L m m' ∧ k ≤ L.B * (T n + 360 * (n + 1)) + 400 * (n + 1) := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have fits := static74_fits n
  have q := quadratic_le_seg n
  have two : n * n + 100 * (n + 1) ≤ seg n := by nlinarith
  have cap := static74Cells_le_seg n
  have bN := valid.B_le
  have cN := valid.count_le
  have gN := valid.G_le
  have conn : ctx.graph.Connected := valid.connected
  have e8 : stVec n 8 = 16 + 8 * (n + 1) := rfl
  have e10 : stVec n 10 = 16 + 10 * (n + 1) := rfl
  have e11 : stVec n 11 = 16 + 11 * (n + 1) := rfl
  have e12 : stVec n 12 = 16 + 12 * (n + 1) := rfl
  have e13 : stVec n 13 = 16 + 13 * (n + 1) := rfl
  have eD : stD n = 16 + 44 * (n + 1) := rfl
  have eL : stL n = stD n + n * n := rfl
  have eO : stO n = stL n + n * n := rfl
  have eC : static74Cells n = stO n + n * (n + 1) := rfl
  have pv : bfsPrivate74 n = regionBase n .bfsWork + 16 + 2 * (n + 1) := rfl
  have ELe : L.E ctx.graph ≤ n := bdMax74_B ctx.graph L ▸ bdMax74_le L conn L.B
  obtain ⟨dN, -, -, dD, -⟩ := id dir
  unfold bdFinal74
  refine MemSpec.bind (bfLoopPhase74_spec hcore dir input ready valid lddAt) ?_
  rintro k₁ m₁ ⟨⟨-, -, -, c189, c190, scr, rows, rdy, f⟩, ck₁⟩
  simp only [Nat.sub_zero] at c189 scr rows
  rw [bdMax74_B] at c189
  have rdm : ∀ a v, a < 2 ^ wordWidth 96 n → ¬ BdFinal74Frame n a → Holds m a v →
      Holds m₁ a v := fun a v fa na hv ↦ (f.read fa na).trans hv
  have hidx : ∀ p, p < L.count → Holds m₁ (regionBase n .staticData + 16 + 10 * (n + 1) + p)
      (finExt (fun p : Fin L.count ↦ L.bdIndexSucc (L.rep p) - 1) p) := by
    intro p hp
    have h := lddAt.pRepIdx ⟨p, hp⟩
    rw [tb_addr] at h
    refine rdm _ _ (by omega) (by unfold BdFinal74Frame; omega) ?_
    rw [finExt_lt74 _ hp]
    exact h
  have hsz : ∀ p, p < L.count → Holds m₁ (regionBase n .staticData + 16 + 8 * (n + 1) + p)
      (finExt (fun p : Fin L.count ↦ (L.piece p).card) p) := by
    intro p hp
    have h := lddAt.pSize ⟨p, hp⟩
    rw [tb_addr] at h
    refine rdm _ _ (by omega) (by unfold BdFinal74Frame; omega) ?_
    rw [finExt_lt74 _ hp]
    exact h
  have hval : ∀ j, j < L.B → Holds m₁ (regionBase n .staticData + 16 + 12 * (n + 1) + j)
      (bdEcc74 ctx.graph L j) := by
    intro j hj
    have h := scr j hj
    rw [tb_addr] at h
    exact h
  have c190' : Holds m₁ 190 (regionBase n .staticData + 16 + 12 * (n + 1)) := by
    have c := c190
    rw [e12, ← Nat.add_assoc] at c
    exact c
  refine MemSpec.mono (bfFinish74_spec (S := regionBase n .staticData) (n := n) (K := L.count)
    (N := L.B) (E := L.E ctx.graph) (Δ := ctx.Δ)
    (idx := finExt fun p : Fin L.count ↦ L.bdIndexSucc (L.rep p) - 1)
    (val := bdEcc74 ctx.graph L) (sz := finExt fun p : Fin L.count ↦ (L.piece p).card)
    (by omega) cN ELe hΔn (by omega)
    (fun p hp ↦ by rw [finExt_lt74 _ hp]; exact (rep_scratch74 (G := ctx.graph) valid ⟨p, hp⟩).1) bN
    (fun j _ ↦ bdEcc74_le L conn j)
    (fun p hp ↦ by
      rw [finExt_lt74 _ hp]
      exact (Finset.card_le_univ _).trans (by simp))
    hidx hval hsz
    (rdm _ _ (by omega) (by unfold BdFinal74Frame; omega) lddAt.pieces)
    (rdm _ _ (by omega) (by unfold BdFinal74Frame; omega) dN) c189 c190'
    (rdm _ _ (by omega) (by unfold BdFinal74Frame; omega) dD)) ?_
  rintro k₂ m₂ ⟨pe, pf, d201, d202, d203, d207, f₂, ck₂⟩
  have fT : FrameOn (BdFinal74Frame n) m m₂ :=
    f.trans (f₂.mono fun a h ↦ by unfold BdFinal74Frame; omega)
  refine ⟨⟨fun i ↦ ?_, fun p ↦ ?_, fun p ↦ ?_, d201, d202, d203, ?_, ?_, ?_, ?_, ?_, fT⟩, ?_⟩
  · have hi : (i : ℕ) < n := i.isLt.trans_le bN
    have b1 : ((i : ℕ) + 1) * n ≤ n * n := Nat.mul_le_mul_right _ hi
    have b3 : ((i : ℕ) + 1) * (n + 1) ≤ n * (n + 1) := Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul, Nat.one_mul] at b1 b3
    exact (rows i (by omega)).of_frame f₂ hi
      ⟨fun t _ ↦ by omega, fun q _ ↦ by omega, fun r _ ↦ by omega⟩
  · have h := pe p p.isLt
    rw [finExt_lt74 _ p.isLt, (rep_scratch74 valid p).2] at h
    rw [tb_addr]
    exact h
  · have h := pf p p.isLt
    rw [finExt_lt74 _ p.isLt, finExt_lt74 _ p.isLt, (rep_scratch74 valid p).2] at h
    rw [tb_addr]
    unfold StaticData74.pieceFlags
    rw [pow_two]
    exact h
  · have e : L.largeCount ctx.graph ctx.Δ = ∑ q ∈ Finset.range L.count,
        (if ctx.Δ * ctx.Δ ≤ finExt (fun p : Fin L.count ↦ (L.piece p).card) q then 1 else 0) *
          (if L.E ctx.graph < bdEcc74 ctx.graph L
            (finExt (fun p : Fin L.count ↦ L.bdIndexSucc (L.rep p) - 1) q) + ctx.Δ
            then 1 else 0) := by
      rw [largeCount_eq_sum74 ctx.graph L ctx.Δ]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hq' := Finset.mem_range.mp hq
      unfold lrFlag74
      rw [finExt_lt74 _ hq', finExt_lt74 _ hq', finExt_lt74 _ hq',
        (rep_scratch74 (G := ctx.graph) valid ⟨q, hq'⟩).2, pow_two]
      by_cases a : ctx.Δ * ctx.Δ ≤ (L.piece ⟨q, hq'⟩).card <;>
        by_cases b : L.E ctx.graph < L.eP ctx.graph ⟨q, hq'⟩ + ctx.Δ <;> simp [a, b]
    show Holds m₂ 207 _
    rw [e]
    exact d207
  · exact lddAt.of_frame74 fT cN bN gN (fun a h1 h2 ↦ by unfold BdFinal74Frame; omega)
      fun k i hk hi ↦ bdFinal74Frame_not_vec (by omega) hi
  · exact BfsReady74.of_frameOn rdy f₂ fun a h1 h2 ↦ by omega
  · exact tbDir74_of_frame dir fT (by omega) fun a h ↦ by unfold BdFinal74Frame; omega
  · exact input.of_frame fT (by omega) fun a h1 h2 ↦ by unfold BdFinal74Frame; omega
  · have : 65 * L.B ≤ 65 * n := Nat.mul_le_mul_left _ bN
    omega

public theorem BdFinal74Post.dirs {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m m' : Mem (wordWidth 96 n)} (h : BdFinal74Post ctx L m m') (hE : ctx.E = L.E ctx.graph) :
    Holds m' dir74E ctx.E ∧ Holds m' dir74R0 (ctx.E - 4 * ctx.Δ) ∧
      Holds m' dir74Rounds ctx.activeRounds ∧
      Holds m' dir74Large (L.largeCount ctx.graph ctx.Δ) := by
  refine ⟨by rw [hE]; exact h.E, by rw [hE]; exact h.r0, ?_, h.large⟩
  unfold Section74Context.activeRounds
  rw [hE]
  exact h.rounds

public theorem BdFinal74Post.static74 {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m m' : Mem (wordWidth 96 n)} (h : BdFinal74Post ctx L m m')
    (paper : ctx = Section74Context.ofPoints ctx.point ctx.E ctx.Δ)
    (valid : L.Valid ctx.point ctx.Δ) (hE : ctx.E = L.E ctx.graph)
    (width : Holds m dir74Width (wordWidth 96 n)) (rho : Holds m dir74Rho (ctx.Δ ^ 2))
    (A : Holds m dir74A (ctx.Δ ^ 2)) (bits : Holds m dir74Bits ((5 * ctx.Δ + 1) * (73 * n)))
    (small : Holds m dir74Small (smallFlag74 n ctx.Δ))
    (kind : ∀ v : Fin n, Holds m (regionBase n .staticData + stVec n 0 + v) (ctx.kind v))
    (grpNbr : ∀ (g : Fin L.G) (o : Fin 25),
      Holds m (regionBase n .staticData + stVec n (19 + o) + g)
        (L.groupNeighbour ctx.point g o)) :
    Static74 m' ctx L := by
  obtain ⟨-, -, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have sl := seg_lt n
  have fits := static74_fits n
  have gN := valid.G_le
  have dr : ∀ a v, a = 197 ∨ a = 198 ∨ a = 199 ∨ a = 200 ∨ a = 209 → Holds m a v →
      Holds m' a v := fun a v ha hv ↦ by
    rcases ha with rfl | rfl | rfl | rfl | rfl <;>
      (rw [Holds, h.frame.read (by omega) (by unfold BdFinal74Frame; omega)]; exact hv)
  have vec : ∀ k i v, (k < 11 ∨ (13 ≤ k ∧ k < 44)) → i ≤ n →
      Holds m (regionBase n .staticData + stVec n k + i) v →
      Holds m' (regionBase n .staticData + stVec n k + i) v := fun k i v hk hi hv ↦ by
    have := static74_cell_lt (stVec_lt (n := n) (k := k) (by omega) hi)
    rw [Holds, h.frame.read (by omega) (bdFinal74Frame_not_vec hk hi)]
    exact hv
  obtain ⟨dE, dR, dRo, dL⟩ := h.dirs hE
  have ld := h.ldd
  exact
  { paper := paper
    dirs :=
    { dir := h.dir
      width := dr _ _ (by decide) width
      rho := dr _ _ (by decide) rho
      A := dr _ _ (by decide) A
      bits := dr _ _ (by decide) bits
      E := dE
      r0 := dR
      rounds := dRo
      pieces := ld.pieces
      bdCount := ld.bdCount
      groups := ld.groups
      large := dL
      small := dr _ _ (by decide) small }
    valid := valid
    E_eq := hE
    input := h.input
    kind := fun v ↦ vec 0 v _ (by omega) v.isLt.le (kind v)
    pieceOf := ld.pieceOf
    bdIdx := ld.bdIdx
    member := ld.member
    memberPos := ld.memberPos
    grpOf := ld.grpOf
    bdList := ld.bdList
    pStart := ld.pStart
    pSize := ld.pSize
    pRep := ld.pRep
    pRepIdx := ld.pRepIdx
    pEcc := h.pEcc
    pFlags := h.pFlags
    pBdStart := ld.pBdStart
    pBdCount := ld.pBdCount
    pGrpStart := ld.pGrpStart
    pGrpCount := ld.pGrpCount
    grpStart := ld.grpStart
    grpSize := ld.grpSize
    grpNbr := fun g o ↦ vec (19 + o) g _ (by have := o.isLt; omega) (g.isLt.trans_le gN).le
      (grpNbr g o)
    dist := fun i ↦ (h.rows i).1
    byDist := fun i ↦ (h.rows i).2.1
    layer := fun i ↦ (h.rows i).2.2 }

public theorem bdFinal74_bfs74_spec {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)}
    (dir : Dir74 m n ctx.Δ) (input : InputAt m (regionBase n .input) ctx.point)
    (ready : BfsReady74 ctx.point m) (valid : L.Valid ctx.point ctx.Δ)
    (lddAt : Ldd74StaticAt m L) (hΔn : ctx.Δ ≤ n) :
    MemSpec (bdFinal74 bfs74) m fun k m' ↦ BdFinal74Post ctx L m m' ∧
      k ≤ L.B * (bfsSteps74 bs74CB n + 360 * (n + 1)) + 400 * (n + 1) :=
  bdFinal74_spec bfs74_core dir input ready valid lddAt hΔn

public theorem bdFinal74_cost_mul {B Δ n ℓ X k : ℕ} (hk : k ≤ B * X + 400 * (n + 1))
    (hB : B * Δ ≤ 24 * n * ℓ) : k * Δ ≤ 24 * n * ℓ * X + 400 * (n + 1) * Δ :=
  calc k * Δ ≤ (B * X + 400 * (n + 1)) * Δ := Nat.mul_le_mul_right _ hk
    _ = B * Δ * X + 400 * (n + 1) * Δ := by ring
    _ ≤ 24 * n * ℓ * X + 400 * (n + 1) * Δ :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ hB) _

public theorem bdFinal74_bfs74_spec_mul {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)}
    (dir : Dir74 m n ctx.Δ) (input : InputAt m (regionBase n .input) ctx.point)
    (ready : BfsReady74 ctx.point m) (valid : L.Valid ctx.point ctx.Δ)
    (lddAt : Ldd74StaticAt m L) (hΔn : ctx.Δ ≤ n)
    (hB : L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2)) :
    MemSpec (bdFinal74 bfs74) m fun k m' ↦ BdFinal74Post ctx L m m' ∧
      k ≤ L.B * (bfsSteps74 bs74CB n + 360 * (n + 1)) + 400 * (n + 1) ∧
      k * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2) * (bfsSteps74 bs74CB n + 360 * (n + 1)) +
        400 * (n + 1) * ctx.Δ :=
  MemSpec.mono (bdFinal74_bfs74_spec dir input ready valid lddAt hΔn)
    fun _ _ ⟨p, c⟩ ↦ ⟨p, c, bdFinal74_cost_mul c hB⟩

#print axioms bdMax74_zero
#print axioms bdMax74_succ
#print axioms bdEcc74_of_lt
#print axioms bdMax74_B
#print axioms ecc_le74
#print axioms bdEcc74_le
#print axioms bdMax74_le
#print axioms largeCount_eq_sum74
#print axioms bfInit74_spec
#print axioms bfTail74_spec
#print axioms bfSetupA74_spec
#print axioms bfSetupB74_spec
#print axioms bfDir74_spec
#print axioms bfLoopA74_spec
#print axioms bfLoopB74_spec
#print axioms bfFinish74_spec
#print axioms RowsAt74.of_frame
#print axioms finExt_lt74
#print axioms Ldd74StaticAt.of_frame74
#print axioms bdFinal74Frame_not_vec
#print axioms bfLoopStep74
#print axioms bfLoopPhase74_spec
#print axioms rep_scratch74
#print axioms bdFinal74_spec
#print axioms BdFinal74Post.dirs
#print axioms BdFinal74Post.static74
#print axioms bdFinal74_bfs74_spec
#print axioms bdFinal74_cost_mul
#print axioms bdFinal74_bfs74_spec_mul

end BaselineAudit
