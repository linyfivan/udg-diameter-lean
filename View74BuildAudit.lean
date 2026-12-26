module

public import View74RowsAudit
public import View74LabelsAudit
import all RealRam

namespace BaselineAudit
open UDG.Ram

@[expose] public def view74Draw {n : ℕ} (ctx : Section74Context n) (j : Fin ctx.rounds)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) :
    Fin ((2 * ctx.σ + 1) * n) → Bool :=
  fun i ↦ raw (roundTableIndex j i)

@[expose] public noncomputable def view74Blocks {n : ℕ} (ctx : Section74Context n)
    (j : Fin ctx.rounds) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (slots : List (Fin (2 * ctx.σ + 1))) : List (List (Fin n → Bool)) :=
  slots.map fun s ↦ (familyIdx (view74Draw ctx j raw) s).map (ctx.rowMatrix j)

@[expose] public def view74Idx {n : ℕ} (ctx : Section74Context n)
    (j : Fin ctx.rounds) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (slots : List (Fin (2 * ctx.σ + 1))) : List (Fin ((2 * ctx.σ + 1) * n)) :=
  slots.flatMap (familyIdx (view74Draw ctx j raw))

public theorem SampleRowList.flatMap {ι : Type*} {m n : ℕ} {row : Fin m → Fin n → Bool}
    (s : ι → Fin m → Bool) (idx : ι → List (Fin m)) :
    ∀ (L : List ι), (∀ a ∈ L, SampleRowList (s a) row (idx a) ((idx a).map row)) →
      L.Pairwise (fun a b ↦ ∀ i, ¬ (s a i = true ∧ s b i = true)) →
      SampleRowList (fun i ↦ L.any (fun a ↦ s a i)) row (L.flatMap idx)
        (L.map fun a ↦ (idx a).map row).flatten
  | [], _, _ => ⟨by simp, List.nodup_nil, by simp⟩
  | a :: L, h, disj => by
    have ha := h a List.mem_cons_self
    have hL := SampleRowList.flatMap s idx L (fun b hb ↦ h b (List.mem_cons_of_mem _ hb))
      (List.pairwise_cons.mp disj).2
    have app := ha.append hL (s := fun i ↦ (a :: L).any (fun a ↦ s a i)) (fun i ⟨h1, h2⟩ ↦ by
        obtain ⟨b, hb, hbi⟩ := List.any_eq_true.mp h2
        exact (List.pairwise_cons.mp disj).1 b hb i ⟨h1, hbi⟩)
      (fun i ↦ by simp [List.any_cons])
    simpa [List.flatMap_cons, List.map_cons, List.flatten_cons] using app

public theorem viewSample_slots {σ n : ℕ} (draw : Fin ((2 * σ + 1) * n) → Bool)
    (view : RoundPathView) {slots : List (Fin (2 * σ + 1))}
    (cover : ∀ s, s ∈ slots ↔ slotFamily σ s ∈ view.families) (i : Fin ((2 * σ + 1) * n)) :
    viewSample (roundTag σ n) draw view i =
      slots.any (fun s ↦ decide (roundTag σ n i = slotFamily σ s) && draw i) := by
  have key : slotFamily σ (finProdFinEquiv.symm i).1 ∈ view.families ↔
      ∃ s ∈ slots, slotFamily σ (finProdFinEquiv.symm i).1 = slotFamily σ s := by
    constructor
    · intro h
      exact ⟨_, (cover _).mpr h, rfl⟩
    · rintro ⟨s, hs, e⟩
      rw [slotFamily_injective σ e]
      exact (cover s).mp hs
  unfold viewSample viewRows roundTag
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
  rw [key]
  constructor
  · rintro ⟨⟨s, hs, e⟩, d⟩
    exact ⟨s, hs, e, d⟩
  · rintro ⟨s, hs, e, d⟩
    exact ⟨⟨s, hs, e⟩, d⟩

public theorem view74Blocks_sampleRowList {n : ℕ} (ctx : Section74Context n) (j : Fin ctx.rounds)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (view : RoundPathView)
    {slots : List (Fin (2 * ctx.σ + 1))} (nodup : slots.Nodup)
    (cover : ∀ s, s ∈ slots ↔ slotFamily ctx.σ s ∈ view.families) :
    SampleRowList (viewSample ctx.tag (view74Draw ctx j raw) view) (ctx.rowMatrix j)
      (view74Idx ctx j raw slots) (view74Blocks ctx j raw slots).flatten := by
  have h := SampleRowList.flatMap (row := ctx.rowMatrix j)
    (fun s i ↦ decide (roundTag ctx.σ n i = slotFamily ctx.σ s) && view74Draw ctx j raw i)
    (familyIdx (view74Draw ctx j raw)) slots
    (fun s _ ↦ familyIdx_sampleRowList (view74Draw ctx j raw) s (ctx.rowMatrix j))
    (nodup.imp fun {a b} ne i ⟨h1, h2⟩ ↦ by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
      exact ne (slotFamily_injective ctx.σ (h1.1.symm.trans h2.1)))
  have e : viewSample ctx.tag (view74Draw ctx j raw) view = fun i ↦ slots.any
      (fun s ↦ decide (roundTag ctx.σ n i = slotFamily ctx.σ s) && view74Draw ctx j raw i) :=
    funext (viewSample_slots (view74Draw ctx j raw) view cover)
  rw [e]
  exact h

public theorem familyIdx_length_le {σ n : ℕ} (draw : Fin ((2 * σ + 1) * n) → Bool)
    (s : Fin (2 * σ + 1)) : (familyIdx draw s).length ≤ n := by
  unfold familyIdx
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

public theorem view74Blocks_length {n : ℕ} (ctx : Section74Context n) (j : Fin ctx.rounds)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (slots : List (Fin (2 * ctx.σ + 1))) :
    (view74Blocks ctx j raw slots).length = slots.length := by
  simp [view74Blocks]

public theorem view74Blocks_getElem {n : ℕ} (ctx : Section74Context n) (j : Fin ctx.rounds)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (slots : List (Fin (2 * ctx.σ + 1)))
    {f : ℕ} (h : f < (view74Blocks ctx j raw slots).length) :
    (view74Blocks ctx j raw slots)[f] =
      (familyIdx (view74Draw ctx j raw) (slots[f]'(by
        rw [view74Blocks_length] at h; exact h))).map (ctx.rowMatrix j) := by
  simp [view74Blocks]

public theorem view74Blocks_total_le {n : ℕ} (ctx : Section74Context n) (j : Fin ctx.rounds)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) :
    ∀ slots : List (Fin (2 * ctx.σ + 1)),
      (view74Blocks ctx j raw slots).flatten.length ≤ n * slots.length
  | [] => by simp [view74Blocks]
  | s :: rest => by
    have ih := view74Blocks_total_le ctx j raw rest
    have hs := familyIdx_length_le (view74Draw ctx j raw) s
    simp only [view74Blocks, List.map_cons, List.flatten_cons, List.length_append,
      List.length_map, List.length_cons] at ih ⊢
    rw [Nat.mul_add, Nat.mul_one]
    omega

@[expose] public def blocksPre {n : ℕ} (blocks : List (List (Fin n → Bool))) (g : ℕ) : ℕ :=
  (blocks.take g).flatten.length

public theorem blocksPre_succ {n : ℕ} (blocks : List (List (Fin n → Bool))) {g : ℕ}
    (h : g < blocks.length) : blocksPre blocks (g + 1) = blocksPre blocks g + blocks[g].length := by
  unfold blocksPre
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.flatten_append, List.length_append]
  simp only [Option.toList_some, List.flatten_cons, List.flatten_nil, List.append_nil]

public theorem blocksPre_le_total {n : ℕ} (blocks : List (List (Fin n → Bool))) (g : ℕ) :
    blocksPre blocks g ≤ blocks.flatten.length := by
  unfold blocksPre
  conv_rhs => rw [← List.take_append_drop g blocks]
  rw [List.flatten_append, List.length_append]
  omega

public theorem blocksPre_mono {n : ℕ} (blocks : List (List (Fin n → Bool))) {g g' : ℕ}
    (h : g ≤ g') : blocksPre blocks g ≤ blocksPre blocks g' := by
  have e : blocks.take g = (blocks.take g').take g := by
    rw [List.take_take, Nat.min_eq_left h]
  unfold blocksPre
  rw [e]
  exact blocksPre_le_total (blocks.take g') g

public theorem blocksPre_zero {n : ℕ} (blocks : List (List (Fin n → Bool))) :
    blocksPre blocks 0 = 0 := by
  simp [blocksPre]

public theorem blocksPre_length {n : ℕ} (blocks : List (List (Fin n → Bool))) :
    blocksPre blocks blocks.length = blocks.flatten.length := by
  simp [blocksPre]

public theorem blocks_cost_sum {n : ℕ} (A B : ℕ) :
    ∀ blocks : List (List (Fin n → Bool)),
      (blocks.map (fun b ↦ b.length * A + B)).sum = blocks.flatten.length * A + B * blocks.length
  | [] => by simp
  | b :: rest => by
    have ih := blocks_cost_sum A B rest
    simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.length_append,
      List.length_cons, ih]
    ring

public theorem view74_keep
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T)
    {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n} {m m' : Mem (wordWidth 96 n)}
    {W : ℕ → Prop} (st : Static74 m ctx L) (ready : Ready n ctx m) (f : FrameOn W m m')
    (hW : ∀ i, W i → i < 192 ∨ regionBase n .bfsWork + seg n ≤ i) :
    Static74 m' ctx L ∧ Ready n ctx m' := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have fits := static74_fits n
  have mb := bfs74_mailbox n
  have off : ∀ lo hi, 192 ≤ lo → hi ≤ regionBase n .bfsWork + seg n → Same lo hi m m' :=
    fun lo hi l h ↦ f.same fun i li ui wi ↦ by have := hW i wi; omega
  have d := off low74Dir cstackBase (by unfold low74Dir; omega) (by unfold cstackBase; omega)
  have i := off (regionBase n .input) (regionBase n .table) (by omega) (by omega)
  have s := off (regionBase n .staticData) (regionBase n .bfsWork) (by omega) (by omega)
  exact ⟨st.of_same (by omega) d i s,
    hbfs.ready_frame ctx m m' ready d i s (off _ _ (by omega) le_rfl)⟩

public theorem view74_keep_update
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T)
    {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n} {m : Mem (wordWidth 96 n)}
    {a : ℕ} {v : Value (wordWidth 96 n)} (st : Static74 m ctx L) (ready : Ready n ctx m)
    (fa : a < 2 ^ wordWidth 96 n) (ha : a < 192 ∨ regionBase n .bfsWork + seg n ≤ a) :
    Static74 (cellUpdate m a v) ctx L ∧ Ready n ctx (cellUpdate m a v) :=
  view74_keep hbfs st ready (W := fun i ↦ i = a)
    (FrameOn.update (W := fun i ↦ i = a) (FrameOn.refl _ m) fa rfl) fun i h ↦ by
      rw [show i = a from h]; exact ha

@[expose] public def view74FamilyLoad : Stmt :=
  .seq (derefWordCell 167 0 128)
  (.seq (derefWordCell 167 1 131)
  (.seq (derefWordCell 167 2 132)
  (.seq (derefWordCell 167 3 133)
  (.seq (copyWordCell 169 129) (storeWordDeref 169 168 0)))))

@[expose] public def view74FamilyStore : Stmt :=
  .seq (storeWordDeref 137 168 1)
  (.seq (copyWordCell 129 169)
  (.seq (addConstCell 167 167 4)
  (.seq (addConstCell 168 168 2) (subConstCell 166 166 1))))

@[expose] public def view74FamilyBody (bfs : Stmt) : Stmt :=
  .seq view74FamilyLoad (.seq (view74RowsProgram bfs 128) view74FamilyStore)

public theorem view74FamilyLoad_spec {w FT D P : ℕ} {m : Mem w} {t0 t1 t2 t3 : BitVec w}
    (big : 256 ≤ 2 ^ w) (ftLo : 170 ≤ FT) (ftD : FT + 4 ≤ D) (dFit : D < 2 ^ w)
    (ftCell : Holds m 167 FT) (dCell : Holds m 168 D) (pCell : Holds m 169 P)
    (e0 : m (BitVec.ofNat w FT) = some (.word t0))
    (e1 : m (BitVec.ofNat w (FT + 1)) = some (.word t1))
    (e2 : m (BitVec.ofNat w (FT + 2)) = some (.word t2))
    (e3 : m (BitVec.ofNat w (FT + 3)) = some (.word t3)) :
    MemSpec view74FamilyLoad m fun k m' ↦
      m' (BitVec.ofNat w 128) = some (.word t0) ∧ m' (BitVec.ofNat w 131) = some (.word t1) ∧
      m' (BitVec.ofNat w 132) = some (.word t2) ∧ m' (BitVec.ofNat w 133) = some (.word t3) ∧
      Holds m' 129 P ∧ Holds m' D P ∧
      FrameOn (fun i ↦ i = 128 ∨ i = 129 ∨ (131 ≤ i ∧ i < 134) ∨ i = D) m m' ∧ k = 39 := by
  unfold view74FamilyLoad
  mstep derefWordCell_spec (p := FT) (off := 0) ftCell (by simpa using e0)
  mstep derefWordCell_spec (p := FT) (off := 1) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := FT) (off := 2) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := FT) (off := 3) (by cell_read) (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mlast storeWordDeref_spec (off := 0) (p := D) (by cell_read) (by cell_read)
  refine ⟨by cell_read, by cell_read, by cell_read, by cell_read, by vr_read, by vr_read,
    by vr_frame, by omega⟩

public theorem view74FamilyStore_spec {w FT D P R c : ℕ} {m : Mem w}
    (big : 256 ≤ 2 ^ w) (dLo : 170 ≤ D) (dFit : D + 1 < 2 ^ w)
    (rCell : Holds m 137 R) (pCell : Holds m 129 P) (ftCell : Holds m 167 FT)
    (dCell : Holds m 168 D) (cntCell : Holds m 166 (c + 1)) :
    MemSpec view74FamilyStore m fun k m' ↦
      Holds m' (D + 1) R ∧ Holds m' 169 P ∧ Holds m' 167 (FT + 4) ∧ Holds m' 168 (D + 2) ∧
      Holds m' 166 c ∧ FrameOn (fun i ↦ (166 ≤ i ∧ i < 170) ∨ i = D + 1) m m' ∧ k = 29 := by
  unfold view74FamilyStore
  mstep storeWordDeref_spec (off := 1) (p := D) rCell dCell
  mstep copyWordCell_spec (by cell_read)
  mstep addConstCell_spec (k := 4) (by cell_read)
  mstep addConstCell_spec (k := 2) (by cell_read)
  mlast subConstCell_spec (k := 1) (by cell_read)
  refine ⟨by vr_read, by vr_read, by vr_read, by vr_read, by vr_val, by vr_frame, rfl⟩

public theorem view74FamilyBody_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T)
    {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n} {m : Mem (wordWidth 96 n)}
    (j : Fin ctx.rounds) (s : Fin (2 * ctx.σ + 1))
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    {FT D P c : ℕ} (st : Static74 m ctx L) (ready : Ready n ctx m)
    (tableFit : regionBase n .table + ctx.rounds * ((2 * ctx.σ + 1) * n) ≤
      regionBase n .staticData)
    (table : ∀ q : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)),
      m (BitVec.ofNat _ (regionBase n .table + q)) =
        some (.word (bitWord (wordWidth 96 n) (raw q))))
    (ftLo : regionBase n .bfsWork + seg n ≤ FT) (ftD : FT + 4 ≤ D) (dP : D + 2 ≤ P)
    (rowsFit : P + n * n < 2 ^ wordWidth 96 n)
    (hk : ctx.E - 4 * ctx.Δ + j < 2 ^ wordWidth 96 n)
    (cntCell : Holds m 166 (c + 1)) (ftCell : Holds m 167 FT) (dCell : Holds m 168 D)
    (pCell : Holds m 169 P) (kCell : Holds m 130 (ctx.E - 4 * ctx.Δ + j))
    (tbE : Holds m FT (regionBase n .table + familyBitOffset ctx.σ n j s))
    (nbrE : m (BitVec.ofNat _ (FT + 1)) =
      some (.word (bitWord _ (familyParams ctx.σ (slotFamily ctx.σ s)).1)))
    (loE : Holds m (FT + 2) (familyParams ctx.σ (slotFamily ctx.σ s)).2.1)
    (hiE : Holds m (FT + 3) (familyParams ctx.σ (slotFamily ctx.σ s)).2.2) :
    MemSpec (view74FamilyBody bfs) m fun k m' ↦
      SampledMembershipWords m' P ((familyIdx (view74Draw ctx j raw) s).map (ctx.rowMatrix j)) ∧
      Holds m' 166 c ∧ Holds m' 167 (FT + 4) ∧ Holds m' 168 (D + 2) ∧
      Holds m' 169 (P + n * (familyIdx (view74Draw ctx j raw) s).length) ∧
      Holds m' D P ∧ Holds m' (D + 1) (familyIdx (view74Draw ctx j raw) s).length ∧
      Ready n ctx m' ∧ Static74 m' ctx L ∧
      FrameOn (fun i ↦ i < 130 ∨ (131 ≤ i ∧ i < 147) ∨ (166 ≤ i ∧ i < 170) ∨
        (256 ≤ i ∧ i < seg n) ∨
        (regionBase n .bfsWork ≤ i ∧ i < regionBase n .bfsWork + seg n) ∨ i = D ∨ i = D + 1 ∨
        (P ≤ i ∧ i < P + n * (familyIdx (view74Draw ctx j raw) s).length)) m m' ∧
      k ≤ (familyIdx (view74Draw ctx j raw) s).length * rowSteps T 153 n + 34 * n + 96 := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have fits := static74_fits n
  unfold view74FamilyBody view74Draw
  refine MemSpec.bind (view74FamilyLoad_spec (P := P) (by omega) (by omega) ftD (by omega)
    ftCell dCell pCell tbE nbrE loE hiE) ?_
  rintro k₁ m₁ ⟨c128, c131, c132, c133, c129, cD, f₁, rfl⟩
  have kk := view74_keep hbfs st ready f₁ fun i h ↦ by omega
  refine MemSpec.bind (view74Rows_paper hbfs (C := 128) (P := P) j s raw kk.1 kk.2
    (by omega) (by omega) tableFit
    (fun q ↦ by
      have := q.isLt
      rw [f₁.read (by omega) (by omega)]
      exact table q)
    (by omega) (by omega) hk c128 c129
    (by rw [show (128 : ℕ) + 2 = 130 from rfl, Holds, f₁.read (by omega) (by omega)]; exact kCell)
    c131 c132 c133) ?_
  rintro k₂ m₂ ⟨words, -, h1, h9, ready₂, st₂, f₂, cost₂⟩
  have r12 (i : ℕ) (fi : i < 2 ^ wordWidth 96 n) (lo : 147 ≤ i) (hi : i < 256) (ne : i ≠ D) :
      m₂ (BitVec.ofNat _ i) = m (BitVec.ofNat _ i) := by
    rw [f₂.read fi (by omega), f₁.read fi (by omega)]
  refine MemSpec.mono (view74FamilyStore_spec (FT := FT) (D := D) (c := c) (by omega) (by omega)
    (by omega) h9 h1
    (by rw [Holds, r12 167 (by omega) (by omega) (by omega) (by omega)]; exact ftCell)
    (by rw [Holds, r12 168 (by omega) (by omega) (by omega) (by omega)]; exact dCell)
    (by rw [Holds, r12 166 (by omega) (by omega) (by omega) (by omega)]; exact cntCell)) ?_
  rintro k₃ m₃ ⟨cD1, c169, c167, c168, c166, f₃, rfl⟩
  have kk3 := view74_keep hbfs st₂ ready₂ f₃ fun i h ↦ by omega
  have hlen : n * (familyIdx (fun i ↦ raw (roundTableIndex j i)) s).length ≤ n * n :=
    Nat.mul_le_mul_left n (familyIdx_length_le _ s)
  refine ⟨sampledMembershipWords_frame words fun i lo hi ↦ by
      simp only [List.length_map] at hi; exact f₃.read (by omega) (by omega),
    c166, c167, c168, c169, ?_, cD1, kk3.2, kk3.1, ?_, by omega⟩
  · rw [Holds, f₃.read (by omega) (by omega), f₂.read (by omega) (by omega)]
    exact cD
  · refine ((f₁.mono fun i h ↦ by omega).trans (f₂.mono fun i h ↦ by omega)).trans
      (f₃.mono fun i h ↦ by omega)

public theorem view74_pre_bound {n F P0 X : ℕ} {blocks : List (List (Fin n → Bool))}
    (tot : blocks.flatten.length ≤ n * F) (fin : P0 + n * n * (F + 1) ≤ X) (g : ℕ) :
    P0 + n * blocksPre blocks g + n * n ≤ X ∧ P0 + n * blocks.flatten.length ≤ X := by
  have m1 : n * blocksPre blocks g ≤ n * blocks.flatten.length :=
    Nat.mul_le_mul_left n (blocksPre_le_total blocks g)
  have m2 : n * blocks.flatten.length ≤ n * (n * F) := Nat.mul_le_mul_left n tot
  have m3 : n * n * (F + 1) = n * (n * F) + n * n := by ring
  omega

public theorem view74_block_bound {n : ℕ} (blocks : List (List (Fin n → Bool))) {i : ℕ}
    (h : i < blocks.length) :
    n * blocksPre blocks i + n * blocks[i].length = n * blocksPre blocks (i + 1) ∧
      n * blocksPre blocks (i + 1) ≤ n * blocks.flatten.length := by
  refine ⟨by rw [blocksPre_succ blocks h, Nat.mul_add], ?_⟩
  exact Nat.mul_le_mul_left n (blocksPre_le_total blocks (i + 1))

public theorem view74_block_mono {n : ℕ} (blocks : List (List (Fin n → Bool))) {f g : ℕ}
    (h : f < blocks.length) (fg : f < g) :
    n * blocksPre blocks f + n * blocks[f].length ≤ n * blocksPre blocks g := by
  rw [(view74_block_bound blocks h).1]
  exact Nat.mul_le_mul_left n (blocksPre_mono blocks fg)

@[expose] public def view74LoopW (n D P0 F total i : ℕ) : Prop :=
  i < 130 ∨ (131 ≤ i ∧ i < 147) ∨ (166 ≤ i ∧ i < 170) ∨ (256 ≤ i ∧ i < seg n) ∨
    (regionBase n .bfsWork ≤ i ∧ i < regionBase n .bfsWork + seg n) ∨
    (D ≤ i ∧ i < D + 2 * F) ∨ (P0 ≤ i ∧ i < P0 + n * total)

@[expose] public def View74LoopInv
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop)
    {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) (m0 : Mem (wordWidth 96 n))
    (j : Fin ctx.rounds) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (slots : List (Fin (2 * ctx.σ + 1))) (FT D P0 g : ℕ) (m : Mem (wordWidth 96 n)) : Prop :=
  g ≤ slots.length ∧ Holds m 166 (slots.length - g) ∧ Holds m 167 (FT + 4 * g) ∧
    Holds m 168 (D + 2 * g) ∧
    Holds m 169 (P0 + n * blocksPre (view74Blocks ctx j raw slots) g) ∧
    Holds m 130 (ctx.E - 4 * ctx.Δ + j) ∧ Ready n ctx m ∧ Static74 m ctx L ∧
    FrameOn (view74LoopW n D P0 slots.length (view74Blocks ctx j raw slots).flatten.length) m0 m ∧
    ∀ f (hf : f < (view74Blocks ctx j raw slots).length), f < g →
      Holds m (D + 2 * f) (P0 + n * blocksPre (view74Blocks ctx j raw slots) f) ∧
      Holds m (D + 2 * f + 1) (view74Blocks ctx j raw slots)[f].length ∧
      SampledMembershipWords m (P0 + n * blocksPre (view74Blocks ctx j raw slots) f)
        (view74Blocks ctx j raw slots)[f]

@[expose] public def View74FamilyTable {n : ℕ} (ctx : Section74Context n) (j : Fin ctx.rounds)
    (slots : List (Fin (2 * ctx.σ + 1))) (FT : ℕ) (m : Mem (wordWidth 96 n)) : Prop :=
  ∀ f (h : f < slots.length),
    Holds m (FT + 4 * f) (regionBase n .table + familyBitOffset ctx.σ n j slots[f]) ∧
    m (BitVec.ofNat _ (FT + 4 * f + 1)) =
      some (.word (bitWord _ (familyParams ctx.σ (slotFamily ctx.σ slots[f])).1)) ∧
    Holds m (FT + 4 * f + 2) (familyParams ctx.σ (slotFamily ctx.σ slots[f])).2.1 ∧
    Holds m (FT + 4 * f + 3) (familyParams ctx.σ (slotFamily ctx.σ slots[f])).2.2

@[expose] public def View74TableBits {n : ℕ} (ctx : Section74Context n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (m : Mem (wordWidth 96 n)) : Prop :=
  regionBase n .table + ctx.rounds * ((2 * ctx.σ + 1) * n) ≤ regionBase n .staticData ∧
    ∀ q : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)),
      m (BitVec.ofNat _ (regionBase n .table + q)) =
        some (.word (bitWord (wordWidth 96 n) (raw q)))

public theorem view74LoopStep_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T)
    {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n} {m0 m : Mem (wordWidth 96 n)}
    (j : Fin ctx.rounds) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (slots : List (Fin (2 * ctx.σ + 1))) {FT D P0 g : ℕ}
    (bits : View74TableBits ctx raw m0) (fam : View74FamilyTable ctx j slots FT m0)
    (ftLo : regionBase n .rows ≤ FT) (ftD : FT + 4 * slots.length ≤ D)
    (dP : D + 2 * slots.length ≤ P0)
    (rowsEnd : P0 + n * n * (slots.length + 1) ≤ regionBase n .rows + seg n)
    (hk : ctx.E - 4 * ctx.Δ + j < 2 ^ wordWidth 96 n)
    (inv : View74LoopInv Ready ctx L m0 j raw slots FT D P0 g m) (hg : g < slots.length) :
    MemSpec (view74FamilyBody bfs) m fun k m' ↦
      View74LoopInv Ready ctx L m0 j raw slots FT D P0 (g + 1) m' ∧
      k ≤ (familyIdx (view74Draw ctx j raw) slots[g]).length * rowSteps T 153 n + 34 * n + 96 := by
  obtain ⟨bI, bT, bS, bB, bL⟩ := static74_bases n
  have hR : regionBase n .rows = 6 * seg n := by simp [regionBase, segBase, Region74.index]
  have low := low_le_seg n
  have big := segments_fit n
  obtain ⟨tableFit, table0⟩ := bits
  obtain ⟨-, c166, c167, c168, c169, c130, ready, st, fr, done⟩ := inv
  have hgB : g < (view74Blocks ctx j raw slots).length := by rw [view74Blocks_length]; exact hg
  have hget := view74Blocks_getElem ctx j raw slots hgB
  have hlenG : (view74Blocks ctx j raw slots)[g].length =
      (familyIdx (view74Draw ctx j raw) (slots[g]'hg)).length := by rw [hget, List.length_map]
  obtain ⟨bb1, bb2⟩ := view74_block_bound (view74Blocks ctx j raw slots) hgB
  rw [hlenG] at bb1
  obtain ⟨pb, -⟩ := view74_pre_bound (view74Blocks_total_le ctx j raw slots) rowsEnd g
  obtain ⟨e0, e1, e2, e3⟩ := fam g hg
  have rd (i : ℕ) (fi : i < 2 ^ wordWidth 96 n)
      (hi : ¬ view74LoopW n D P0 slots.length (view74Blocks ctx j raw slots).flatten.length i) :
      m (BitVec.ofNat _ i) = m0 (BitVec.ofNat _ i) := fr.read fi hi
  refine MemSpec.mono (view74FamilyBody_spec hbfs j (slots[g]'hg) raw (FT := FT + 4 * g)
    (D := D + 2 * g) (P := P0 + n * blocksPre (view74Blocks ctx j raw slots) g)
    (c := slots.length - g - 1) st ready tableFit
    (fun q ↦ by
      have := q.isLt
      rw [rd _ (by omega) (by unfold view74LoopW; omega)]
      exact table0 q)
    (by omega) (by omega) (by omega) (by omega) hk
    (by rw [show slots.length - g - 1 + 1 = slots.length - g by omega]; exact c166)
    c167 c168 c169 c130
    (by rw [Holds, rd _ (by omega) (by unfold view74LoopW; omega)]; exact e0)
    (by rw [rd _ (by omega) (by unfold view74LoopW; omega)]; exact e1)
    (by rw [Holds, rd _ (by omega) (by unfold view74LoopW; omega)]; exact e2)
    (by rw [Holds, rd _ (by omega) (by unfold view74LoopW; omega)]; exact e3)) ?_
  rintro k m' ⟨words, d166, d167, d168, d169, dD, dD1, ready', st', f', cost⟩
  refine ⟨⟨by omega, ?_, ?_, ?_, ?_, ?_, ready', st', ?_, ?_⟩, cost⟩
  · rw [show slots.length - (g + 1) = slots.length - g - 1 by omega]; exact d166
  · rw [show FT + 4 * (g + 1) = FT + 4 * g + 4 by ring]; exact d167
  · rw [show D + 2 * (g + 1) = D + 2 * g + 2 by ring]; exact d168
  · rw [← bb1]; rw [← Nat.add_assoc]; exact d169
  · rw [Holds, f'.read (by omega) (by omega)]; exact c130
  · exact fr.trans (f'.mono fun i h ↦ by unfold view74LoopW; omega)
  · intro f hf hfg
    by_cases hlt : f < g
    · obtain ⟨a1, a2, a3⟩ := done f hf hlt
      have q := view74_block_mono (view74Blocks ctx j raw slots) hf hlt
      refine ⟨by rw [Holds, f'.read (by omega) (by omega)]; exact a1,
        by rw [Holds, f'.read (by omega) (by omega)]; exact a2,
        sampledMembershipWords_frame a3 fun i lo hi ↦ f'.read (by omega) (by omega)⟩
    · obtain rfl : f = g := by omega
      exact ⟨dD, by rw [hlenG]; exact dD1, by rw [hget]; exact words⟩

public theorem view74FamilyLoop_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T)
    {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n} {m0 : Mem (wordWidth 96 n)}
    (j : Fin ctx.rounds) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (slots : List (Fin (2 * ctx.σ + 1))) {FT D P0 : ℕ}
    (bits : View74TableBits ctx raw m0) (fam : View74FamilyTable ctx j slots FT m0)
    (ftLo : regionBase n .rows ≤ FT) (ftD : FT + 4 * slots.length ≤ D)
    (dP : D + 2 * slots.length ≤ P0)
    (rowsEnd : P0 + n * n * (slots.length + 1) ≤ regionBase n .rows + seg n)
    (hk : ctx.E - 4 * ctx.Δ + j < 2 ^ wordWidth 96 n)
    (start : View74LoopInv Ready ctx L m0 j raw slots FT D P0 0 m0) :
    MemSpec (whileCell 166 (view74FamilyBody bfs)) m0 fun k m' ↦
      View74LoopInv Ready ctx L m0 j raw slots FT D P0 slots.length m' ∧
      k ≤ (view74Blocks ctx j raw slots).flatten.length * rowSteps T 153 n +
        (34 * n + 100) * slots.length + 3 := by
  have hR : regionBase n .rows = 6 * seg n := by simp [regionBase, segBase, Region74.index]
  have low := low_le_seg n
  have big := segments_fit n
  refine MemSpec.mono (MemSpec.whileCell (G := ℕ)
    (fun g m ↦ View74LoopInv Ready ctx L m0 j raw slots FT D P0 g m) (fun g ↦ slots.length - g)
    (fun g ↦ (((view74Blocks ctx j raw slots).drop g).map
      fun b ↦ b.length * rowSteps T 153 n + (34 * n + 100)).sum)
    (by omega) ?guard ?step (g := 0) start) ?post
  case guard =>
    rintro g m ⟨-, c, -⟩
    exact ⟨_, c⟩
  case step =>
    rintro g m v inv hv nz
    have hg : g < slots.length := by
      by_contra hc
      apply nz
      have e := Value.word.inj (Option.some.inj (hv.symm.trans inv.2.1))
      rw [e, show slots.length - g = 0 by omega]
      rfl
    refine MemSpec.mono (view74LoopStep_spec hbfs j raw slots bits fam ftLo ftD dP rowsEnd hk
      inv hg) ?_
    rintro k m' ⟨inv', cost⟩
    refine ⟨g + 1, inv', by omega, ?_⟩
    have hgB : g < (view74Blocks ctx j raw slots).length := by
      rw [view74Blocks_length]; exact hg
    rw [List.drop_eq_getElem_cons hgB, List.map_cons, List.sum_cons,
      view74Blocks_getElem ctx j raw slots hgB, List.length_map]
    omega
  case post =>
    rintro k m' ⟨g', inv, hz, hk'⟩
    have e := Value.word.inj (Option.some.inj (inv.2.1.symm.trans hz))
    have g0 : slots.length - g' = 0 := (ofNat_eq_zero_iff_of_lt (by omega)).mp e
    obtain rfl : g' = slots.length := by have := inv.1; omega
    refine ⟨inv, ?_⟩
    rw [List.drop_zero, blocks_cost_sum, view74Blocks_length] at hk'
    omega

@[expose] public def view74BuildSetup : Stmt :=
  .seq (copyWordCell 160 166)
  (.seq (copyWordCell 161 167)
  (.seq (copyWordCell 163 168)
  (.seq (copyWordCell 164 169) (order74OpCells .add 130 dir74R0 162))))

public theorem view74BuildSetup_spec {w F FT j D P0 r0 : ℕ} {m : Mem w} (big : 256 ≤ 2 ^ w)
    (fCell : Holds m 160 F) (ftCell : Holds m 161 FT) (jCell : Holds m 162 j)
    (dCell : Holds m 163 D) (pCell : Holds m 164 P0) (rCell : Holds m 202 r0) :
    MemSpec view74BuildSetup m fun k m' ↦
      Holds m' 166 F ∧ Holds m' 167 FT ∧ Holds m' 168 D ∧ Holds m' 169 P0 ∧
      Holds m' 130 (r0 + j) ∧ FrameOn (fun i ↦ i = 130 ∨ (166 ≤ i ∧ i < 170)) m m' ∧ k = 23 := by
  unfold view74BuildSetup
  rw [show dir74R0 = 202 from rfl]
  mstep copyWordCell_spec fCell
  mstep copyWordCell_spec (by vr_read ftCell)
  mstep copyWordCell_spec (by vr_read dCell)
  mstep copyWordCell_spec (by vr_read pCell)
  mlast order74AddCells_spec (by vr_read rCell) (by vr_read jCell)
  refine ⟨by vr_read, by vr_read, by vr_read, by vr_read, by vr_read, by vr_frame, rfl⟩

@[expose] public def view74LabelsHeader : Stmt :=
  .seq (copyWordCell dir74N 18)
  (.seq (copyWordCell (dir74Base .labels) 19)
  (.seq (order74OpCells .add 16 18 18)
  (.seq (order74OpCells .add 21 19 18)
  (.seq (order74OpCells .add 20 21 18)
  (.seq (order74OpCells .add 17 20 18)
  (.seq (copyWordCell 160 128)
  (.seq (copyWordCell 163 129) (copyWordCell 165 130))))))))

public theorem view74LabelsHeader_spec {w n Lb F D V : ℕ} {m : Mem w} (big : 256 ≤ 2 ^ w)
    (nCell : Holds m 193 n) (lCell : Holds m 229 Lb) (fCell : Holds m 160 F)
    (dCell : Holds m 163 D) (vCell : Holds m 165 V) :
    MemSpec view74LabelsHeader m fun k m' ↦
      Holds m' 16 (2 * n) ∧ Holds m' 17 (Lb + 3 * n) ∧ Holds m' 18 n ∧ Holds m' 19 Lb ∧
      Holds m' 20 (Lb + 2 * n) ∧ Holds m' 21 (Lb + n) ∧ Holds m' 128 F ∧ Holds m' 129 D ∧
      Holds m' 130 V ∧ FrameOn (fun i ↦ (16 ≤ i ∧ i < 22) ∨ (128 ≤ i ∧ i < 131)) m m' ∧
      k = 48 := by
  unfold view74LabelsHeader
  rw [show dir74N = 193 from rfl, show dir74Base .labels = 229 from rfl]
  mstep copyWordCell_spec nCell
  mstep copyWordCell_spec (by vr_read lCell)
  mstep order74AddCells_spec (by vr_read) (by vr_read)
  mstep order74AddCells_spec (by vr_read) (by vr_read)
  mstep order74AddCells_spec (by vr_read) (by vr_read)
  mstep order74AddCells_spec (by vr_read) (by vr_read)
  mstep copyWordCell_spec (by vr_read fCell)
  mstep copyWordCell_spec (by vr_read dCell)
  mlast copyWordCell_spec (by vr_read vCell)
  refine ⟨by vr_val, by vr_val, by vr_read, by vr_read, by vr_val, by vr_read, by vr_read,
    by vr_read, by vr_read, by vr_frame, rfl⟩

public theorem view74LabelsPhase_spec {n F D V : ℕ} {m : Mem (wordWidth 96 n)}
    {blocks : List (List (Fin n → Bool))} {base : ℕ → ℕ} (hF : blocks.length = F)
    (nCell : Holds m 193 n) (lCell : Holds m 229 (regionBase n .labels))
    (fCell : Holds m 160 F) (dCell : Holds m 163 D) (vCell : Holds m 165 V)
    (descIn : regionBase n .rows ≤ D) (descEnd : D + 2 * F ≤ regionBase n .rows + seg n)
    (rowsIn : ∀ i, i < F → regionBase n .rows ≤ base i)
    (rowsEnd : ∀ i (h : i < blocks.length),
      base i + n * blocks[i].length ≤ regionBase n .rows + seg n)
    (counts : ∀ i (h : i < blocks.length), blocks[i].length ≤ seg n)
    (vIn : regionBase n .views ≤ V) (vEnd : V + n ≤ regionBase n .views + seg n)
    (descBase : ∀ i, i < F → Holds m (D + 2 * i) (base i))
    (descCount : ∀ i (h : i < blocks.length), Holds m (D + 2 * i + 1) blocks[i].length)
    (rowWords : ∀ i (h : i < blocks.length), SampledMembershipWords m (base i) blocks[i]) :
    MemSpec (.seq view74LabelsHeader (view74LabelsProgram 128)) m fun k m' ↦
      PositionWords V ((List.finRange n).map (refineMembershipRows (fun _ ↦ 0) blocks.flatten))
        m' ∧
      Holds m' 16 (2 * n) ∧ Holds m' 17 (regionBase n .labels + 3 * n) ∧
      FrameOn (fun i ↦ i < 135 ∨
        (regionBase n .labels ≤ i ∧ i < regionBase n .labels + seg n) ∨ (V ≤ i ∧ i < V + n))
        m m' ∧
      k ≤ (35 * n + 50) * blocks.flatten.length + 33 * F + 41 * n + 97 := by
  have low := low_le_seg n
  have big := segments_fit n
  have hL : regionBase n .labels = 5 * seg n := by simp [regionBase, segBase, Region74.index]
  have hR : regionBase n .rows = 6 * seg n := by simp [regionBase, segBase, Region74.index]
  have hV : regionBase n .views = 8 * seg n := by simp [regionBase, segBase, Region74.index]
  refine MemSpec.bind (view74LabelsHeader_spec (by omega) nCell lCell fCell dCell vCell) ?_
  rintro k₁ m₁ ⟨h16, h17, h18, h19, h20, h21, h128, h129, h130, f₁, rfl⟩
  have rd (i : ℕ) (fi : i < 2 ^ wordWidth 96 n) (hi : 131 ≤ i) :
      m₁ (BitVec.ofNat _ i) = m (BitVec.ofNat _ i) := f₁.read fi (by omega)
  refine MemSpec.mono (view74Labels_viewsRegion (C := 128) (D := D) (dest := V)
    (blocks := blocks) (base := base) rfl (by omega) (by unfold low74Dir; omega) descIn
    (by omega) (fun i h ↦ rowsIn i (by omega)) rowsEnd counts vIn vEnd h16 h17 h18 h19 h20 h21
    (by rw [hF]; exact h128) h129 h130
    (fun i h ↦ by
      have := descBase i (by omega)
      rw [rd _ (by omega) (by omega)]; exact this)
    (fun i h ↦ by
      have := descCount i h
      rw [rd _ (by omega) (by omega)]; exact this)
    (fun i h ↦ sampledMembershipWords_frame (rowWords i h) fun x lo hi ↦ by
      have := rowsEnd i h
      have := rowsIn i (by omega)
      exact rd x (by omega) (by omega))) ?_
  rintro k m' ⟨out, s1, s2, keep, same, cost⟩
  refine ⟨out, ?_, ?_, ?_, by rw [hF] at cost; omega⟩
  · rw [Holds, s1.read (by omega) (by omega) (by omega)]; exact h16
  · rw [Holds, s1.read (by omega) (by omega) (by omega)]; exact h17
  · intro i fi hW
    rw [← rd i fi (by omega)]
    by_cases hmid : regionBase n .labels + seg n ≤ i ∧ i < V
    · exact same.read fi hmid.1 hmid.2
    · exact keep.read fi (by omega) (by omega)

@[expose] public def view74MoveSetup : Stmt :=
  .seq (copyWordCell dir74N 128) (.seq (copyWordCell 165 129) (order74OpCells .add 130 17 16))

public theorem view74MoveSetup_spec {w n V X Y : ℕ} {m : Mem w} (big : 256 ≤ 2 ^ w)
    (nCell : Holds m 193 n) (vCell : Holds m 165 V) (c16 : Holds m 16 Y) (c17 : Holds m 17 X) :
    MemSpec view74MoveSetup m fun k m' ↦
      Holds m' 128 n ∧ Holds m' 129 V ∧ Holds m' 130 (X + Y) ∧
      FrameOn (fun i ↦ 128 ≤ i ∧ i < 131) m m' ∧ k = 15 := by
  unfold view74MoveSetup
  rw [show dir74N = 193 from rfl]
  mstep copyWordCell_spec nCell
  mstep copyWordCell_spec (by vr_read vCell)
  mlast order74AddCells_spec (by vr_read c17) (by vr_read c16)
  refine ⟨by vr_read, by vr_read, by vr_read, by vr_frame, rfl⟩

public theorem view74MovePhase_spec {n V : ℕ} {m : Mem (wordWidth 96 n)} {xs : List ℕ}
    (hx : xs.length = n) (nCell : Holds m 193 n) (vCell : Holds m 165 V)
    (c16 : Holds m 16 (2 * n)) (c17 : Holds m 17 (regionBase n .labels + 3 * n))
    (vIn : regionBase n .views ≤ V) (vEnd : V + n ≤ regionBase n .views + seg n)
    (words : PositionWords V xs m) :
    MemSpec (.seq view74MoveSetup (moveWordsDown 128)) m fun k m' ↦
      PositionWords (regionBase n .labels + 5 * n) xs m' ∧
      FrameOn (fun i ↦ (128 ≤ i ∧ i < 132) ∨
        (regionBase n .labels + 5 * n ≤ i ∧ i < regionBase n .labels + 6 * n)) m m' ∧
      k ≤ 36 * n + 18 := by
  have low := low_le_seg n
  have big := segments_fit n
  have q := quadratic_le_seg n
  have cap : 6 * n ≤ seg n := by nlinarith
  have hL : regionBase n .labels = 5 * seg n := by simp [regionBase, segBase, Region74.index]
  have hV : regionBase n .views = 8 * seg n := by simp [regionBase, segBase, Region74.index]
  refine MemSpec.bind (view74MoveSetup_spec (by omega) nCell vCell c16 c17) ?_
  rintro k₁ m₁ ⟨h128, h129, h130, f₁, rfl⟩
  refine MemSpec.mono (moveWordsDown_spec (C := 128) (src := V)
    (dst := regionBase n .labels + 5 * n) (len := n)
    (v := fun j ↦ BitVec.ofNat _ (xs.getD j 0)) (by omega) (by omega) (by omega)
    h128 h129
    (by rw [show regionBase n .labels + 5 * n = regionBase n .labels + 3 * n + 2 * n by omega]
        exact h130)
    (fun j hj ↦ by
      have := words j (by omega)
      rw [List.getD_eq_getElem _ _ (by omega), f₁.read (by omega) (by omega)]
      exact this)) ?_
  rintro k m' ⟨out, keep, same, cost⟩
  refine ⟨fun j hj ↦ ?_, ?_, by omega⟩
  · have := out j (by omega)
    rwa [List.getD_eq_getElem _ _ hj] at this
  · intro i fi hW
    by_cases h128' : i < 128
    · rw [same.read fi (by omega) h128']; exact f₁.read fi (by omega)
    · rw [keep.read fi (by omega) (by omega)]; exact f₁.read fi (by omega)

@[expose] public def view74SortSetup : Stmt :=
  .seq (copyWordCell dir74N 128)
  (.seq (subCells 129 128 128)
  (.seq (order74OpCells .add 130 17 16)
  (.seq (copyWordCell 130 131)
  (.seq (order74OpCells .add 132 dir74Clog dir74Clog)
  (.seq (addConstCell 133 (dir74Base .sort) 1)
  (.seq (order74OpCells .add 134 133 128)
  (.seq (addConstCell 134 134 3) (order74OpCells .add 135 165 128))))))))

public theorem view74SortSetup_spec {w n ℓ Lb S V : ℕ} {m : Mem w} (big : 256 ≤ 2 ^ w)
    (nFit : n < 2 ^ w) (nCell : Holds m 193 n) (c16 : Holds m 16 (2 * n))
    (c17 : Holds m 17 (Lb + 3 * n)) (cCell : Holds m 194 ℓ) (sCell : Holds m 231 S)
    (vCell : Holds m 165 V) :
    MemSpec view74SortSetup m fun k m' ↦
      Holds m' 128 n ∧ Holds m' 129 0 ∧ Holds m' 130 (Lb + 5 * n) ∧
      Holds m' 131 (Lb + 5 * n) ∧ Holds m' 132 (2 * ℓ) ∧ Holds m' 133 (S + 1) ∧
      Holds m' 134 (S + 1 + n + 3) ∧ Holds m' 135 (V + n) ∧
      FrameOn (fun i ↦ 128 ≤ i ∧ i < 136) m m' ∧ k = 55 := by
  unfold view74SortSetup
  rw [show dir74N = 193 from rfl, show dir74Clog = 194 from rfl,
    show dir74Base .sort = 231 from rfl]
  mstep copyWordCell_spec nCell
  mstep subCells_spec (by vr_read) (by vr_read)
  mstep order74AddCells_spec (by vr_read c17) (by vr_read c16)
  mstep copyWordCell_spec (by vr_read)
  mstep order74AddCells_spec (by vr_read cCell) (by vr_read cCell)
  mstep addConstCell_spec (k := 1) (by vr_read sCell)
  mstep order74AddCells_spec (by vr_read) (by vr_read)
  mstep addConstCell_spec (k := 3) (by vr_read)
  mlast order74AddCells_spec (by vr_read vCell) (by vr_read)
  refine ⟨by vr_read, by vr_val, by vr_val, by vr_val, by vr_val, by vr_read, by vr_read,
    by vr_read, by vr_frame, rfl⟩

public theorem view74_keysFit {n : ℕ} {lab : ℕ → ℕ} (labFit : ∀ i, i < n → lab i < n) (i : ℕ)
    (hi : i < n) : (lab i * 0 + lab i) * n + i < 2 ^ (2 * Nat.clog 2 (n + 2)) := by
  have hl := labFit i hi
  have hn : n < 2 ^ Nat.clog 2 (n + 2) := by
    have := Nat.le_pow_clog (b := 2) (by norm_num) (n + 2)
    omega
  have h1 : (lab i + 1) * n ≤ n * n := Nat.mul_le_mul_right n hl
  have h2 : n * n ≤ 2 ^ Nat.clog 2 (n + 2) * 2 ^ Nat.clog 2 (n + 2) :=
    Nat.mul_le_mul hn.le hn.le
  rw [show 2 * Nat.clog 2 (n + 2) = Nat.clog 2 (n + 2) + Nat.clog 2 (n + 2) by omega, pow_add,
    Nat.mul_zero, Nat.zero_add]
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

public theorem view74SortPhase_spec {n V : ℕ} {m : Mem (wordWidth 96 n)} {lab : ℕ → ℕ}
    (nCell : Holds m 193 n) (cCell : Holds m 194 (Nat.clog 2 (n + 2)))
    (sCell : Holds m 231 (regionBase n .sort)) (vCell : Holds m 165 V)
    (c16 : Holds m 16 (2 * n)) (c17 : Holds m 17 (regionBase n .labels + 3 * n))
    (vIn : regionBase n .views ≤ V) (vEnd : V + 4 * n ≤ regionBase n .views + seg n)
    (labFit : ∀ i, i < n → lab i < n)
    (labs : ∀ i, i < n → Holds m (regionBase n .labels + 5 * n + i) (lab i)) :
    MemSpec (.seq view74SortSetup (order74SortProgram 128)) m fun k m' ↦
      ∃ ord : List ℕ, IsStableOrder (fun i ↦ lab i * 0 + lab i) n ord ∧
        (∀ r (h : r < ord.length), Holds m' (V + n + r) ord[r] ∧
          Holds m' (V + n + n + ord[r]) r ∧
          Holds m' (V + n + 2 * n + r) (lab ord[r] * 0 + lab ord[r])) ∧
        FrameOn (fun i ↦ i < 142 ∨ (regionBase n .sort ≤ i ∧ i < regionBase n .sort + seg n) ∨
          (V + n ≤ i ∧ i < V + 4 * n)) m m' ∧
        k ≤ 229 * (n + 1) * (2 * Nat.clog 2 (n + 2) + 1) + 55 := by
  have low := low_le_seg n
  have big := segments_fit n
  have q := quadratic_le_seg n
  have cap : 6 * n + 6 ≤ seg n := by nlinarith
  have hL : regionBase n .labels = 5 * seg n := by simp [regionBase, segBase, Region74.index]
  have hS : regionBase n .sort = 7 * seg n := by simp [regionBase, segBase, Region74.index]
  have hV : regionBase n .views = 8 * seg n := by simp [regionBase, segBase, Region74.index]
  have digits : 2 * Nat.clog 2 (n + 2) ≤ wordWidth 96 n := by unfold wordWidth; omega
  refine MemSpec.bind (view74SortSetup_spec (by omega) (by omega) nCell c16 c17 cCell sCell
    vCell) ?_
  rintro k₁ m₁ ⟨h128, h129, h130, h131, h132, h133, h134, h135, f₁, rfl⟩
  have rd (i : ℕ) (fi : i < 2 ^ wordWidth 96 n) (hi : 136 ≤ i) :
      m₁ (BitVec.ofNat _ i) = m (BitVec.ofNat _ i) := f₁.read fi (by omega)
  refine MemSpec.mono (order74Sort_spec (C := 128) (k := n) (s := 0)
    (A := regionBase n .labels + 5 * n) (B := regionBase n .labels + 5 * n)
    (R := 2 * Nat.clog 2 (n + 2)) (a := regionBase n .sort + 1)
    (b := regionBase n .sort + 1 + n + 3) (out := V + n) (hi := lab) (lo := lab)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) digits
    (view74_keysFit labFit) h128 h129 h130 h131 h132 h133 h134 h135
    (fun i h ↦ by rw [rd _ (by omega) (by omega)]; exact labs i h)
    (fun i h ↦ by rw [rd _ (by omega) (by omega)]; exact labs i h)) ?_
  rintro k₂ m₂ ⟨ord, sorted, outs, -, frame, cost⟩
  refine ⟨ord, sorted, outs, ?_, ?_⟩
  · intro i fi hW
    rw [frame i fi (by omega) (by omega) (by omega)]
    exact f₁.read fi (by omega)
  · have e1 : 229 * (n + 1) * (2 * Nat.clog 2 (n + 2) + 1) =
        229 * (n * (2 * Nat.clog 2 (n + 2))) + 229 * n + 229 * (2 * Nat.clog 2 (n + 2)) + 229 := by
      ring
    have e2 : (20 * n + 23) * (2 * Nat.clog 2 (n + 2)) =
        20 * (n * (2 * Nat.clog 2 (n + 2))) + 23 * (2 * Nat.clog 2 (n + 2)) := by ring
    omega

@[expose] public noncomputable def view74Label {n : ℕ} (rows : List (Fin n → Bool)) (i : ℕ) : ℕ :=
  if h : i < n then refineMembershipRows (fun _ ↦ 0) rows ⟨i, h⟩ else 0

public theorem view74Label_fin {n : ℕ} (rows : List (Fin n → Bool)) (x : Fin n) :
    view74Label rows x = refineMembershipRows (fun _ ↦ 0) rows x := by
  simp [view74Label, x.isLt]

public theorem view74Label_lt {n : ℕ} (rows : List (Fin n → Bool)) (i : ℕ) (h : i < n) :
    view74Label rows i < n := by
  rw [show view74Label rows i = view74Label rows (⟨i, h⟩ : Fin n) from rfl, view74Label_fin]
  exact refineMembershipRows_lt (fun x ↦ Nat.zero_lt_of_lt x.isLt) rows _

public theorem view74Label_getElem {n : ℕ} (rows : List (Fin n → Bool)) {i : ℕ}
    (h : i < ((List.finRange n).map (refineMembershipRows (fun _ ↦ 0) rows)).length) :
    ((List.finRange n).map (refineMembershipRows (fun _ ↦ 0) rows))[i] = view74Label rows i := by
  have hi : i < n := by simpa using h
  simp [view74Label, hi]

@[expose] public def view74BuildFinish : Stmt :=
  .seq (.seq view74LabelsHeader (view74LabelsProgram 128))
    (.seq (.seq view74MoveSetup (moveWordsDown 128)) (.seq view74SortSetup (order74SortProgram 128)))

public theorem view74Finish_spec {n F D V Δ : ℕ} {m : Mem (wordWidth 96 n)}
    {blocks : List (List (Fin n → Bool))} {base : ℕ → ℕ} (hF : blocks.length = F)
    (dir : Dir74 m n Δ) (fCell : Holds m 160 F) (dCell : Holds m 163 D) (vCell : Holds m 165 V)
    (descIn : regionBase n .rows ≤ D) (descEnd : D + 2 * F ≤ regionBase n .rows + seg n)
    (rowsIn : ∀ i, i < F → regionBase n .rows ≤ base i)
    (rowsEnd : ∀ i (h : i < blocks.length),
      base i + n * blocks[i].length ≤ regionBase n .rows + seg n)
    (counts : ∀ i (h : i < blocks.length), blocks[i].length ≤ seg n)
    (vIn : regionBase n .views ≤ V) (vEnd : V + 4 * n ≤ regionBase n .views + seg n)
    (descBase : ∀ i, i < F → Holds m (D + 2 * i) (base i))
    (descCount : ∀ i (h : i < blocks.length), Holds m (D + 2 * i + 1) blocks[i].length)
    (rowWords : ∀ i (h : i < blocks.length), SampledMembershipWords m (base i) blocks[i]) :
    MemSpec view74BuildFinish m fun k m' ↦
      PositionWords V ((List.finRange n).map (refineMembershipRows (fun _ ↦ 0) blocks.flatten))
        m' ∧
      (∃ ord : List ℕ, IsStableOrder (fun i ↦ view74Label blocks.flatten i * 0 +
          view74Label blocks.flatten i) n ord ∧
        ∀ r (h : r < ord.length), Holds m' (V + n + r) ord[r] ∧
          Holds m' (V + n + n + ord[r]) r ∧
          Holds m' (V + n + 2 * n + r)
            (view74Label blocks.flatten ord[r] * 0 + view74Label blocks.flatten ord[r])) ∧
      FrameOn (fun i ↦ i < 142 ∨
        (regionBase n .labels ≤ i ∧ i < regionBase n .labels + seg n) ∨
        (regionBase n .sort ≤ i ∧ i < regionBase n .sort + seg n) ∨ (V ≤ i ∧ i < V + 4 * n))
        m m' ∧
      k ≤ (35 * n + 50) * blocks.flatten.length + 33 * F + 77 * n + 170 +
        229 * (n + 1) * (2 * Nat.clog 2 (n + 2) + 1) := by
  have low := low_le_seg n
  have big := segments_fit n
  have q := quadratic_le_seg n
  have cap : 6 * n + 6 ≤ seg n := by nlinarith
  have hL : regionBase n .labels = 5 * seg n := by simp [regionBase, segBase, Region74.index]
  have hS : regionBase n .sort = 7 * seg n := by simp [regionBase, segBase, Region74.index]
  have hV : regionBase n .views = 8 * seg n := by simp [regionBase, segBase, Region74.index]
  obtain ⟨dN, dC, -, -, dB⟩ := dir
  have nCell : Holds m 193 n := dN
  have cCell : Holds m 194 (Nat.clog 2 (n + 2)) := dC
  have lCell : Holds m 229 (regionBase n .labels) := dB .labels
  have sCell : Holds m 231 (regionBase n .sort) := dB .sort
  unfold view74BuildFinish
  refine MemSpec.bind (view74LabelsPhase_spec hF nCell lCell fCell dCell vCell descIn descEnd
    rowsIn rowsEnd counts vIn (by omega) descBase descCount rowWords) ?_
  rintro k₂ m₂ ⟨words, c16, c17, f₂, cost₂⟩
  have r2 (i : ℕ) (fi : i < 2 ^ wordWidth 96 n) (lo : 142 ≤ i) (hi : i < 256) :
      m₂ (BitVec.ofNat _ i) = m (BitVec.ofNat _ i) := f₂.read fi (by omega)
  refine MemSpec.bind (view74MovePhase_spec (by simp)
    (by rw [Holds, r2 193 (by omega) (by omega) (by omega)]; exact nCell)
    (by rw [Holds, r2 165 (by omega) (by omega) (by omega)]; exact vCell)
    c16 c17 vIn (by omega) words) ?_
  rintro k₃ m₃ ⟨moved, f₃, cost₃⟩
  have r3 (i : ℕ) (fi : i < 2 ^ wordWidth 96 n) (lo : 142 ≤ i) (hi : i < 256) :
      m₃ (BitVec.ofNat _ i) = m (BitVec.ofNat _ i) := by
    rw [f₃.read fi (by omega)]; exact r2 i fi lo hi
  refine MemSpec.mono (view74SortPhase_spec (lab := view74Label blocks.flatten)
    (by rw [Holds, r3 193 (by omega) (by omega) (by omega)]; exact nCell)
    (by rw [Holds, r3 194 (by omega) (by omega) (by omega)]; exact cCell)
    (by rw [Holds, r3 231 (by omega) (by omega) (by omega)]; exact sCell)
    (by rw [Holds, r3 165 (by omega) (by omega) (by omega)]; exact vCell)
    (by rw [Holds, f₃.read (by omega) (by omega)]; exact c16)
    (by rw [Holds, f₃.read (by omega) (by omega)]; exact c17)
    vIn vEnd (view74Label_lt blocks.flatten)
    (fun i h ↦ by
      have := moved i (by simpa using h)
      rw [view74Label_getElem] at this
      exact this)) ?_
  rintro k₄ m₄ ⟨ord, sorted, outs, f₄, cost₄⟩
  refine ⟨fun j hj ↦ ?_, ⟨ord, sorted, outs⟩, ?_, by omega⟩
  · have hjn : j < n := by simpa using hj
    rw [f₄.read (by omega) (by omega), f₃.read (by omega) (by omega)]
    exact words j hj
  · exact ((f₂.mono fun i h ↦ by omega).trans (f₃.mono fun i h ↦ by omega)).trans
      (f₄.mono fun i h ↦ by omega)

public theorem view74OrderOut_of_list {w n V : ℕ} {lab : ℕ → ℕ} {m : Mem w} {ord : List ℕ}
    (sorted : IsStableOrder (fun i ↦ lab i * 0 + lab i) n ord)
    (outs : ∀ r (h : r < ord.length), Holds m (V + n + r) ord[r] ∧
      Holds m (V + n + n + ord[r]) r ∧ Holds m (V + n + 2 * n + r) (lab ord[r] * 0 + lab ord[r])) :
    (∀ r : Fin n, Holds m (V + n + (r : ℕ)) (sorted.equiv r : ℕ)) ∧
    (∀ x : Fin n, Holds m (V + 2 * n + (x : ℕ)) (sorted.equiv.symm x : ℕ)) ∧
    (∀ r : Fin n, Holds m (V + 3 * n + (r : ℕ)) (lab (sorted.equiv r : ℕ))) := by
  refine ⟨fun r ↦ ?_, fun x ↦ ?_, fun r ↦ ?_⟩
  · have hr : (r : ℕ) < ord.length := by rw [sorted.length]; exact r.isLt
    rw [sorted.equiv_apply]
    exact (outs r hr).1
  · have hr : ((sorted.equiv.symm x : Fin n) : ℕ) < ord.length := by
      rw [sorted.length]; exact (sorted.equiv.symm x).isLt
    have e : ord[((sorted.equiv.symm x : Fin n) : ℕ)] = (x : ℕ) := by
      rw [← sorted.equiv_apply, Equiv.apply_symm_apply]
    have h := (outs _ hr).2.1
    rw [e, show V + n + n + (x : ℕ) = V + 2 * n + x by omega] at h
    exact h
  · have hr : (r : ℕ) < ord.length := by rw [sorted.length]; exact r.isLt
    have h := (outs r hr).2.2
    rw [Nat.mul_zero, Nat.zero_add, show V + n + 2 * n + (r : ℕ) = V + 3 * n + r by omega] at h
    rw [sorted.equiv_apply]
    exact h

@[expose] public def view74BuildProgram (bfs : Stmt) : Stmt :=
  .seq view74BuildSetup (.seq (whileCell 166 (view74FamilyBody bfs)) view74BuildFinish)

public theorem view74Build_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T)
    {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n} {m : Mem (wordWidth 96 n)}
    (j : Fin ctx.rounds) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (view : RoundPathView) (slots : List (Fin (2 * ctx.σ + 1))) (nodup : slots.Nodup)
    (cover : ∀ s, s ∈ slots ↔ slotFamily ctx.σ s ∈ view.families)
    {FT D P0 V : ℕ} (st : Static74 m ctx L) (ready : Ready n ctx m)
    (bits : View74TableBits ctx raw m) (fam : View74FamilyTable ctx j slots FT m)
    (ftLo : regionBase n .rows ≤ FT) (ftD : FT + 4 * slots.length ≤ D)
    (dP : D + 2 * slots.length ≤ P0)
    (rowsEnd : P0 + n * n * (slots.length + 1) ≤ regionBase n .rows + seg n)
    (vIn : regionBase n .views ≤ V) (vEnd : V + 4 * n ≤ regionBase n .views + seg n)
    (hk : ctx.E - 4 * ctx.Δ + j < 2 ^ wordWidth 96 n)
    (fCell : Holds m 160 slots.length) (ftCell : Holds m 161 FT) (jCell : Holds m 162 j)
    (dCell : Holds m 163 D) (pCell : Holds m 164 P0) (vCell : Holds m 165 V) :
    MemSpec (view74BuildProgram bfs) m fun k m' ↦
      SampleRowList (viewSample ctx.tag (view74Draw ctx j raw) view) (ctx.rowMatrix j)
        (view74Idx ctx j raw slots) (view74Blocks ctx j raw slots).flatten ∧
      PositionWords V ((List.finRange n).map
        (refineMembershipRows (fun _ ↦ 0) (view74Blocks ctx j raw slots).flatten)) m' ∧
      (∀ x y : Fin n,
        refineMembershipRows (fun _ ↦ 0) (view74Blocks ctx j raw slots).flatten x =
            refineMembershipRows (fun _ ↦ 0) (view74Blocks ctx j raw slots).flatten y ↔
          SameSignature (viewSample ctx.tag (view74Draw ctx j raw) view) (ctx.rowMatrix j) x y) ∧
      (∃ (ord : List ℕ) (sorted : IsStableOrder
          (fun i ↦ view74Label (view74Blocks ctx j raw slots).flatten i * 0 +
            view74Label (view74Blocks ctx j raw slots).flatten i) n ord),
        (∀ r : Fin n, Holds m' (V + n + (r : ℕ)) (sorted.equiv r : ℕ)) ∧
        (∀ x : Fin n, Holds m' (V + 2 * n + (x : ℕ)) (sorted.equiv.symm x : ℕ)) ∧
        (∀ r : Fin n, Holds m' (V + 3 * n + (r : ℕ))
          (refineMembershipRows (fun _ ↦ 0) (view74Blocks ctx j raw slots).flatten
            (sorted.equiv r))) ∧
        Respects (viewSample ctx.tag (view74Draw ctx j raw) view)
          (fun i r ↦ ctx.rowMatrix j i (sorted.equiv r)) ∧
        Respects (viewSample ctx.tag (view74Draw ctx j raw) view)
          (fun i r ↦ ctx.rowMatrix j i (sorted.equiv.symm.symm r))) ∧
      Ready n ctx m' ∧ Static74 m' ctx L ∧
      Same 160 166 m m' ∧ Same 176 256 m m' ∧
      FrameOn (fun i ↦ i < 160 ∨ (166 ≤ i ∧ i < 170) ∨ (256 ≤ i ∧ i < seg n) ∨
        (regionBase n .bfsWork ≤ i ∧ i < regionBase n .bfsWork + seg n) ∨
        (regionBase n .labels ≤ i ∧ i < regionBase n .labels + seg n) ∨
        (D ≤ i ∧ i < D + 2 * slots.length) ∨
        (P0 ≤ i ∧ i < P0 + n * (view74Blocks ctx j raw slots).flatten.length) ∨
        (regionBase n .sort ≤ i ∧ i < regionBase n .sort + seg n) ∨
        (V ≤ i ∧ i < V + 4 * n)) m m' ∧
      k ≤ (view74Blocks ctx j raw slots).flatten.length * rowSteps T 153 n +
        (35 * n + 50) * (view74Blocks ctx j raw slots).flatten.length +
        200 * (n + 1) * (slots.length + 1) + 229 * (n + 1) * (2 * Nat.clog 2 (n + 2) + 1) := by
  obtain ⟨bI, bT, bS, bB, bL⟩ := static74_bases n
  have hR : regionBase n .rows = 6 * seg n := by simp [regionBase, segBase, Region74.index]
  have hSo : regionBase n .sort = 7 * seg n := by simp [regionBase, segBase, Region74.index]
  have hV : regionBase n .views = 8 * seg n := by simp [regionBase, segBase, Region74.index]
  have low := low_le_seg n
  have big := segments_fit n
  have tot := view74Blocks_total_le ctx j raw slots
  obtain ⟨-, totEnd⟩ := view74_pre_bound tot rowsEnd 0
  have r0 : Holds m 202 (ctx.E - 4 * ctx.Δ) := st.dirs.r0
  unfold view74BuildProgram
  refine MemSpec.bind (view74BuildSetup_spec (by omega) fCell ftCell jCell dCell pCell r0) ?_
  rintro k₁ m₀ ⟨s166, s167, s168, s169, s130, f₀, rfl⟩
  have kk0 := view74_keep hbfs st ready f₀ fun i h ↦ by omega
  have rd0 (i : ℕ) (fi : i < 2 ^ wordWidth 96 n) (hi : 170 ≤ i) :
      m₀ (BitVec.ofNat _ i) = m (BitVec.ofNat _ i) := f₀.read fi (by omega)
  have start : View74LoopInv Ready ctx L m₀ j raw slots FT D P0 0 m₀ := by
    refine ⟨Nat.zero_le _, by simpa using s166, by simpa using s167, by simpa using s168, ?_,
      s130, kk0.2, kk0.1, FrameOn.refl _ _, fun f hf h ↦ absurd h (Nat.not_lt_zero f)⟩
    rw [blocksPre_zero, Nat.mul_zero, Nat.add_zero]
    exact s169
  obtain ⟨tableFit, table⟩ := bits
  have bits0 : View74TableBits ctx raw m₀ := ⟨tableFit, fun q ↦ by
    have := q.isLt
    rw [rd0 _ (by omega) (by omega)]
    exact table q⟩
  have fam0 : View74FamilyTable ctx j slots FT m₀ := fun f h ↦ by
    obtain ⟨a0, a1, a2, a3⟩ := fam f h
    exact ⟨by rw [Holds, rd0 _ (by omega) (by omega)]; exact a0,
      by rw [rd0 _ (by omega) (by omega)]; exact a1,
      by rw [Holds, rd0 _ (by omega) (by omega)]; exact a2,
      by rw [Holds, rd0 _ (by omega) (by omega)]; exact a3⟩
  refine MemSpec.bind (view74FamilyLoop_spec hbfs j raw slots bits0 fam0 ftLo ftD dP rowsEnd hk
    start) ?_
  rintro k₂ m₁ ⟨inv, cost₂⟩
  obtain ⟨-, -, -, -, -, -, ready₁, st₁, fr₁, done⟩ := inv
  have rd1 (i : ℕ) (fi : i < 2 ^ wordWidth 96 n) (lo : 170 ≤ i) (hi : i < 256) :
      m₁ (BitVec.ofNat _ i) = m (BitVec.ofNat _ i) := by
    rw [fr₁.read fi (by unfold view74LoopW; omega)]; exact rd0 i fi lo
  have rd1' (i : ℕ) (fi : i < 2 ^ wordWidth 96 n) (lo : 160 ≤ i) (hi : i < 166) :
      m₁ (BitVec.ofNat _ i) = m (BitVec.ofNat _ i) := by
    rw [fr₁.read fi (by unfold view74LoopW; omega)]; exact f₀.read fi (by omega)
  have hlenB := view74Blocks_length ctx j raw slots
  refine MemSpec.mono (view74Finish_spec (F := slots.length) (D := D) (V := V)
    (blocks := view74Blocks ctx j raw slots)
    (base := fun f ↦ P0 + n * blocksPre (view74Blocks ctx j raw slots) f) hlenB st₁.dirs.dir
    (by rw [Holds, rd1' 160 (by omega) (by omega) (by omega)]; exact fCell)
    (by rw [Holds, rd1' 163 (by omega) (by omega) (by omega)]; exact dCell)
    (by rw [Holds, rd1' 165 (by omega) (by omega) (by omega)]; exact vCell)
    (by omega) (by omega) (fun i h ↦ by omega)
    (fun i h ↦ by
      have := (view74_block_bound (view74Blocks ctx j raw slots) h).1
      have := (view74_block_bound (view74Blocks ctx j raw slots) h).2
      omega)
    (fun i h ↦ by
      rw [view74Blocks_getElem, List.length_map]
      have := familyIdx_length_le (view74Draw ctx j raw) (slots[i]'(by omega))
      omega)
    vIn vEnd
    (fun i h ↦ (done i (by omega) (by omega)).1)
    (fun i h ↦ (done i h (by omega)).2.1)
    (fun i h ↦ (done i h (by omega)).2.2)) ?_
  rintro k₃ m' ⟨labs, ⟨ord, sorted, outs⟩, f₃, cost₃⟩
  have rowsOk := view74Blocks_sampleRowList ctx j raw view nodup cover
  obtain ⟨o1, o2, o3⟩ := view74OrderOut_of_list sorted outs
  have keyEq : ∀ x : Fin n,
      (fun i ↦ view74Label (view74Blocks ctx j raw slots).flatten i * 0 +
        view74Label (view74Blocks ctx j raw slots).flatten i) x.val =
      refineMembershipRows (fun _ ↦ 0) (view74Blocks ctx j raw slots).flatten x := by
    intro x
    simp only [view74Label_fin, Nat.mul_zero, Nat.zero_add]
  have resp := view74Order_respects ctx.tag (view74Draw ctx j raw) view (ctx.rowMatrix j)
    rowsOk keyEq sorted
  have kk3 := view74_keep hbfs st₁ ready₁ f₃ fun i h ↦ by omega
  have frame : FrameOn (fun i ↦ i < 160 ∨ (166 ≤ i ∧ i < 170) ∨ (256 ≤ i ∧ i < seg n) ∨
        (regionBase n .bfsWork ≤ i ∧ i < regionBase n .bfsWork + seg n) ∨
        (regionBase n .labels ≤ i ∧ i < regionBase n .labels + seg n) ∨
        (D ≤ i ∧ i < D + 2 * slots.length) ∨
        (P0 ≤ i ∧ i < P0 + n * (view74Blocks ctx j raw slots).flatten.length) ∨
        (regionBase n .sort ≤ i ∧ i < regionBase n .sort + seg n) ∨
        (V ≤ i ∧ i < V + 4 * n)) m m' :=
    ((f₀.mono fun i h ↦ by omega).trans
      (fr₁.mono fun i h ↦ by unfold view74LoopW at h; omega)).trans (f₃.mono fun i h ↦ by omega)
  refine ⟨rowsOk, labs,
    fun x y ↦ view74Labels_eq_iff_sameSignature ctx.tag (view74Draw ctx j raw) view
      (ctx.rowMatrix j) rowsOk x y,
    ⟨ord, sorted, o1, o2, fun r ↦ by rw [← view74Label_fin]; exact o3 r, resp.1, resp.2⟩,
    kk3.2, kk3.1, frame.same fun i lo hi ↦ by omega, frame.same fun i lo hi ↦ by omega, frame,
    ?_⟩
  have e1 : 200 * (n + 1) * (slots.length + 1) =
      200 * (n * slots.length) + 200 * n + 200 * slots.length + 200 := by ring
  have e2 : (34 * n + 100) * slots.length = 34 * (n * slots.length) + 100 * slots.length := by
    ring
  omega

#print axioms SampleRowList.flatMap
#print axioms viewSample_slots
#print axioms view74Blocks_sampleRowList
#print axioms familyIdx_length_le
#print axioms view74Blocks_length
#print axioms view74Blocks_getElem
#print axioms view74Blocks_total_le
#print axioms blocksPre_succ
#print axioms blocksPre_le_total
#print axioms blocksPre_mono
#print axioms blocksPre_zero
#print axioms blocksPre_length
#print axioms blocks_cost_sum
#print axioms view74_keep
#print axioms view74_keep_update
#print axioms view74FamilyLoad_spec
#print axioms view74FamilyStore_spec
#print axioms view74FamilyBody_spec
#print axioms view74_pre_bound
#print axioms view74_block_bound
#print axioms view74_block_mono
#print axioms view74LoopStep_spec
#print axioms view74FamilyLoop_spec
#print axioms view74BuildSetup_spec
#print axioms view74LabelsHeader_spec
#print axioms view74LabelsPhase_spec
#print axioms view74MoveSetup_spec
#print axioms view74MovePhase_spec
#print axioms view74SortSetup_spec
#print axioms view74_keysFit
#print axioms view74SortPhase_spec
#print axioms view74Label_fin
#print axioms view74Label_lt
#print axioms view74Label_getElem
#print axioms view74Finish_spec
#print axioms view74OrderOut_of_list
#print axioms view74Build_spec

end BaselineAudit
