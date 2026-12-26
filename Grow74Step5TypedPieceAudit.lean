module

public import Grow74Step5TypedRamAudit

namespace BaselineAudit
open UDG.Ram

section lists
variable {n : ℕ} (L : StaticData74 n)

@[expose] public def q5Pos74 (p : Fin L.count) (i : ℕ) : Option (Fin n) :=
  if h : L.pieceStart p + i < n then
    (if L.member ⟨L.pieceStart p + i, h⟩ ∈ L.bd then none
      else some (L.member ⟨L.pieceStart p + i, h⟩))
  else none

@[expose] public def q5PieceInterior74 (p : Fin L.count) (i : ℕ) : List (Fin n) :=
  (List.range i).filterMap (q5Pos74 L p)

@[expose] public def q5GroupInt74 (p : Fin L.count) (x : ℕ) : List (Fin n) :=
  if h : L.pieceGrpStart p + x < L.G then q5Interior L ⟨_, h⟩ (L.groupSize ⟨_, h⟩) else []

public theorem q5PieceInterior74_add (p : Fin L.count) (i j : ℕ) :
    q5PieceInterior74 L p (i + j) =
      q5PieceInterior74 L p i ++ ((List.range j).map (i + ·)).filterMap (q5Pos74 L p) := by
  unfold q5PieceInterior74
  rw [List.range_add, List.filterMap_append]

public theorem q5PieceInterior74_succ (p : Fin L.count) (i : ℕ) :
    q5PieceInterior74 L p (i + 1) = q5PieceInterior74 L p i ++ (q5Pos74 L p i).toList := by
  unfold q5PieceInterior74
  rw [List.range_succ, List.filterMap_append]
  cases h : q5Pos74 L p i <;> simp [h]

public theorem q5PieceInterior74_length_le (p : Fin L.count) (i : ℕ) :
    (q5PieceInterior74 L p i).length ≤ i := by
  unfold q5PieceInterior74
  exact (List.length_filterMap_le _ _).trans (by simp)

public theorem q5PieceInterior74_take {p : Fin L.count} {i N : ℕ} (h : i ≤ N) :
    (q5PieceInterior74 L p N).take (q5PieceInterior74 L p i).length = q5PieceInterior74 L p i := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [q5PieceInterior74_add]
  exact List.take_left' rfl

public theorem q5PieceInterior74_getElem? {p : Fin L.count} {i N : ℕ} (h : i < N) {v : Fin n}
    (hv : q5Pos74 L p i = some v) :
    (q5PieceInterior74 L p N)[(q5PieceInterior74 L p i).length]? = some v := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ N from h)
  rw [q5PieceInterior74_add, q5PieceInterior74_succ, hv]
  simp

public theorem q5Pos74_some {p : Fin L.count} {i : ℕ} {v : Fin n} (h : q5Pos74 L p i = some v) :
    ∃ hlt : L.pieceStart p + i < n, v = L.member ⟨L.pieceStart p + i, hlt⟩ ∧ v ∉ L.bd := by
  unfold q5Pos74 at h
  split at h
  next hlt =>
    split at h
    next => exact absurd h (by simp)
    next hb =>
      refine ⟨hlt, (Option.some.inj h).symm, ?_⟩
      rw [← Option.some.inj h]; exact hb
  next => exact absurd h (by simp)

public theorem q5_sum_pos74 (p : Fin L.count) (out : Fin n → List (ℕ × ℕ)) (k : ℕ) :
    (((List.range k).map fun i ↦ (q5Pos74 L p i).elim [] out).map List.length).sum =
      (((q5PieceInterior74 L p k).map out).map List.length).sum := by
  induction k with
  | zero => simp [q5PieceInterior74]
  | succ k ih =>
    rw [q5PieceInterior74_succ, List.range_succ]
    simp only [List.map_append, List.map_map, List.sum_append] at ih ⊢
    rw [ih]
    cases h : q5Pos74 L p k <;> simp [h]

public theorem q5_runsBefore_pos74 (p : Fin L.count) (out : Fin n → List (ℕ × ℕ)) {k N : ℕ}
    (h : k ≤ N) :
    runsBefore ((List.range N).map fun i ↦ (q5Pos74 L p i).elim [] out) k =
      runsBefore ((q5PieceInterior74 L p N).map out) (q5PieceInterior74 L p k).length := by
  unfold runsBefore
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  have e1 : ((List.range (k + j)).map fun i ↦ (q5Pos74 L p i).elim [] out).take k =
      (List.range k).map fun i ↦ (q5Pos74 L p i).elim [] out := by
    rw [List.range_add, List.map_append]
    exact List.take_left' (by simp)
  have e2 : ((q5PieceInterior74 L p (k + j)).map out).take (q5PieceInterior74 L p k).length =
      (q5PieceInterior74 L p k).map out := by
    rw [← List.map_take, q5PieceInterior74_take L (Nat.le_add_right k j)]
  rw [e1, e2, q5_sum_pos74]

public theorem q5_pieceRows_pos74 (p : Fin L.count) (out : Fin n → List (ℕ × ℕ)) :
    L.pieceRows74 p (fun v ↦ if v ∈ L.bd then [] else out v) =
      (List.range (L.piece p).card).map fun i ↦ (q5Pos74 L p i).elim [] out := by
  unfold StaticData74.pieceRows74
  refine List.map_congr_left fun i _ ↦ ?_
  unfold q5Pos74
  split_ifs <;> simp_all

variable {L}

public theorem mem_q5PieceInterior74 {point : Fin n → ℝ × ℝ} {Δ : ℕ} (hv : L.Valid point Δ)
    (p : Fin L.count) (s : Fin n) :
    s ∈ q5PieceInterior74 L p (L.piece p).card ↔ L.pieceOf s = p ∧ s ∉ L.bd := by
  unfold q5PieceInterior74
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, hs⟩
    obtain ⟨hlt, rfl, hb⟩ := q5Pos74_some L hs
    refine ⟨(hv.member_pieceOf_eq_iff p _).mpr ⟨by simp, by simp; simp at hi; omega⟩, hb⟩
  · rintro ⟨hp, hb⟩
    have e := (hv.member_pieceOf_eq_iff p (L.member.symm s)).mp (by simpa using hp)
    refine ⟨(L.member.symm s : ℕ) - L.pieceStart p, List.mem_range.mpr (by omega), ?_⟩
    have hlt : L.pieceStart p + ((L.member.symm s : ℕ) - L.pieceStart p) < n := by
      have := (L.member.symm s).isLt; omega
    have hm : L.member ⟨L.pieceStart p + ((L.member.symm s : ℕ) - L.pieceStart p), hlt⟩ = s := by
      rw [show (⟨L.pieceStart p + ((L.member.symm s : ℕ) - L.pieceStart p), hlt⟩ : Fin n) =
        L.member.symm s from Fin.ext (by simp; omega)]
      simp
    unfold q5Pos74
    rw [dif_pos hlt, hm, if_neg hb]

public theorem mem_q5Interior_iff {point : Fin n → ℝ × ℝ} {Δ : ℕ} (hv : L.Valid point Δ)
    (g : Fin L.G) (s : Fin n) :
    s ∈ q5Interior L g (L.groupSize g) ↔ L.grpOf s = g ∧ s ∉ L.bd := by
  refine ⟨q5Interior_grp hv, ?_⟩
  rintro ⟨hg, hb⟩
  have e := (hv.member_grpOf_eq_iff g (L.member.symm s)).mp (by simpa using hg)
  unfold q5Interior
  rw [List.mem_filterMap]
  refine ⟨(L.member.symm s : ℕ) - L.groupStart g, List.mem_range.mpr (by omega), ?_⟩
  have hlt : L.groupStart g + ((L.member.symm s : ℕ) - L.groupStart g) < n := by
    have := (L.member.symm s).isLt; omega
  exact q5Pick_some L hlt (by
    rw [show (⟨L.groupStart g + ((L.member.symm s : ℕ) - L.groupStart g), hlt⟩ : Fin n) =
      L.member.symm s from Fin.ext (by simp; omega)]
    simp) hb

public theorem mem_q5GroupInts {point : Fin n → ℝ × ℝ} {Δ : ℕ} (hv : L.Valid point Δ)
    (p : Fin L.count) (s : Fin n) :
    s ∈ ((List.range (L.pieceGrpCount p)).map (q5GroupInt74 L p)).flatten ↔
      L.pieceOf s = p ∧ s ∉ L.bd := by
  have gLe := hv.pieceGrp_le p
  simp only [List.mem_flatten, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨l, ⟨x, hx, rfl⟩, hs⟩
    unfold q5GroupInt74 at hs
    rw [dif_pos (by omega)] at hs
    obtain ⟨hg, hb⟩ := (mem_q5Interior_iff hv _ s).mp hs
    exact ⟨(hv.group_piece_forall_iff p _).mpr ⟨by simp, by simp; omega⟩ s hg, hb⟩
  · rintro ⟨hp, hb⟩
    have e := (hv.group_piece_iff p (L.grpOf s)).mp ⟨s, rfl, hp⟩
    refine ⟨_, ⟨(L.grpOf s : ℕ) - L.pieceGrpStart p, by omega, rfl⟩, ?_⟩
    unfold q5GroupInt74
    rw [dif_pos (by omega)]
    refine (mem_q5Interior_iff hv _ s).mpr ⟨Fin.ext ?_, hb⟩
    simp; omega

@[expose] public def q5PosLt74 (L : StaticData74 n) (a b : Fin n) : Prop :=
  (L.member.symm a : ℕ) < L.member.symm b

public theorem q5PieceInterior74_pairwise (p : Fin L.count) (N : ℕ) :
    (q5PieceInterior74 L p N).Pairwise (q5PosLt74 L) := by
  unfold q5PieceInterior74
  rw [List.pairwise_filterMap]
  refine List.pairwise_lt_range.imp fun {a b} hab x hx y hy ↦ ?_
  obtain ⟨h1, rfl, -⟩ := q5Pos74_some L hx
  obtain ⟨h2, rfl, -⟩ := q5Pos74_some L hy
  unfold q5PosLt74
  simp; omega

public theorem q5Interior_pairwise (g : Fin L.G) (T : ℕ) :
    (q5Interior L g T).Pairwise (q5PosLt74 L) := by
  unfold q5Interior
  rw [List.pairwise_filterMap]
  refine List.pairwise_lt_range.imp fun {a b} hab x hx y hy ↦ ?_
  obtain ⟨h1, rfl, -⟩ := q5Pick_mem L hx
  obtain ⟨h2, rfl, -⟩ := q5Pick_mem L hy
  unfold q5PosLt74
  simp; omega

public theorem q5GroupInts_pairwise {point : Fin n → ℝ × ℝ} {Δ : ℕ} (hv : L.Valid point Δ)
    (p : Fin L.count) :
    ((List.range (L.pieceGrpCount p)).map (q5GroupInt74 L p)).flatten.Pairwise (q5PosLt74 L) := by
  rw [List.pairwise_flatten]
  refine ⟨?_, ?_⟩
  · intro l hl
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hl
    unfold q5GroupInt74
    split_ifs
    · exact q5Interior_pairwise _ _
    · exact List.Pairwise.nil
  · rw [List.pairwise_map]
    refine List.pairwise_lt_range.imp fun {x y} hxy a ha b hb ↦ ?_
    unfold q5GroupInt74 at ha hb
    split_ifs at ha with h1
    swap
    · simp at ha
    split_ifs at hb with h2
    swap
    · simp at hb
    have ga := (q5Interior_grp hv ha).1
    have gb := (q5Interior_grp hv hb).1
    unfold q5PosLt74
    by_contra hc
    have mono := hv.grp_sorted (show L.member.symm b ≤ L.member.symm a from
      Fin.le_def.mpr (by omega))
    simp only [Function.comp, Equiv.apply_symm_apply, ga, gb, Fin.le_def] at mono
    omega

public theorem q5_groupInts_eq {point : Fin n → ℝ × ℝ} {Δ : ℕ} (hv : L.Valid point Δ)
    (p : Fin L.count) :
    ((List.range (L.pieceGrpCount p)).map (q5GroupInt74 L p)).flatten =
      q5PieceInterior74 L p (L.piece p).card := by
  have : Std.Irrefl (q5PosLt74 L) := ⟨fun a h ↦ lt_irrefl _ h⟩
  have : Std.Antisymm (q5PosLt74 L) := ⟨fun a b h1 h2 ↦ absurd (h1.trans h2) (lt_irrefl _)⟩
  exact (q5GroupInts_pairwise hv p).eq_of_mem_iff (q5PieceInterior74_pairwise p _)
    fun s ↦ by rw [mem_q5GroupInts hv, mem_q5PieceInterior74 hv]

public theorem q5PieceInterior74_nodup (p : Fin L.count) (N : ℕ) :
    (q5PieceInterior74 L p N).Nodup :=
  (q5PieceInterior74_pairwise p N).imp fun {a b} h e ↦ by subst e; exact lt_irrefl _ h

public theorem q5_forall₂_fun {β : Type*} {R : Fin n → β → Prop} (d : β) :
    ∀ {l : List (Fin n)} {F : List β}, l.Nodup → List.Forall₂ R l F →
      ∃ out : Fin n → β, F = l.map out ∧ ∀ s ∈ l, R s (out s)
  | [], [], _, .nil => ⟨fun _ ↦ d, rfl, by simp⟩
  | a :: as, b :: bs, nd, .cons hab rest => by
    obtain ⟨out, e, h⟩ := q5_forall₂_fun d (List.nodup_cons.mp nd).2 rest
    have na := (List.nodup_cons.mp nd).1
    refine ⟨fun v ↦ if v = a then b else out v, ?_, ?_⟩
    · have e2 : as.map (fun v ↦ if v = a then b else out v) = as.map out :=
        List.map_congr_left fun v hv ↦ if_neg (fun hva : v = a ↦ na (hva ▸ hv))
      rw [List.map_cons, e2, e, if_pos rfl]
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs'
      · show R s (if s = s then b else out s)
        rw [if_pos rfl]; exact hab
      · show R s (if s = a then b else out s)
        rw [if_neg (fun hsa : s = a ↦ na (hsa ▸ hs'))]; exact h s hs'

public theorem q5_pieceRows_mem {point : Fin n → ℝ × ℝ} {Δ : ℕ} (hv : L.Valid point Δ)
    {p : Fin L.count} {row : Fin n → List (ℕ × ℕ)} {r : List (ℕ × ℕ)}
    (h : r ∈ L.pieceRows74 p row) : r = [] ∨ ∃ v, L.pieceOf v = p ∧ r = row v := by
  unfold StaticData74.pieceRows74 at h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
  have hi' := List.mem_range.mp hi
  split_ifs with hlt
  · exact Or.inr ⟨_, (hv.member_pieceOf_eq_iff p _).mpr ⟨by simp, by simp; omega⟩, rfl⟩
  · exact Or.inl rfl

end lists

@[expose] public def q5HdrTest74 : Stmt := iteCell 158 (subConstCell 153 153 1) skipStmt

@[expose] public def q5HdrBody74 : Stmt :=
  .seq (derefWordCell 153 0 156) (.seq (storeWordDeref 156 154 0)
  (.seq (derefWordCell 155 15 157) (.seq (bumpCell 158 159 157 1)
  (.seq (derefWordCell 158 16 158) (.seq q5HdrTest74
  (.seq (subConstCell 154 154 1) (.seq (subConstCell 155 155 1) (subConstCell 152 152 1))))))))

@[expose] public def q5HdrSetup74 : Stmt :=
  .seq (copyWordCell 164 152) (.seq (bumpCell 154 163 164 1) (.seq (bumpCell 153 163 165 1)
  (.seq (addConstCell 158 193 1) (.seq (bumpCell 159 227 158 2) (.seq (bumpCell 157 227 158 7)
  (.seq (bumpCell 157 157 173 1) (.seq (derefWordCell 157 16 157) (.seq (bumpCell 155 227 158 3)
  (.seq (bumpCell 155 155 157 1) (bumpCell 155 155 164 1))))))))))

@[expose] public def q5HdrPass74 : Stmt := .seq q5HdrSetup74 (whileCell 152 q5HdrBody74)

public theorem q5HdrTest74_spec {w : ℕ} {m : Mem w} {b c : ℕ} (two : 256 < 2 ^ w)
    (bLt : b < 2 ^ w) (c158 : Holds m 158 b) (c153 : Holds m 153 c) (hc : b = 0 → 1 ≤ c) :
    MemSpec q5HdrTest74 m fun k m' ↦
      Holds m' 153 (if b = 0 then c - 1 else c) ∧
      (∀ x, x < 2 ^ w → x ≠ 153 → m' (BitVec.ofNat w x) = m (BitVec.ofNat w x)) ∧ k ≤ 10 := by
  unfold q5HdrTest74
  by_cases hb : b = 0
  · subst hb
    refine MemSpec.iteCell_zero (by simpa using c158) ?_
    refine MemSpec.mono (subConstCell_spec (dst := 153) (aSlot := 153) (k := 1) (a := c) c153
      (le := hc rfl)) ?_
    rintro k m' ⟨rfl, rfl⟩
    refine ⟨by rw [if_pos rfl]; q5_read, fun x fx hx ↦ cellUpdate_other _ _ fx (by omega) hx,
      by omega⟩
  · refine MemSpec.iteCell_nonzero (v := BitVec.ofNat w b) c158
      (ofNat_word_ne_zero (by omega) bLt) ?_
    refine MemSpec.mono (skipStmt_spec m) ?_
    rintro k m' ⟨rfl, rfl⟩
    exact ⟨by rw [if_neg hb]; exact c153, fun _ _ _ ↦ rfl, by omega⟩

section hdr
variable {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}

@[expose] public def Q5HdrInv74 (m0 : Mem (wordWidth 96 n)) (L : StaticData74 n)
    (p : Fin L.count) (bT : ℕ) (H : ℕ → ℕ) (i : ℕ) (m : Mem (wordWidth 96 n)) (a : ℕ) : Prop :=
  i ≤ (L.piece p).card ∧ Holds m 152 i ∧
  Holds m 153 (bT + (q5PieceInterior74 L p i).length) ∧ Holds m 154 (bT + i) ∧
  Holds m 155 (3 * seg n + 3 * (n + 1) + L.pieceStart p + i) ∧
  Holds m 159 (3 * seg n + 2 * (n + 1)) ∧
  (∀ k ≤ (q5PieceInterior74 L p i).length, Holds m (bT + k) (H k)) ∧
  (∀ k, i < k → k ≤ (L.piece p).card →
    Holds m (bT + k) (H (q5PieceInterior74 L p k).length)) ∧
  FrameOn (fun x ↦ (152 ≤ x ∧ x < 160) ∨ (bT < x ∧ x ≤ bT + (L.piece p).card)) m0 m ∧
  a + 68 * i ≤ 68 * (L.piece p).card

public theorem q5HdrBody74_step {m0 : Mem (wordWidth 96 n)} (st0 : Static74 m0 ctx L)
    {p : Fin L.count} {bT : ℕ} {H : ℕ → ℕ} (bLow : regionBase n .bfsWork ≤ bT)
    (bFit : bT + n < 2 ^ wordWidth 96 n) {i : ℕ} {m : Mem (wordWidth 96 n)} {a : ℕ}
    (inv : Q5HdrInv74 m0 L p bT H (i + 1) m a) :
    MemSpec q5HdrBody74 m fun k m' ↦ Q5HdrInv74 m0 L p bT H i m' (a + k + 4) := by
  obtain ⟨-, -, bS, bB, -⟩ := static74_bases n
  have fitW := segments_fit n
  have low := low_le_seg n
  have quad := quadratic_le_seg n
  have lin : 8 * n + 64 ≤ seg n := by nlinarith
  obtain ⟨hi, c152, c153, c154, c155, c159, old, new, fr, clk⟩ := inv
  have hP := L.pieceStart_add_card_le p
  have hlt : L.pieceStart p + i < n := by omega
  have cle := q5PieceInterior74_length_le L p i
  have csucc := q5PieceInterior74_succ L p i
  have csuccLe : (q5PieceInterior74 L p (i + 1)).length ≤ i + 1 :=
    q5PieceInterior74_length_le L p (i + 1)
  obtain ⟨v, hv⟩ : ∃ v, v = L.member ⟨L.pieceStart p + i, hlt⟩ := ⟨_, rfl⟩
  have vlt : (v : ℕ) < n := v.isLt
  have bdLe : L.bdIndexSucc v ≤ n := (q5_bdIndexSucc_le L v).trans st0.valid.B_le
  have rd0 : ∀ x val, Holds m0 x val → x < 2 ^ wordWidth 96 n → x < 152 → Holds m x val := by
    intro x val h fx lx
    rw [Holds, fr.read fx (by beta_reduce; omega)]; exact h
  have rd0' : ∀ x val, Holds m0 x val → x < 2 ^ wordWidth 96 n → 160 ≤ x → x ≤ bT →
      Holds m x val := by
    intro x val h fx lx ux
    rw [Holds, fr.read fx (by beta_reduce; omega)]; exact h
  have hmem : Holds m (3 * seg n + 3 * (n + 1) + L.pieceStart p + (i + 1) + 15) v := by
    have h0 := st0.member ⟨L.pieceStart p + i, hlt⟩
    rw [bS] at h0
    unfold stVec at h0
    rw [← hv] at h0
    refine rd0' _ _ ?_ (by omega) (by omega) (by omega)
    rw [show 3 * seg n + 3 * (n + 1) + L.pieceStart p + (i + 1) + 15 =
      3 * seg n + (16 + 3 * (n + 1)) + (L.pieceStart p + i) by ring]
    exact h0
  have hbd : Holds m (3 * seg n + 2 * (n + 1) + v + 16) (L.bdIndexSucc v) := by
    have h0 := st0.bdIdx v
    rw [bS] at h0
    unfold stVec at h0
    refine rd0' _ _ ?_ (by omega) (by omega) (by omega)
    rw [show 3 * seg n + 2 * (n + 1) + (v : ℕ) + 16 = 3 * seg n + (16 + 2 * (n + 1)) + v by ring]
    exact h0
  have biff : v ∈ L.bd ↔ 0 < L.bdIndexSucc v := (st0.read_bdIdx v).2
  have hpos : q5Pos74 L p i = if v ∈ L.bd then none else some v := by
    unfold q5Pos74; rw [dif_pos hlt, ← hv]
  have o1 : Holds m (bT + (q5PieceInterior74 L p (i + 1)).length + 0)
      (H (q5PieceInterior74 L p (i + 1)).length) := by
    rw [Nat.add_zero]; exact old _ le_rfl
  have c154' : Holds m 154 (bT + i + 1) := by rw [Nat.add_assoc]; exact c154
  have c155' : Holds m 155 (3 * seg n + 3 * (n + 1) + L.pieceStart p + i + 1) := by
    rw [Nat.add_assoc _ i 1]; exact c155
  unfold q5HdrBody74
  mstep derefWordCell_spec (ptrSlot := 153) (off := 0) (dst := 156)
    (p := bT + (q5PieceInterior74 L p (i + 1)).length) c153 o1
  mstep storeWordDeref_spec (src := 156) (ptrSlot := 154) (off := 0) (p := bT + (i + 1))
    (by cell_read) (by cell_read)
  mstep derefWordCell_spec (ptrSlot := 155) (off := 15) (dst := 157)
    (p := 3 * seg n + 3 * (n + 1) + L.pieceStart p + (i + 1)) (by cell_read) (by cell_read)
  mstep bumpCell_spec (dst := 158) (aSlot := 159) (bSlot := 157) (mult := 1)
    (a := 3 * seg n + 2 * (n + 1)) (b := v) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (ptrSlot := 158) (off := 16) (dst := 158)
    (p := 3 * seg n + 2 * (n + 1) + 1 * v) (by cell_read) (by cell_read)
  refine MemSpec.bind (q5HdrTest74_spec (b := L.bdIndexSucc v)
    (c := bT + (q5PieceInterior74 L p (i + 1)).length) (by omega) (by omega) (by q5_read)
    (by q5_read) ?_) ?_
  · intro h0
    have : v ∉ L.bd := fun h ↦ by have := biff.mp h; omega
    rw [csucc, hpos, if_neg this]; simp only [Option.toList_some, List.length_append, List.length_singleton]; omega
  rintro k₆ m₆ ⟨c153', keep6, k6⟩
  have c153'' : Holds m₆ 153 (bT + (q5PieceInterior74 L p i).length) := by
    by_cases hb : v ∈ L.bd
    · have : ¬ L.bdIndexSucc v = 0 := by have := biff.mp hb; omega
      rw [if_neg this, csucc, hpos, if_pos hb] at c153'
      simpa using c153'
    · have : L.bdIndexSucc v = 0 := by
        by_contra h; exact hb (biff.mpr (by omega))
      rw [if_pos this, csucc, hpos, if_neg hb] at c153'
      simpa using c153'
  have fr6 : FrameOn (fun x ↦ (152 ≤ x ∧ x < 160) ∨ (bT < x ∧ x ≤ bT + (L.piece p).card)) m0
      m₆ := by
    intro x fx nx
    beta_reduce at nx
    rw [keep6 x fx (by omega)]
    simp (disch := omega) only [cellUpdate_other, Nat.add_zero]
    exact fr.read fx (by beta_reduce; omega)
  mstep subConstCell_spec (dst := 154) (aSlot := 154) (k := 1) (a := bT + i + 1)
    (by cell_read [keep6])
  mstep subConstCell_spec (dst := 155) (aSlot := 155) (k := 1)
    (a := 3 * seg n + 3 * (n + 1) + L.pieceStart p + i + 1) (by cell_read [keep6])
  mlast subConstCell_spec (dst := 152) (aSlot := 152) (k := 1) (a := i + 1) (by cell_read [keep6])
  refine ⟨by omega, by q5_read [Nat.add_sub_cancel], by q5_read, by q5_read [Nat.add_sub_cancel],
    by q5_read [Nat.add_sub_cancel], by q5_read [keep6], ?_, ?_, ?_, by omega⟩
  · intro k hk
    have := old k (by rw [csucc, List.length_append]; omega)
    q5_read [keep6]
  · intro k hk1 hk2
    by_cases e : k = i + 1
    · subst e
      q5_read [keep6]
    · have := new k (by omega) hk2
      q5_read [keep6]
  · refine FrameOn.update (FrameOn.update (FrameOn.update fr6 (by omega) (by beta_reduce; omega))
      (by omega) (by beta_reduce; omega)) (by omega) (by beta_reduce; omega)

public theorem q5HdrSetup74_spec {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L)
    {p : Fin L.count} {bT c : ℕ} (c163 : Holds m 163 bT) (c164 : Holds m 164 (L.piece p).card)
    (c165 : Holds m 165 c) (c173 : Holds m 173 p) :
    MemSpec q5HdrSetup74 m fun k m' ↦
      Holds m' 152 (L.piece p).card ∧ Holds m' 153 (bT + c) ∧
      Holds m' 154 (bT + (L.piece p).card) ∧
      Holds m' 155 (3 * seg n + 3 * (n + 1) + L.pieceStart p + (L.piece p).card) ∧
      Holds m' 159 (3 * seg n + 2 * (n + 1)) ∧
      (∀ x, x < 2 ^ wordWidth 96 n → (x < 152 ∨ 159 < x) →
        m' (BitVec.ofNat _ x) = m (BitVec.ofNat _ x)) ∧ k = 90 := by
  obtain ⟨-, -, bS, bB, -⟩ := static74_bases n
  have fitW := segments_fit n
  have low := low_le_seg n
  have quad := quadratic_le_seg n
  have lin : 8 * n + 64 ≤ seg n := by nlinarith
  obtain ⟨cN, -, -⟩ := st.sizes
  have pLt : (p : ℕ) < n := p.isLt.trans_le cN
  obtain ⟨dn, -, -, -, db⟩ := st.dirs.dir
  have d193 : Holds m 193 n := dn
  have d227 : Holds m 227 (3 * seg n) := by have := db .staticData; rw [bS] at this; exact this
  have r7 : Holds m (3 * seg n + 7 * (n + 1) + p + 16) (L.pieceStart p) := by
    have := st.pStart p
    rwa [bS, show 3 * seg n + stVec n 7 + (p : ℕ) = 3 * seg n + 7 * (n + 1) + p + 16 by
      unfold stVec; ring] at this
  unfold q5HdrSetup74
  mstep copyWordCell_spec (src := 164) (dst := 152) c164
  mstep bumpCell_spec (dst := 154) (aSlot := 163) (bSlot := 164) (mult := 1) (a := bT)
    (b := (L.piece p).card) (by cell_read) (by cell_read)
  mstep bumpCell_spec (dst := 153) (aSlot := 163) (bSlot := 165) (mult := 1) (a := bT)
    (b := c) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 158) (aSlot := 193) (k := 1) (a := n) (by cell_read)
  mstep bumpCell_spec (dst := 159) (aSlot := 227) (bSlot := 158) (mult := 2) (a := 3 * seg n)
    (b := n + 1) (by cell_read) (by cell_read)
  mstep bumpCell_spec (dst := 157) (aSlot := 227) (bSlot := 158) (mult := 7) (a := 3 * seg n)
    (b := n + 1) (by cell_read) (by cell_read)
  mstep bumpCell_spec (dst := 157) (aSlot := 157) (bSlot := 173) (mult := 1)
    (a := 3 * seg n + 7 * (n + 1)) (b := p) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (ptrSlot := 157) (off := 16) (dst := 157)
    (p := 3 * seg n + 7 * (n + 1) + 1 * p) (by cell_read) (by cell_read)
  mstep bumpCell_spec (dst := 155) (aSlot := 227) (bSlot := 158) (mult := 3) (a := 3 * seg n)
    (b := n + 1) (by cell_read) (by cell_read)
  mstep bumpCell_spec (dst := 155) (aSlot := 155) (bSlot := 157) (mult := 1)
    (a := 3 * seg n + 3 * (n + 1)) (b := L.pieceStart p) (by cell_read) (by cell_read)
  mlast bumpCell_spec (dst := 155) (aSlot := 155) (bSlot := 164) (mult := 1)
    (a := 3 * seg n + 3 * (n + 1) + 1 * L.pieceStart p) (b := (L.piece p).card) (by cell_read)
    (by cell_read)
  refine ⟨by q5_read, by q5_read, by q5_read, by q5_read, by q5_read,
    fun x fx hx ↦ by cell_read, rfl⟩

public theorem q5HdrPass74_spec {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L)
    {p : Fin L.count} {bT : ℕ} {H : ℕ → ℕ} (bLow : regionBase n .bfsWork ≤ bT)
    (bFit : bT + n < 2 ^ wordWidth 96 n) (c163 : Holds m 163 bT)
    (c164 : Holds m 164 (L.piece p).card)
    (c165 : Holds m 165 (q5PieceInterior74 L p (L.piece p).card).length) (c173 : Holds m 173 p)
    (old : ∀ k ≤ (q5PieceInterior74 L p (L.piece p).card).length, Holds m (bT + k) (H k)) :
    MemSpec q5HdrPass74 m fun k m' ↦
      (∀ k ≤ (L.piece p).card, Holds m' (bT + k) (H (q5PieceInterior74 L p k).length)) ∧
      FrameOn (fun x ↦ (152 ≤ x ∧ x < 160) ∨ (bT < x ∧ x ≤ bT + (L.piece p).card)) m m' ∧
      k ≤ 68 * (L.piece p).card + 93 := by
  obtain ⟨bI, bTb, bS, bB, -⟩ := static74_bases n
  have cle := q5PieceInterior74_length_le L p (L.piece p).card
  have fitW := segments_fit n
  have low := low_le_seg n
  have hP := L.pieceStart_add_card_le p
  unfold q5HdrPass74
  refine MemSpec.bind (q5HdrSetup74_spec st c163 c164 c165 c173) ?_
  rintro k₁ m₁ ⟨d152, d153, d154, d155, d159, keep₁, rfl⟩
  have fr₁ : FrameOn (fun x ↦ (152 ≤ x ∧ x < 160) ∨ (bT < x ∧ x ≤ bT + (L.piece p).card)) m
      m₁ := fun x fx nx ↦ keep₁ x fx (by beta_reduce at nx; omega)
  have st₁ : Static74 m₁ ctx L := st.of_same (by omega)
    (fr₁.same fun x l u h ↦ by beta_reduce at h; unfold low74Dir at l; unfold cstackBase at u; omega)
    (fr₁.same fun x l u h ↦ by beta_reduce at h; omega)
    (fr₁.same fun x l u h ↦ by beta_reduce at h; omega)
  refine MemSpec.mono (MemSpec.whileCell_acc (Q5HdrInv74 m₁ L p bT H) (by omega) ?_ ?_
    (N := (L.piece p).card) (a := 0) ?_) ?_
  · rintro j m' a ⟨hj, c152, -⟩
    exact ⟨by omega, c152⟩
  · intro j m' a hI
    exact q5HdrBody74_step st₁ bLow bFit hI
  · refine ⟨le_rfl, d152, d153, d154, d155, d159, fun k hk ↦ ?_, fun k h1 h2 ↦ absurd h2 (by omega),
      FrameOn.refl _ _, by omega⟩
    have := old k hk
    rw [Holds, keep₁ _ (by omega) (Or.inr (by omega))]; exact this
  · rintro k m' ⟨a', ⟨-, -, -, -, -, -, o0, nw, fr, clk⟩, hk⟩
    refine ⟨fun k hk ↦ ?_, fr₁.trans fr, by omega⟩
    rcases Nat.eq_zero_or_pos k with rfl | kpos
    · have := o0 0 (Nat.zero_le _)
      simpa [q5PieceInterior74] using this
    · exact nw k kpos hk

end hdr

section rows
variable {n : ℕ} {L : StaticData74 n}

public theorem q5_rows_rowList74 {w : ℕ} {m m' : Mem w} {p : Fin L.count}
    {out : Fin n → List (ℕ × ℕ)} {bT : ℕ}
    (lst : RowListBuild74 m bT (L.piece p).card
      ((q5PieceInterior74 L p (L.piece p).card).map out))
    (hdr : ∀ k ≤ (L.piece p).card, Holds m' (bT + k)
      (runsBefore ((q5PieceInterior74 L p (L.piece p).card).map out)
        (q5PieceInterior74 L p k).length))
    (same : Same (bT + (L.piece p).card + 1) (2 ^ w) m m') :
    RowList74 m' bT (L.pieceRows74 p fun v ↦ if v ∈ L.bd then [] else out v) := by
  rw [q5_pieceRows_pos74]
  obtain ⟨-, fit, -, words⟩ := lst
  have hlen : ((List.range (L.piece p).card).map fun i ↦ (q5Pos74 L p i).elim [] out).length =
      (L.piece p).card := by simp
  have rb := fun k (hk : k ≤ (L.piece p).card) ↦ q5_runsBefore_pos74 L p out hk
  have fl : ((q5PieceInterior74 L p (L.piece p).card).map out).length =
      (q5PieceInterior74 L p (L.piece p).card).length := by simp
  refine ⟨le_rfl, ?_, ?_, ?_⟩
  · rw [hlen, rb _ le_rfl, ← fl]
    exact fit
  · intro k hk
    rw [hlen] at hk
    rw [rb k hk]
    exact hdr k hk
  · intro k hk
    have hk' : k < (L.piece p).card := by rw [hlen] at hk; exact hk
    rw [hlen, rb k hk'.le]
    simp only [List.getElem_map, List.getElem_range]
    cases hpos : q5Pos74 L p k with
    | none => trivial
    | some v =>
      simp only [Option.elim_some]
      obtain ⟨hlt0, hget⟩ := List.getElem?_eq_some_iff.mp
        (q5PieceInterior74_getElem? L hk' hpos)
      have hlt : (q5PieceInterior74 L p k).length <
          ((q5PieceInterior74 L p (L.piece p).card).map out).length := by rw [fl]; exact hlt0
      have wd := words _ hlt
      rw [List.getElem_map, hget] at wd
      have e1 := runsBefore_succ hlt
      have e2 := runsBefore_mono (rows := (q5PieceInterior74 L p (L.piece p).card).map out)
        (show (q5PieceInterior74 L p k).length + 1 ≤
          ((q5PieceInterior74 L p (L.piece p).card).map out).length by omega)
      rw [List.getElem_map, hget] at e1
      refine runPairWords_of_same wd (same.mono (by omega) (by omega)) (by omega)

end rows

@[expose] public def q5TypedSetup74 : Stmt :=
  .seq (copyWordCell 178 173) (.seq (copyWordCell 238 174) (.seq (copyWordCell 239 163)
  (.seq (addConstCell 158 193 1) (.seq (bumpCell 157 227 158 8) (.seq (bumpCell 157 157 173 1)
  (.seq (derefWordCell 157 16 164) (.seq (storeConstCell 0 165) (.seq (storeConstCell 0 156)
  (storeWordDeref 156 163 0)))))))))

public theorem q5TypedSetup74_dirs : dir74Base (.slot 1) = 238 ∧ dir74Base (.slot 2) = 239 :=
  ⟨rfl, rfl⟩

@[expose] public def q5TypedPiece74 : Stmt :=
  .seq q5TypedSetup74 (.seq q5TypedLoop74 q5HdrPass74)

@[expose] public def q5TypedGlue74 : ℕ := 200

@[expose] public def q5W74 (n x : ℕ) : Prop :=
  x < 176 ∨ (256 ≤ x ∧ x < seg n) ∨ (7 * seg n ≤ x ∧ x < 8 * seg n) ∨
    (15 * seg n ≤ x ∧ x < 16 * seg n) ∨ (23 * seg n ≤ x ∧ x < 27 * seg n)

section setup
variable {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}

public theorem q5TypedSetup74_spec {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L)
    {p : Fin L.count} (c178 : Holds m 178 p) :
    MemSpec q5TypedSetup74 m fun k m' ↦
      Holds m' 173 p ∧ Holds m' 174 (slotBase74 n 1) ∧ Holds m' 163 (slotBase74 n 2) ∧
      Holds m' 164 (L.piece p).card ∧ Holds m' 165 0 ∧ Holds m' (slotBase74 n 2) 0 ∧
      (∀ x, x < 2 ^ wordWidth 96 n → (x < 156 ∨ (158 < x ∧ x < 163) ∨ (165 < x ∧ x < 173) ∨ 174 < x) →
        x ≠ slotBase74 n 2 →
        m' (BitVec.ofNat _ x) = m (BitVec.ofNat _ x)) ∧ k = 61 := by
  obtain ⟨-, -, bS, bB, -⟩ := static74_bases n
  have fitW := segments_fit n
  have low := low_le_seg n
  have quad := quadratic_le_seg n
  have lin : 8 * n + 64 ≤ seg n := by nlinarith
  have hs2 : slotBase74 n 2 = 15 * seg n := by
    simp [slotBase74, regionBase, segBase, Region74.index]
  obtain ⟨cN, -, -⟩ := st.sizes
  have pLt : (p : ℕ) < n := p.isLt.trans_le cN
  obtain ⟨dn, -, -, -, db⟩ := st.dirs.dir
  have d193 : Holds m 193 n := dn
  have d227 : Holds m 227 (3 * seg n) := by have := db .staticData; rw [bS] at this; exact this
  have d238 : Holds m 238 (slotBase74 n 1) := db (.slot 1)
  have d239 : Holds m 239 (slotBase74 n 2) := db (.slot 2)
  have r8 : Holds m (3 * seg n + 8 * (n + 1) + p + 16) (L.piece p).card := by
    have := st.pSize p
    rwa [bS, show 3 * seg n + stVec n 8 + (p : ℕ) = 3 * seg n + 8 * (n + 1) + p + 16 by
      unfold stVec; ring] at this
  unfold q5TypedSetup74
  mstep copyWordCell_spec (src := 178) (dst := 173) c178
  mstep copyWordCell_spec (src := 238) (dst := 174) (by cell_read)
  mstep copyWordCell_spec (src := 239) (dst := 163) (by cell_read)
  mstep addConstCell_spec (dst := 158) (aSlot := 193) (k := 1) (a := n) (by cell_read)
  mstep bumpCell_spec (dst := 157) (aSlot := 227) (bSlot := 158) (mult := 8) (a := 3 * seg n)
    (b := n + 1) (by cell_read) (by cell_read)
  mstep bumpCell_spec (dst := 157) (aSlot := 157) (bSlot := 173) (mult := 1)
    (a := 3 * seg n + 8 * (n + 1)) (b := p) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (ptrSlot := 157) (off := 16) (dst := 164)
    (p := 3 * seg n + 8 * (n + 1) + 1 * p) (by cell_read) (by cell_read)
  mstep storeConstCell_spec (k := 0) (dst := 165)
  mstep storeConstCell_spec (k := 0) (dst := 156)
  mlast storeWordDeref_spec (src := 156) (ptrSlot := 163) (off := 0) (p := slotBase74 n 2)
    (by cell_read) (by cell_read)
  refine ⟨by q5_read, by q5_read, by q5_read, by q5_read, by q5_read, by q5_read,
    fun x fx hx hne ↦ by cell_read, rfl⟩

public theorem q5W74_static {m m' : Mem (wordWidth 96 n)} (st : Static74 m ctx L)
    (fr : FrameOn (q5W74 n) m m') : Static74 m' ctx L := by
  obtain ⟨bI, bTb, bS, bB, -⟩ := static74_bases n
  have fitW := segments_fit n
  have low := low_le_seg n
  exact st.of_same (by omega)
    (fr.same fun x l u h ↦ by unfold q5W74 at h; unfold low74Dir at l; unfold cstackBase at u; omega)
    (fr.same fun x l u h ↦ by unfold q5W74 at h; omega)
    (fr.same fun x l u h ↦ by unfold q5W74 at h; omega)

public theorem q5_ground_pos (ctx : Section74Context n) (L : StaticData74 n) (p : Fin L.count)
    (npos : 0 < n) : 0 < (pieceGround74 ctx L p).card := by
  obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin n))
    ⟨⟨0, npos⟩, Finset.mem_univ _⟩ (ctx.graph.dist (L.rep p))
  refine Finset.card_pos.mpr ⟨t, ?_⟩
  unfold pieceGround74
  rw [mem_relevantFinset_nat]
  unfold StaticData74.eP StaticData74.ecc
  rw [ht]
  omega

end setup

section cost
variable {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}

public theorem q5_typedCost_le {C1 ε : ℝ} (C1pos : 0 ≤ C1) (row : Fin n → List (ℕ × ℕ)) (t : ℕ)
    (g : Fin L.G) :
    q5TypedCost74 C1 ε ctx L row t g ≤
      q5RecConst C1 ε n + (q5TypedSrc74 ctx L t g).elim 0 (q5RecWeight C1 ε L row) := by
  have hc : 56 ≤ q5RecConst C1 ε n := by
    unfold q5RecConst
    have : 0 ≤ C1 * (n : ℝ) ^ ε := by positivity
    have : (0 : ℝ) ≤ (Nat.clog 2 (n + 2) : ℝ) := by positivity
    linarith
  unfold q5TypedCost74
  cases q5TypedSrc74 ctx L t g with
  | none => simp only [Option.elim_none]; linarith
  | some g' =>
    simp only [Option.elim_some]
    rw [q5RecTerm_eq]
    unfold q5RecWeight
    linarith

public theorem q5_typed_cost74 {w : ℕ} {m : Mem w} (st : Static74 m ctx L) {C C1 ε : ℝ}
    (Cpos : 0 ≤ C) (C1pos : 0 < C1) (p : Fin L.count) (t : ℕ) (rowS : Fin n → List (ℕ × ℕ))
    (out : Fin n → List (ℕ × ℕ)) {k₂ k₃ : ℕ}
    (cost₂ : (k₂ : ℝ) ≤ q5RunCost C ε n ((q5PieceInterior74 L p (L.piece p).card).map out) +
      ∑ g ∈ q5PieceGroups L p, q5TypedGroupCost74 C1 ε ctx L rowS t g +
      ((4 * Nat.clog 2 (6 * n ^ 2 + 1) + 115 : ℕ) : ℝ))
    (cost₃ : k₃ ≤ 68 * (L.piece p).card + 93) :
    61 + (k₂ + k₃) - 200 ≤ ⌈C * (n : ℝ) ^ ε + 200⌉₊ * (∑ s ∈ L.piece p \ L.bd, (out s).length +
        ((q5PieceInterior74 L p (L.piece p).card).map out).length) +
      ⌈25 * q5RecSlope C1 ε n⌉₊ * ∑ v ∈ L.piece p, (rowS v).length + 7000 * (L.piece p).card +
      L.pieceGrpCount p * ⌈25 * q5RecConst C1 ε n + 2953⌉₊ +
      (4 * Nat.clog 2 (6 * n ^ 2 + 1) + 115) := by
  have hv := st.valid
  set I := q5PieceInterior74 L p (L.piece p).card with hI

  have hfin : I.toFinset = L.piece p \ L.bd := by
    ext s
    rw [List.mem_toFinset, hI, mem_q5PieceInterior74 hv, Finset.mem_sdiff, L.mem_piece]
  have hruns : ((I.map out).map List.length).sum = ∑ s ∈ L.piece p \ L.bd, (out s).length := by
    rw [← hfin, List.sum_toFinset _ (q5PieceInterior74_nodup p _), List.map_map]
    rfl
  have hrun := q5RunCost_eq C ε n (I.map out)
  rw [hruns] at hrun

  have K0ge : 1095 ≤ q5RecConst C1 ε n := by
    unfold q5RecConst
    have : 0 ≤ C1 * (n : ℝ) ^ ε := by have := C1pos.le; positivity
    have : (0 : ℝ) ≤ (Nat.clog 2 (n + 2) : ℝ) := by positivity
    linarith
  have sizes : ∑ g ∈ q5PieceGroups L p, (L.groupSize g : ℝ) = ((L.piece p).card : ℝ) := by
    rw [q5_card_piece hv p]; push_cast; rfl
  have hgrp : ∑ g ∈ q5PieceGroups L p, q5TypedGroupCost74 C1 ε ctx L rowS t g =
      163 * ((L.piece p).card : ℝ) + ∑ g ∈ q5PieceGroups L p, q5TypedCost74 C1 ε ctx L rowS t g +
        6320 * (L.pieceGrpCount p : ℝ) := by
    unfold q5TypedGroupCost74
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sizes,
      Finset.sum_const, nsmul_eq_mul, q5PieceGroups_card hv p]
    ring
  have sumT : ∑ g ∈ q5PieceGroups L p, q5TypedCost74 C1 ε ctx L rowS t g ≤
      (L.pieceGrpCount p : ℝ) * q5RecConst C1 ε n + 25 * (q5RecSlope C1 ε n *
        ((∑ v ∈ L.piece p, (rowS v).length : ℕ) : ℝ) + 117 * ((L.piece p).card : ℝ)) := by
    calc _ ≤ ∑ g ∈ q5PieceGroups L p, (q5RecConst C1 ε n +
          (q5TypedSrc74 ctx L t g).elim 0 (q5RecWeight C1 ε L rowS)) :=
          Finset.sum_le_sum fun g _ ↦ q5_typedCost_le C1pos.le rowS t g
      _ = (L.pieceGrpCount p : ℝ) * q5RecConst C1 ε n +
          ∑ g ∈ q5PieceGroups L p, (q5TypedSrc74 ctx L t g).elim 0 (q5RecWeight C1 ε L rowS) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, q5PieceGroups_card hv p]
      _ ≤ _ := by linarith [q5_typed_src_weight_le (ε := ε) st C1pos.le p t rowS]
  have kg : (L.pieceGrpCount p : ℝ) * (q5RecConst C1 ε n + 6320) ≤
      (L.pieceGrpCount p : ℝ) * (25 * q5RecConst C1 ε n + 2953) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine q5_cost_nat ?_
  have a0 : 0 ≤ C * (n : ℝ) ^ ε + 200 := by positivity
  have A0 := q5RecSlope_nonneg (ε := ε) C1pos.le n
  have c3 : (k₃ : ℝ) ≤ 68 * ((L.piece p).card : ℝ) + 93 := by exact_mod_cast cost₃
  have r0 : (0 : ℝ) ≤ ((∑ s ∈ L.piece p \ L.bd, (out s).length : ℕ) : ℝ) := by positivity
  have t0 : (0 : ℝ) ≤ ((I.map out).length : ℝ) := by positivity
  have s0 : (0 : ℝ) ≤ ((∑ v ∈ L.piece p, (rowS v).length : ℕ) : ℝ) := by positivity
  have k20 : (0 : ℝ) ≤ (k₂ : ℝ) := by positivity
  have p0 : (0 : ℝ) ≤ ((L.piece p).card : ℝ) := by positivity
  have g0 : (0 : ℝ) ≤ (L.pieceGrpCount p : ℝ) := by positivity
  have m1 : 0 ≤ (C * (n : ℝ) ^ ε + 200) *
      (((∑ s ∈ L.piece p \ L.bd, (out s).length : ℕ) : ℝ) + ((I.map out).length : ℝ)) :=
    mul_nonneg a0 (by linarith)
  have m2 : 0 ≤ 25 * q5RecSlope C1 ε n * ((∑ v ∈ L.piece p, (rowS v).length : ℕ) : ℝ) := by
    positivity
  have m3 : 0 ≤ (L.pieceGrpCount p : ℝ) * (25 * q5RecConst C1 ε n + 2953) :=
    mul_nonneg g0 (by linarith)
  have c5 : (0 : ℝ) ≤ ((4 * Nat.clog 2 (6 * n ^ 2 + 1) + 115 : ℕ) : ℝ) := by positivity
  by_cases h200 : 200 ≤ 61 + (k₂ + k₃)
  · rw [Nat.cast_sub h200]
    have e : ((61 + (k₂ + k₃) : ℕ) : ℝ) = 61 + (k₂ : ℝ) + (k₃ : ℝ) := by push_cast; ring
    have e200 : ((200 : ℕ) : ℝ) = 200 := by norm_num
    rw [e, e200]
    rw [hrun, hgrp] at cost₂
    linarith
  · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]
    linarith

end cost

public theorem grow74Step5Typed_spec {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C)
    (C1pos : 0 < C1) (lin : CacheLinear C1 ε) (T : ℕ → ℕ) (cU : ℕ) :
    Grow74Step5TypedSpec q5TypedPiece74 (fun n ↦ queryConsts74 T C C1 ε n cU) q5TypedGlue74 := by
  intro n ctx L i p ord prev rowS m npos hi hp st src canon stored scratch c178 c182 c175
  obtain ⟨bI, bTb, bS, bB, bQ, -, -⟩ := target74_bases n
  have fitW := segments_fit n
  have low := low_le_seg n
  have quad := quadratic_le_seg n
  have nsq : 3 * (n * n) + 8 * n + 64 ≤ seg n := by nlinarith
  have hs1 : slotBase74 n 1 = 14 * seg n := by
    simp [slotBase74, regionBase, segBase, Region74.index]
  have hs2 : slotBase74 n 2 = 15 * seg n := by
    simp [slotBase74, regionBase, segBase, Region74.index]
  have hV : regionBase n .views = 8 * seg n := rfl
  have hSo : regionBase n .sort = 7 * seg n := rfl
  have h27 : segBase n 27 = 27 * seg n := rfl
  have hv := st.valid
  have Pn : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have Dn : (pieceGround74 ctx L p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have Dpos := q5_ground_pos ctx L p npos
  have sig := st.sigma_eq
  have tFits : i + 1 < 2 ^ wordWidth 96 n := by omega
  have PD : (L.piece p).card * (pieceGround74 ctx L p).card ≤ n * n := Nat.mul_le_mul Pn Dn
  have c178' : Holds m 178 p := c178
  have c182' : Holds m 182 (i + 1) := c182
  have c175' : Holds m 175 (pieceGround74 ctx L p).card := c175

  have srcCells : rowListCells (L.pieceRows74 p rowS) ≤ seg n := by
    have h := rowListCells_le_slot (n := n) (rows := L.pieceRows74 p rowS)
      (by rw [StaticData74.pieceRows74_length]; exact Pn) fun r hr ↦ by
        rcases q5_pieceRows_mem hv hr with rfl | ⟨v, hvp, rfl⟩
        · exact ⟨by simp [CanonicalRuns], by simp⟩
        · obtain ⟨c1, c2⟩ := canon v ((L.mem_piece).mpr hvp)
          exact ⟨c1, fun x hx ↦ (c2 x hx).trans Dn⟩
    nlinarith
  unfold q5TypedPiece74
  refine MemSpec.bind (q5TypedSetup74_spec st c178') ?_
  rintro k₁ m₁ ⟨d173, d174, d163, d164, d165, dhd, keep₁, rfl⟩
  have fr₁ : FrameOn (q5W74 n) m m₁ := fun x fx nx ↦
    keep₁ x fx (by unfold q5W74 at nx; omega) (by unfold q5W74 at nx; omega)
  have st₁ := q5W74_static st fr₁
  have rd₁ : ∀ c v, Holds m c v → 174 < c → c < 256 → Holds m₁ c v := fun c v h l u ↦ by
    rw [Holds, keep₁ c (by omega) (by omega) (by omega)]; exact h
  have src₁ : RowList74 m₁ (slotBase74 n 1) (L.pieceRows74 p rowS) :=
    src.of_same (fr₁.same fun x l u h ↦ by unfold q5W74 at h; omega)
  have list₁ : RowListBuild74 m₁ (slotBase74 n 2) (L.piece p).card [] := by
    refine ⟨by simp, by simp [runsBefore]; omega, fun j hj ↦ ?_, fun j hj ↦ absurd hj (by simp)⟩
    have : j = 0 := by simpa using hj
    subst this
    simpa [runsBefore] using dhd
  have canon' : ∀ v, L.pieceOf v = p →
      CanonicalRuns (rowS v) ∧ ∀ r ∈ rowS v, r.2 ≤ (pieceGround74 ctx L p).card :=
    fun v h ↦ canon v ((L.mem_piece).mpr h)
  have stored' : ∀ v, L.pieceOf v = p →
      LocalRuns ord (pieceGround74 ctx L p) (prev p v) (rowS v) :=
    fun v h ↦ stored v ((L.mem_piece).mpr h)
  refine MemSpec.bind (q5TypedLoop74_spec rep Cpos C1pos lin st₁ (by omega) tFits (rows0 := [])
    (prev := prev) (ord := ord) Dpos Dn canon' stored' le_rfl src₁ (by omega) (by omega) list₁
    (by simp) (by simp [runsBefore]; omega) d173 d174 (rd₁ _ _ c175' (by omega) (by omega)) d163
    d164 d165 (rd₁ _ _ c182' (by omega) (by omega))) ?_
  rintro k₂ m₂ ⟨gb, gl, gtyp, lst, c165₂, flen, fsum, s1, s3, sIn, sV, sQ, sB, cost₂⟩

  have ff : List.Forall₂ (List.Forall₂ (Q5TypedRowOk74 ctx L prev ord (i + 1) p
      (pieceGround74 ctx L p).card)) ((List.range (L.pieceGrpCount p)).map (q5GroupInt74 L p))
      gb := by
    refine List.forall₂_iff_get.mpr ⟨by simp [gl], fun x h₁ h₂ ↦ ?_⟩
    have hx : L.pieceGrpStart p + x < L.G := by
      have := hv.pieceGrp_le p; simp at h₁; omega
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
    unfold q5GroupInt74
    rw [dif_pos hx]
    exact gtyp x h₂ ⟨_, hx⟩ rfl
  have fa := List.rel_flatten ff
  rw [q5_groupInts_eq hv p] at fa
  obtain ⟨out, hF, hout⟩ := q5_forall₂_fun [] (q5PieceInterior74_nodup p _) fa
  rw [hF] at lst c165₂ sQ cost₂ fsum
  simp only [List.nil_append, List.length_nil, Nat.zero_add, List.length_map] at lst c165₂
  have st₂ : Static74 m₂ ctx L := st₁.of_same (by omega)
    (s3.mono (by unfold low74Dir; omega) le_rfl) (sIn.mono (by omega) (by omega))
    (sIn.mono (by omega) (by omega))
  have fr₂ : FrameOn (q5W74 n) m₁ m₂ := by
    intro x fx nx
    unfold q5W74 at nx
    by_cases a1 : x < 256
    · exact s3.read fx (by omega) (by unfold cstackBase; omega)
    by_cases a2 : x < 7 * seg n
    · exact sIn.read fx (by omega) (by omega)
    by_cases a3 : x < 15 * seg n
    · exact sV.read fx (by omega) (by simp; omega)
    by_cases a4 : x < 23 * seg n
    · exact sQ.read fx (by simp only [List.length_nil, runsBefore_zero, Nat.zero_add]; omega)
        (by omega)
    · exact sB.read fx (by omega) fx
  have old : ∀ k ≤ (q5PieceInterior74 L p (L.piece p).card).length,
      Holds m₂ (slotBase74 n 2 + k)
        (runsBefore ((q5PieceInterior74 L p (L.piece p).card).map out) k) :=
    fun k hk ↦ lst.header (by simpa using hk)
  refine MemSpec.mono (q5HdrPass74_spec st₂ (bT := slotBase74 n 2) (by omega) (by omega)
    (d163.of_same s1 (by omega) le_rfl (by omega)) (d164.of_same s1 (by omega) (by omega) (by omega))
    c165₂ (d173.of_same s3 (by omega) le_rfl (by unfold cstackBase; omega)) old) ?_
  rintro k₃ m₃ ⟨hdr, fr₃, cost₃⟩
  have rl := q5_rows_rowList74 lst hdr (fr₃.same fun x l u h ↦ by beta_reduce at h; omega)
  have frAll : FrameOn (q5W74 n) m m₃ :=
    (fr₁.trans fr₂).trans (fr₃.mono fun x h ↦ by beta_reduce at h; unfold q5W74; omega)
  refine ⟨⟨61 + (k₂ + k₃) - q5TypedGlue74,
    ((q5PieceInterior74 L p (L.piece p).card).map out).length, out⟩, ⟨?_, ?_, ?_⟩, rl,
    q5W74_static st frAll, frAll.mono fun x h ↦ ?_, ?_⟩
  · exact q5_typed_cost74 st Cpos C1pos p (i + 1) rowS out cost₂ cost₃
  · show ((q5PieceInterior74 L p (L.piece p).card).map out).length ≤ 25 * (L.piece p).card
    have := q5PieceInterior74_length_le L p (L.piece p).card
    simp only [List.length_map]
    omega
  · intro s hs
    have hsI : s ∈ q5PieceInterior74 L p (L.piece p).card :=
      (mem_q5PieceInterior74 hv p s).mpr
        ⟨(L.mem_piece).mp (Finset.mem_sdiff.mp hs).1, (Finset.mem_sdiff.mp hs).2⟩
    obtain ⟨loc, -, can, stops⟩ := hout s hsI
    exact ⟨can, stops, loc⟩
  · unfold q5W74 at h
    beta_reduce
    unfold cstackBase
    rw [hSo, hV, hs2, bQ, h27]
    omega
  · show 61 + (k₂ + k₃) ≤ 61 + (k₂ + k₃) - q5TypedGlue74 + q5TypedGlue74
    unfold q5TypedGlue74
    omega

#print axioms q5_pieceRows_mem
#print axioms q5HdrTest74_spec
#print axioms q5HdrBody74_step
#print axioms q5HdrSetup74_spec
#print axioms q5HdrPass74_spec
#print axioms q5_rows_rowList74
#print axioms q5TypedSetup74_dirs
#print axioms q5TypedSetup74_spec
#print axioms q5W74_static
#print axioms q5_ground_pos
#print axioms q5_typedCost_le
#print axioms q5_typed_cost74
#print axioms grow74Step5Typed_spec

#print axioms q5PieceInterior74_add
#print axioms q5PieceInterior74_succ
#print axioms q5PieceInterior74_length_le
#print axioms q5PieceInterior74_take
#print axioms q5PieceInterior74_getElem?
#print axioms q5Pos74_some
#print axioms q5_sum_pos74
#print axioms q5_runsBefore_pos74
#print axioms q5_pieceRows_pos74
#print axioms mem_q5PieceInterior74
#print axioms mem_q5Interior_iff
#print axioms mem_q5GroupInts
#print axioms q5PieceInterior74_pairwise
#print axioms q5Interior_pairwise
#print axioms q5GroupInts_pairwise
#print axioms q5_groupInts_eq
#print axioms q5PieceInterior74_nodup
#print axioms q5_forall₂_fun

end BaselineAudit
