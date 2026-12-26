module

public import Small74LogicAudit
public import Query74RecordsAudit
public import View74RowsAudit
import all GeometryAudit

namespace BaselineAudit
open UDG.Ram

@[expose] public def siCl (q : ℕ → ℝ × ℝ) (r t : ℕ) : Prop :=
  squaredSeparation (q r) (q t) ≤ 1

@[expose] public noncomputable def siPartial (cl : ℕ → ℕ → Prop) (n d : ℕ) (R : ℕ → ℕ)
    (j t : ℕ) : ℕ :=
  open Classical in
  if R t = n ∧ ∃ r < j, R r = d ∧ cl r t then d + 1 else R t

public theorem siPartial_zero (cl : ℕ → ℕ → Prop) (n d : ℕ) (R : ℕ → ℕ) (t : ℕ) :
    siPartial cl n d R 0 t = R t := by
  unfold siPartial
  rw [ite_eq_right]
  rintro ⟨-, r, hr, -⟩
  omega

public theorem siPartial_self_iff {cl : ℕ → ℕ → Prop} {n d : ℕ} {R : ℕ → ℕ} (hd : d ≠ n)
    (j r : ℕ) : siPartial cl n d R j r = d ↔ R r = d := by
  unfold siPartial
  split_ifs with h
  · constructor
    · intro e; omega
    · intro e; exact absurd (e.symm.trans h.1) hd
  · exact Iff.rfl

public theorem siPartial_le {cl : ℕ → ℕ → Prop} {n d : ℕ} {R : ℕ → ℕ} (hd : d + 1 ≤ n)
    {t : ℕ} (hR : R t ≤ n) (j : ℕ) : siPartial cl n d R j t ≤ n := by
  unfold siPartial
  split_ifs <;> omega

public theorem siPartial_succ_of_ne {cl : ℕ → ℕ → Prop} {n d : ℕ} {R : ℕ → ℕ} {j : ℕ}
    (hj : R j ≠ d) (t : ℕ) : siPartial cl n d R (j + 1) t = siPartial cl n d R j t := by
  unfold siPartial
  have e : (∃ r < j + 1, R r = d ∧ cl r t) ↔ ∃ r < j, R r = d ∧ cl r t := by
    constructor
    · rintro ⟨r, hr, h1, h2⟩
      have : r ≠ j := fun e ↦ hj (e ▸ h1)
      exact ⟨r, by omega, h1, h2⟩
    · rintro ⟨r, hr, h1, h2⟩
      exact ⟨r, by omega, h1, h2⟩
  by_cases a : R t = n ∧ ∃ r < j, R r = d ∧ cl r t
  · rw [ite_eq_left a, ite_eq_left ⟨a.1, e.mpr a.2⟩]
  · rw [ite_eq_right a, ite_eq_right fun h ↦ a ⟨h.1, e.mp h.2⟩]

public theorem siPartial_succ_of_eq {cl : ℕ → ℕ → Prop} {n d : ℕ} {R : ℕ → ℕ} {j : ℕ}
    (hd1 : d + 1 ≠ n) (hj : R j = d) (t : ℕ) :
    siPartial cl n d R (j + 1) t =
      (open Classical in
      if siPartial cl n d R j t = n ∧ cl j t then d + 1 else siPartial cl n d R j t) := by
  have e : (∃ r < j + 1, R r = d ∧ cl r t) ↔ (∃ r < j, R r = d ∧ cl r t) ∨ cl j t := by
    constructor
    · rintro ⟨r, hr, h1, h2⟩
      by_cases hrj : r = j
      · subst hrj; exact Or.inr h2
      · exact Or.inl ⟨r, by omega, h1, h2⟩
    · rintro (⟨r, hr, h1, h2⟩ | h)
      · exact ⟨r, by omega, h1, h2⟩
      · exact ⟨j, by omega, hj, h⟩
  unfold siPartial
  by_cases a : R t = n ∧ ∃ r < j, R r = d ∧ cl r t
  · rw [ite_eq_left a, ite_eq_left ⟨a.1, e.mpr (Or.inl a.2)⟩, ite_eq_right (fun h ↦ hd1 h.1)]
  · rw [ite_eq_right a]
    by_cases b : R t = n ∧ cl j t
    · rw [ite_eq_left b, ite_eq_left ⟨b.1, e.mpr (Or.inr b.2)⟩]
    · rw [ite_eq_right b, ite_eq_right]
      rintro ⟨h1, h2⟩
      rcases e.mp h2 with h | h
      · exact a ⟨h1, h⟩
      · exact b ⟨h1, h⟩

section Layers

variable {n : ℕ}

public theorem seedDist_eq_n_iff {G : SimpleGraph (Fin n)} {S : Set (Fin n)} {d : ℕ} {v : Fin n} :
    seedDist G S d v = n ↔ ¬ ∃ i ≤ d, seedLayer G S i v := by
  rw [← seedDist_lt_iff]
  have := seedDist_le G S d v
  omega

public theorem seedDist_eq_self_iff {G : SimpleGraph (Fin n)} {S : Set (Fin n)} {d : ℕ}
    {v : Fin n} (hd : d < n) : seedDist G S d v = d ↔ seedLayer G S d v := by
  constructor
  · intro e
    obtain ⟨i, hi, layer⟩ := seedDist_lt_iff.mp (by omega : seedDist G S d v < n)
    have := seedDist_eq_of_seedLayer layer hi
    rw [e] at this
    subst this
    exact layer
  · intro layer
    exact seedDist_eq_of_seedLayer layer le_rfl

public theorem seedDist_succ_cut {G : SimpleGraph (Fin n)} {S : Set (Fin n)} {d : ℕ}
    {v : Fin n} :
    seedDist G S (d + 1) v =
      (open Classical in
      if seedDist G S d v ≠ n then seedDist G S d v
      else if seedLayer G S (d + 1) v then d + 1 else n) := by
  split_ifs with h1 h2
  · obtain ⟨i, hi, layer⟩ := seedDist_lt_iff.mp (lt_of_le_of_ne (seedDist_le G S d v) h1)
    rw [seedDist_eq_of_seedLayer layer hi, seedDist_eq_of_seedLayer layer (by omega)]
  · exact seedDist_eq_of_seedLayer h2 le_rfl
  · have none := seedDist_eq_n_iff.mp (not_not.mp h1)
    refine seedDist_eq_of_not_reached (not_reachedBySeeds_iff.mpr fun j hj layer ↦ ?_)
    rcases Nat.lt_or_ge j (d + 1) with hlt | hge
    · exact none ⟨j, by omega, layer⟩
    · obtain rfl : j = d + 1 := by omega
      exact h2 layer

public theorem remGraph_support_subset {G : SimpleGraph (Fin n)} {P : Finset (Fin n)} :
    ∀ {u v : Fin n} (w : (remGraph G P).Walk u v), u ∈ P → ∀ x ∈ w.support, x ∈ P
  | _, _, .nil, hu, x, hx => by
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    exact hx ▸ hu
  | _, _, .cons h q, _, x, hx => by
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    have a := remGraph_adj.mp h
    rcases hx with rfl | hx
    · exact a.2.1
    · exact remGraph_support_subset q a.2.2 x hx

public theorem seedLayer_rem_lt_card {G : SimpleGraph (Fin n)} {P : Finset (Fin n)} {s v : Fin n}
    (hs : s ∈ P) {i : ℕ} (layer : seedLayer (remGraph G P) {s} i v) : i < P.card := by
  have e := seedLayer_iff_iInf_eq.mp layer
  simp only [Set.mem_singleton_iff, iInf_iInf_eq_left] at e
  have reach : (remGraph G P).Reachable s v :=
    SimpleGraph.edist_ne_top_iff_reachable.mp (by rw [e]; exact ENat.natCast_ne_top i)
  obtain ⟨w, path, len⟩ := reach.exists_path_of_dist
  have di : (remGraph G P).dist s v = i := by
    have := reach.coe_dist_eq_edist
    rw [e] at this
    exact_mod_cast this
  have sub : w.support.toFinset ⊆ P := fun x hx ↦
    remGraph_support_subset w hs x (List.mem_toFinset.mp hx)
  have c1 := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup path.support_nodup, SimpleGraph.Walk.length_support] at c1
  omega

public theorem seedDist_zero_cut {G : SimpleGraph (Fin n)} {s v : Fin n} :
    seedDist G {s} 0 v = (if v = s then 0 else n) := by
  split_ifs with h
  · exact seedDist_eq_of_seedLayer (seedLayer_zero_iff.mpr (by simp [h])) le_rfl
  · refine seedDist_eq_of_not_reached (not_reachedBySeeds_iff.mpr fun j hj layer ↦ ?_)
    obtain rfl : j = 0 := by omega
    exact h (by simpa using seedLayer_zero_iff.mp layer)

public theorem seedDist_rem_cut_eq {G : SimpleGraph (Fin n)} {P : Finset (Fin n)} {s v : Fin n}
    (hs : s ∈ P) {c : ℕ} (hc : P.card ≤ c + 1) (hcn : c ≤ n) :
    seedDist (remGraph G P) {s} c v = seedDist (remGraph G P) {s} n v := by
  by_cases h : ∃ i ≤ n, seedLayer (remGraph G P) {s} i v
  · obtain ⟨i, hi, layer⟩ := h
    have lt := seedLayer_rem_lt_card hs layer
    rw [seedDist_eq_of_seedLayer layer (by omega), seedDist_eq_of_seedLayer layer hi]
  · rw [seedDist_eq_n_iff.mpr h, seedDist_eq_n_iff.mpr fun ⟨i, hi, l⟩ ↦ h ⟨i, by omega, l⟩]

end Layers

section Positions

variable {n : ℕ} (L : StaticData74 n) (p : Fin L.count)

@[expose] public def siVert (a : ℕ) : ℕ :=
  if h : L.pieceStart p + a < n then (L.member ⟨L.pieceStart p + a, h⟩ : ℕ) else 0

@[expose] public noncomputable def siPt (point : Fin n → ℝ × ℝ) (a : ℕ) : ℝ × ℝ :=
  if h : L.pieceStart p + a < n then point (L.member ⟨L.pieceStart p + a, h⟩) else 0

@[expose] public noncomputable def siRow (G : SimpleGraph (Fin n)) (s : Fin n) (d a : ℕ) : ℕ :=
  if h : L.pieceStart p + a < n then
    seedDist (remGraph G (L.piece p)) {s} d (L.member ⟨L.pieceStart p + a, h⟩)
  else n

@[expose] public def siClose (point : Fin n → ℝ × ℝ) : ℕ → ℕ → Prop :=
  siCl (siPt L p point)

public theorem siRow_le (G : SimpleGraph (Fin n)) (s : Fin n) (d a : ℕ) :
    siRow L p G s d a ≤ n := by
  unfold siRow
  split_ifs
  · exact seedDist_le _ _ _ _
  · exact le_rfl

variable {L p}

public theorem si_mem_piece {point : Fin n → ℝ × ℝ} {Δ : ℕ} (hv : L.Valid point Δ) {a : ℕ}
    (ha : a < (L.piece p).card) (h : L.pieceStart p + a < n) :
    L.member ⟨L.pieceStart p + a, h⟩ ∈ L.piece p := by
  rw [L.mem_piece, hv.member_pieceOf_eq_iff]
  simp only []
  omega

public theorem si_exists_pos {point : Fin n → ℝ × ℝ} {Δ : ℕ} (hv : L.Valid point Δ) {v : Fin n}
    (hvP : v ∈ L.piece p) : ∃ a, ∃ h : L.pieceStart p + a < n, a < (L.piece p).card ∧
      L.member ⟨L.pieceStart p + a, h⟩ = v := by
  have hp := (hv.member_pieceOf_eq_iff p (L.member.symm v)).mp
    (by rw [Equiv.apply_symm_apply]; exact (L.mem_piece).mp hvP)
  refine ⟨(L.member.symm v : ℕ) - L.pieceStart p, by omega, by omega, ?_⟩
  have e : (⟨L.pieceStart p + ((L.member.symm v : ℕ) - L.pieceStart p), by omega⟩ : Fin n) =
      L.member.symm v := Fin.ext (by simp only []; omega)
  rw [e, Equiv.apply_symm_apply]

public theorem siStep_eq {G : SimpleGraph (Fin n)} {point : Fin n → ℝ × ℝ} {Δ : ℕ}
    (hG : G = thresholdGraph point 1) (hv : L.Valid point Δ) {s : Fin n}
    {d : ℕ} (hd : d + 1 < n) {t : ℕ} (ht : t < (L.piece p).card) :
    siPartial (siClose L p point) n d (siRow L p G s d) (L.piece p).card t =
      siRow L p G s (d + 1) t := by
  have fit := L.pieceStart_add_card_le p
  have htn : L.pieceStart p + t < n := by omega
  set v := L.member ⟨L.pieceStart p + t, htn⟩ with hvdef
  have rowt : ∀ c, siRow L p G s c t = seedDist (remGraph G (L.piece p)) {s} c v := by
    intro c
    unfold siRow
    rw [dite_eq_left htn]
  unfold siPartial
  rw [rowt, rowt, seedDist_succ_cut]
  by_cases h1 : seedDist (remGraph G (L.piece p)) {s} d v = n
  · rw [ite_eq_right (not_not.mpr h1)]
    have key : (∃ r < (L.piece p).card, siRow L p G s d r = d ∧ siClose L p point r t) ↔
        seedLayer (remGraph G (L.piece p)) {s} (d + 1) v := by
      rw [seedLayer_succ_iff]
      have unseen : ¬reachedBySeeds (remGraph G (L.piece p)) {s} d v := fun r ↦ by
        have none := seedDist_eq_n_iff.mp h1
        exact (not_reachedBySeeds_iff.mpr fun j hj l ↦ none ⟨j, hj, l⟩) r
      constructor
      · rintro ⟨r, hr, hrd, hcl⟩
        have hrn : L.pieceStart p + r < n := by omega
        set u := L.member ⟨L.pieceStart p + r, hrn⟩ with hudef
        have ru : siRow L p G s d r = seedDist (remGraph G (L.piece p)) {s} d u := by
          unfold siRow; rw [dite_eq_left hrn]
        rw [ru] at hrd
        have lu := (seedDist_eq_self_iff (by omega)).mp hrd
        refine ⟨unseen, u, lu, remGraph_adj.mpr ⟨?_, si_mem_piece hv hr hrn, si_mem_piece hv ht htn⟩⟩
        rw [hG]
        refine (show u ≠ v ∧ squaredSeparation (point u) (point v) ≤ 1 from ⟨fun e ↦ ?_, ?_⟩)
        · rw [e] at hrd
          omega
        · have pu : siPt L p point r = point u := by unfold siPt; rw [dite_eq_left hrn]
          have pv : siPt L p point t = point v := by unfold siPt; rw [dite_eq_left htn]
          unfold siClose siCl at hcl
          rwa [pu, pv] at hcl
      · rintro ⟨-, u, lu, adj⟩
        have uP := (remGraph_adj.mp adj).2.1
        obtain ⟨r, hrn, hr, rfl⟩ := si_exists_pos hv uP
        refine ⟨r, hr, ?_, ?_⟩
        · unfold siRow
          rw [dite_eq_left hrn]
          exact (seedDist_eq_self_iff (by omega)).mpr lu
        · have g := (remGraph_adj.mp adj).1
          rw [hG] at g
          have pu : siPt L p point r = point (L.member ⟨L.pieceStart p + r, hrn⟩) := by
            unfold siPt; rw [dite_eq_left hrn]
          have pv : siPt L p point t = point v := by unfold siPt; rw [dite_eq_left htn]
          unfold siClose siCl
          rw [pu, pv]
          exact (show _ ∧ squaredSeparation _ _ ≤ 1 from g).2
    by_cases h2 : seedLayer (remGraph G (L.piece p)) {s} (d + 1) v
    · rw [ite_eq_left ⟨h1, key.mpr h2⟩, ite_eq_left h2]
    · rw [ite_eq_right (fun h ↦ h2 (key.mp h.2)), ite_eq_right h2, h1]
  · rw [ite_eq_right (fun h ↦ h1 h.1), ite_eq_left h1]

public theorem siInit_eq {G : SimpleGraph (Fin n)} {sp t : ℕ} (hsp : L.pieceStart p + sp < n)
    (ht : L.pieceStart p + t < n) :
    siRow L p G (L.member ⟨L.pieceStart p + sp, hsp⟩) 0 t = (if t = sp then 0 else n) := by
  unfold siRow
  rw [dite_eq_left ht, seedDist_zero_cut]
  by_cases e : t = sp
  · subst e; simp
  · rw [ite_eq_right, ite_eq_right e]
    intro h
    have := congrArg Fin.val (L.member.injective h)
    simp only [] at this
    omega

public theorem siFinal_eq {G : SimpleGraph (Fin n)} {s : Fin n} (hs : s ∈ L.piece p) {t : ℕ}
    (ht : L.pieceStart p + t < n) :
    siRow L p G s ((L.piece p).card - 1) t = L.inDist G p s (L.member ⟨L.pieceStart p + t, ht⟩) := by
  have fit := L.pieceStart_add_card_le p
  unfold siRow StaticData74.inDist
  rw [dite_eq_left ht]
  exact seedDist_rem_cut_eq hs (by omega) (by omega)

public theorem siHits_sum_le (G : SimpleGraph (Fin n)) (s : Fin n) {M : ℕ} (hM : M ≤ n) (k : ℕ) :
    ∑ d ∈ Finset.range M, ((Finset.range k).filter fun r ↦ siRow L p G s d r = d).card ≤ k := by
  classical
  have swap : ∑ d ∈ Finset.range M, ((Finset.range k).filter fun r ↦ siRow L p G s d r = d).card =
      ∑ r ∈ Finset.range k, ((Finset.range M).filter fun d ↦ siRow L p G s d r = d).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [swap]
  calc ∑ r ∈ Finset.range k, ((Finset.range M).filter fun d ↦ siRow L p G s d r = d).card
      ≤ ∑ _r ∈ Finset.range k, 1 := by
        refine Finset.sum_le_sum fun r _ ↦ Finset.card_le_one.mpr fun a ha b hb ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_range] at ha hb
        unfold siRow at ha hb
        split_ifs at ha hb with h
        · have la := (seedDist_eq_self_iff (by omega)).mp ha.2
          have lb := (seedDist_eq_self_iff (by omega)).mp hb.2
          exact seedLayer_unique la lb
        · omega
    _ = k := by simp

end Positions

public structure SiEnv {w : ℕ} (m : Mem w) (n k MS I1 : ℕ) (vert : ℕ → ℕ) (q : ℕ → ℝ × ℝ) :
    Prop where
  nCell : Holds m dir74N n
  kCell : Holds m 130 k
  msCell : Holds m 131 MS
  iCell : Holds m 132 I1
  mem : ∀ t < k, Holds m (MS + t) (vert t)
  xs : ∀ t < k, m (BitVec.ofNat w (I1 + 2 * vert t)) = some (.real (q t).1)
  ys : ∀ t < k, m (BitVec.ofNat w (I1 + 2 * vert t + 1)) = some (.real (q t).2)

public structure SiLay (w n k MS I1 : ℕ) (vert : ℕ → ℕ) (lo hi : ℕ) : Prop where
  ms : 256 ≤ MS
  i1 : 256 ≤ I1
  msLo : MS + k ≤ lo
  coord : ∀ t < k, I1 + 2 * vert t + 2 ≤ lo
  loHi : lo ≤ hi
  hiFit : hi < 2 ^ w
  nLo : n < lo

public theorem SiLay.mono {w n k MS I1 lo hi lo' hi' : ℕ} {vert : ℕ → ℕ}
    (h : SiLay w n k MS I1 vert lo hi) (hlo : lo ≤ lo') (hle : lo' ≤ hi') (hhi : hi' ≤ hi) :
    SiLay w n k MS I1 vert lo' hi' :=
  ⟨h.ms, h.i1, by have := h.msLo; omega, fun t ht ↦ by have := h.coord t ht; omega, hle,
    by have := h.hiFit; omega, by have := h.nLo; omega⟩

public theorem SiEnv.of_frame {w n k MS I1 lo hi : ℕ} {vert : ℕ → ℕ} {q : ℕ → ℝ × ℝ}
    {m m' : Mem w} {W : ℕ → Prop} (env : SiEnv m n k MS I1 vert q)
    (lay : SiLay w n k MS I1 vert lo hi) (f : FrameOn W m m')
    (hW : ∀ a, W a → (133 ≤ a ∧ a < 151) ∨ lo ≤ a) : SiEnv m' n k MS I1 vert q := by
  obtain ⟨ms, i1, msLo, coord, loHi, hiFit, nLo⟩ := lay
  have rd : ∀ a, a < lo → (a < 133 ∨ 151 ≤ a) → m' (BitVec.ofNat w a) = m (BitVec.ofNat w a) :=
    fun a h1 h2 ↦ f.read (by omega) (fun hw ↦ by have := hW a hw; omega)
  have hN : dir74N = 193 := rfl
  refine ⟨?_, ?_, ?_, ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [Holds, rd _ (by omega) (by omega)]; exact env.nCell
  · rw [Holds, rd _ (by omega) (by omega)]; exact env.kCell
  · rw [Holds, rd _ (by omega) (by omega)]; exact env.msCell
  · rw [Holds, rd _ (by omega) (by omega)]; exact env.iCell
  · rw [Holds, rd _ (by omega) (by omega)]; exact env.mem t ht
  · have := coord t ht
    rw [rd _ (by omega) (by omega)]; exact env.xs t ht
  · have := coord t ht
    rw [rd _ (by omega) (by omega)]; exact env.ys t ht

@[expose] public def siCondStore (e src ptr : ℕ) : Stmt :=
  iteCell e skipStmt (storeWordDeref src ptr 0)

public theorem siCondStore_spec {w e src ptr p a c : ℕ} {b : Bool} {m : Mem w}
    (eCell : m (BitVec.ofNat w e) = some (.word (bitWord w b)))
    (sCell : Holds m src a) (pCell : Holds m ptr p) (old : Holds m p c)
    (oneFits : 1 < 2 ^ w := by omega) (eFits : e < 2 ^ w := by omega)
    (srcFits : src < 2 ^ w := by omega) (ptrFits : ptr < 2 ^ w := by omega) :
    MemSpec (siCondStore e src ptr) m fun k m' ↦
      m' = cellUpdate m p (.word (BitVec.ofNat w (if b then a else c))) ∧ k ≤ 10 := by
  unfold siCondStore
  cases b
  · refine MemSpec.iteCell_zero eCell (MemSpec.mono (skipStmt_spec m) ?_)
    rintro k m' ⟨rfl, rfl⟩
    refine ⟨?_, by omega⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    funext x
    unfold cellUpdate
    split_ifs with h
    · rw [h]
      exact old
    · rfl
  · refine MemSpec.iteCell_nonzero eCell (one_ne_zero_bitvec oneFits)
      (MemSpec.mono (storeWordDeref_spec sCell pCell) ?_)
    rintro k m' ⟨rfl, rfl⟩
    exact ⟨by simp, by omega⟩

@[expose] public noncomputable def siNew (n d1 : ℕ) (c : ℝ × ℝ) (q : ℕ → ℝ × ℝ) (cur : ℕ → ℕ)
    (t : ℕ) : ℕ :=
  open Classical in
  if cur t = n ∧ squaredSeparation c (q t) ≤ 1 then d1 else cur t

public theorem siNew_eq_bool (n d1 : ℕ) (c : ℝ × ℝ) (q : ℕ → ℝ × ℝ) (cur : ℕ → ℕ) (t : ℕ) :
    (if (decide (cur t = n) && decide (squaredSeparation c ((q t).1, (q t).2) ≤ 1)) = true
      then d1 else cur t) = siNew n d1 c q cur t := by
  unfold siNew
  simp only [Prod.mk.eta]
  by_cases h : cur t = n ∧ squaredSeparation c (q t) ≤ 1
  · rw [ite_eq_left h, ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact h)]
  · rw [ite_eq_right h, ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact h)]

@[expose] public def siTBody : Stmt :=
  .seq (derefWordCell 143 0 146)
  (.seq (wordOpCell .eq 146 146 dir74N)
  (.seq (derefWordCell 144 0 145)
  (.seq (bumpCell 145 132 145 2)
  (.seq (nearCell 145 148 147)
  (.seq (wordOpCell .and 146 146 147)
  (.seq (siCondStore 146 138 143)
  (.seq (addConstCell 143 143 1)
  (.seq (addConstCell 144 144 1) (subConstCell 142 142 1)))))))))

@[expose] public def siTLoop : Stmt := whileCell 142 siTBody

public theorem siTLoop_spec {w n k MS I1 Rs d1 : ℕ} {vert cur : ℕ → ℕ} {q : ℕ → ℝ × ℝ}
    {xc yc : ℝ} {m : Mem w}
    (env : SiEnv m n k MS I1 vert q) (lay : SiLay w n k MS I1 vert Rs (Rs + k))
    (curLe : ∀ t < k, cur t ≤ n) (d1Le : d1 ≤ n)
    (row : ∀ t < k, Holds m (Rs + t) (cur t))
    (d1Cell : Holds m 138 d1) (xcCell : m (BitVec.ofNat w 148) = some (.real xc))
    (ycCell : m (BitVec.ofNat w 149) = some (.real yc))
    (cnt : Holds m 142 k) (ptr : Holds m 143 Rs) (pm : Holds m 144 MS) :
    MemSpec siTLoop m fun c m' ↦
      (∀ t < k, Holds m' (Rs + t) (siNew n d1 (xc, yc) q cur t)) ∧
      FrameOn (fun a ↦ (142 ≤ a ∧ a < 148) ∨ (Rs ≤ a ∧ a < Rs + k)) m m' ∧ c ≤ 88 * k + 3 := by
  have lay' := lay
  obtain ⟨ms, i1, msLo, coord, loHi, hiFit, nLo⟩ := lay
  have hN : dir74N = 193 := rfl
  refine MemSpec.mono (MemSpec.countdown_const (c := 84)
    (fun i m' ↦ i ≤ k ∧ Holds m' 142 i ∧ Holds m' 143 (Rs + (k - i)) ∧
      Holds m' 144 (MS + (k - i)) ∧
      (∀ t < k, Holds m' (Rs + t) (if t < k - i then siNew n d1 (xc, yc) q cur t else cur t)) ∧
      FrameOn (fun a ↦ (142 ≤ a ∧ a < 148) ∨ (Rs ≤ a ∧ a < Rs + k)) m m')
    (by omega) ?_ ?_ (N := k) ?_) ?_
  · rintro i m' ⟨hle, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hle, hcnt, hptr, hpm, done, f⟩
    have ht : k - (i + 1) < k := by omega
    obtain ⟨nC, -, -, iC, memC, xC, yC⟩ :=
      env.of_frame lay' f (fun a h ↦ by omega)
    have rc : Holds m₁ (Rs + (k - (i + 1))) (cur (k - (i + 1))) := by
      have := done _ ht
      rwa [ite_eq_right (by omega)] at this
    have rc0 : Holds m₁ (Rs + (k - (i + 1)) + 0) (cur (k - (i + 1))) := by simpa using rc
    have rm : Holds m₁ (MS + (k - (i + 1)) + 0) (vert (k - (i + 1))) := by
      simpa using memC _ ht
    have rx := xC _ ht
    have ry := yC _ ht
    have cl := coord _ ht
    have cL := curLe _ ht
    have r138 : Holds m₁ 138 d1 := by rw [Holds, f.read (by omega) (by omega)]; exact d1Cell
    have r148 : m₁ (BitVec.ofNat w 148) = some (.real xc) := by
      rw [f.read (by omega) (by omega)]; exact xcCell
    have r149 : m₁ (BitVec.ofNat w (148 + 1)) = some (.real yc) := by
      rw [f.read (by omega) (by omega)]; exact ycCell
    unfold siTBody
    mstep derefWordCell_spec hptr rc0
    mstep wordOpCell_spec (op := .eq) (by cell_read) (by cell_read)
      (evalWordBinary_eq_ofNat (w := w) (a := cur (k - (i + 1))) (b := n) (by omega) (by omega))
    mstep derefWordCell_spec (by cell_read) (by cell_read)
    mstep bumpCell_spec (mult := 2) (by cell_read) (by cell_read)
    mstep nearCell_spec (p := I1 + 2 * vert (k - (i + 1))) (by cell_read) (by cell_read)
      (by cell_read) (by cell_read) (by cell_read)
    mstep wordOpCell_spec (op := .and) (by cell_read) (by cell_read)
      (evalWordBinary_and_bitWord w _ _)
    refine MemSpec.bind (siCondStore_spec (p := Rs + (k - (i + 1))) (a := d1)
      (c := cur (k - (i + 1))) (by cell_read) (by vr_read r138) (by vr_read hptr) (by vr_read rc)) ?_
    rintro k₇ _ ⟨rfl, hk₇⟩
    mstep addConstCell_spec (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mlast subConstCell_spec (by cell_read)
    refine ⟨⟨by omega, by vr_val, by vr_val, by vr_val, ?_, ?_⟩, by omega⟩
    · intro t' ht'
      by_cases e : t' = k - (i + 1)
      · subst e
        rw [ite_eq_left (show k - (i + 1) < k - i by omega)]
        simp (disch := omega) only [Holds, cellUpdate_other, cellUpdate_same]
        rw [siNew_eq_bool]
      · have old := done t' ht'
        by_cases h2 : t' < k - (i + 1)
        · rw [ite_eq_left h2] at old
          rw [ite_eq_left (show t' < k - i by omega)]
          simp (disch := omega) only [Holds, cellUpdate_other]
          exact old
        · rw [ite_eq_right h2] at old
          rw [ite_eq_right (show ¬ (t' < k - i) by omega)]
          simp (disch := omega) only [Holds, cellUpdate_other]
          exact old
    · vr_frame
  · refine ⟨le_rfl, cnt, by simpa using ptr, by simpa using pm,
      fun t ht ↦ by rw [ite_eq_right (by omega)]; exact row t ht, FrameOn.refl _ _⟩
  · rintro c m' ⟨⟨-, -, -, -, done, f⟩, hc⟩
    refine ⟨fun t ht ↦ ?_, f, by omega⟩
    have := done t ht
    rwa [ite_eq_left (by omega)] at this

public theorem SiEnv.update {w n k MS I1 lo hi a : ℕ} {vert : ℕ → ℕ} {q : ℕ → ℝ × ℝ}
    {m : Mem w} {v : Value w} (env : SiEnv m n k MS I1 vert q)
    (lay : SiLay w n k MS I1 vert lo hi) (h1 : 133 ≤ a) (h2 : a < 151) :
    SiEnv (cellUpdate m a v) n k MS I1 vert q := by
  have := lay.hiFit
  have := lay.ms
  have := lay.msLo
  have := lay.loHi
  exact env.of_frame lay (W := fun x ↦ x = a)
    (FrameOn.update (FrameOn.refl _ _) (by omega) rfl) (fun x hx ↦ by omega)

@[expose] public def siRHit : Stmt :=
  .seq (derefWordCell 141 0 145)
  (.seq (bumpCell 145 132 145 2)
  (.seq (derefRealCell 145 0 148)
  (.seq (derefRealCell 145 1 149)
  (.seq (copyWordCell 130 142)
  (.seq (copyWordCell 135 143)
  (.seq (copyWordCell 131 144) siTLoop))))))

public theorem siRHit_spec {w n k MS I1 Rs d1 r : ℕ} {vert cur : ℕ → ℕ} {q : ℕ → ℝ × ℝ}
    {m : Mem w} (env : SiEnv m n k MS I1 vert q) (lay : SiLay w n k MS I1 vert Rs (Rs + k))
    (curLe : ∀ t < k, cur t ≤ n) (d1Le : d1 ≤ n) (row : ∀ t < k, Holds m (Rs + t) (cur t))
    (hr : r < k) (d1Cell : Holds m 138 d1) (rsCell : Holds m 135 Rs)
    (pmr : Holds m 141 (MS + r)) :
    MemSpec siRHit m fun c m' ↦
      (∀ t < k, Holds m' (Rs + t) (siNew n d1 (q r) q cur t)) ∧
      FrameOn (fun a ↦ (142 ≤ a ∧ a < 150) ∨ (Rs ≤ a ∧ a < Rs + k)) m m' ∧ c ≤ 88 * k + 45 := by
  have lay' := lay
  obtain ⟨ms, i1, msLo, coord, loHi, hiFit, nLo⟩ := lay
  obtain ⟨nC, kC, msC, iC, memC, xC, yC⟩ := id env
  have rm : Holds m (MS + r + 0) (vert r) := by simpa using memC r hr
  have rx : m (BitVec.ofNat w (I1 + 2 * vert r + 0)) = some (.real (q r).1) := by
    simpa using xC r hr
  have ry := yC r hr
  have cl := coord r hr
  unfold siRHit
  mstep derefWordCell_spec pmr rm
  mstep bumpCell_spec (mult := 2) (by vr_read iC) (by cell_read)
  mstep derefRealCell_spec (by cell_read) (by cell_read)
  mstep derefRealCell_spec (by cell_read) (by cell_read)
  mstep copyWordCell_spec (by vr_read kC)
  mstep copyWordCell_spec (by vr_read rsCell)
  mstep copyWordCell_spec (by vr_read msC)
  refine MemSpec.mono (siTLoop_spec (xc := (q r).1) (yc := (q r).2)
    (env.of_frame lay' (W := fun a ↦ 133 ≤ a ∧ a < 151) (by vr_frame) (fun a h ↦ by omega))
    lay' curLe d1Le
    (fun t ht ↦ by simp (disch := omega) only [Holds, cellUpdate_other]; exact row t ht)
    (by vr_read d1Cell) (by cell_read) (by cell_read) (by vr_read) (by vr_read) (by vr_read)) ?_
  rintro c m' ⟨rows, f, hc⟩
  refine ⟨fun t ht ↦ ?_, FrameOn.trans ?_ (f.mono fun a h ↦ by omega), by omega⟩
  · have := rows t ht
    rwa [Prod.mk.eta] at this
  · vr_frame

public theorem siRIte_spec {w n k MS I1 Rs d j : ℕ} {vert R : ℕ → ℕ} {q : ℕ → ℝ × ℝ}
    {m : Mem w} (env : SiEnv m n k MS I1 vert q) (lay : SiLay w n k MS I1 vert Rs (Rs + k))
    (RLe : ∀ t < k, R t ≤ n) (hd : d + 1 < n) (hj : j < k)
    (row : ∀ t < k, Holds m (Rs + t) (siPartial (siCl q) n d R j t))
    (eCell : m (BitVec.ofNat w 146) = some (.word (bitWord w (decide (R j = d)))))
    (d1Cell : Holds m 138 (d + 1)) (rsCell : Holds m 135 Rs) (pmr : Holds m 141 (MS + j)) :
    MemSpec (iteCell 146 skipStmt siRHit) m fun c m' ↦
      (∀ t < k, Holds m' (Rs + t) (siPartial (siCl q) n d R (j + 1) t)) ∧
      FrameOn (fun a ↦ (142 ≤ a ∧ a < 150) ∨ (Rs ≤ a ∧ a < Rs + k)) m m' ∧
      c ≤ 5 + (if R j = d then 88 * k + 43 else 0) := by
  have hiFit := lay.hiFit
  have ms := lay.ms
  have msLo := lay.msLo
  by_cases hj' : R j = d
  · rw [decide_eq_true hj'] at eCell
    refine MemSpec.iteCell_nonzero eCell (one_ne_zero_bitvec (by omega))
      (MemSpec.mono (siRHit_spec env lay (fun t ht ↦ siPartial_le (by omega) (RLe t ht) j)
        (by omega) row hj d1Cell rsCell pmr) ?_)
    rintro c m' ⟨rows, f, hc⟩
    refine ⟨fun t ht ↦ ?_, f, by rw [ite_eq_left hj']; omega⟩
    have e : siNew n (d + 1) (q j) q (siPartial (siCl q) n d R j) t =
        siPartial (siCl q) n d R (j + 1) t := by
      rw [siPartial_succ_of_eq (by omega) hj' t]
      unfold siNew
      by_cases h : siPartial (siCl q) n d R j t = n ∧ siCl q j t
      · rw [ite_eq_left h]
        exact ite_eq_left h
      · rw [ite_eq_right h]
        exact ite_eq_right h
    rw [← e]
    exact rows t ht
  · refine MemSpec.iteCell_zero (by rw [eCell, decide_eq_false hj']; try rfl)
      (MemSpec.mono (skipStmt_spec m) ?_)
    rintro c m' ⟨rfl, rfl⟩
    refine ⟨fun t ht ↦ ?_, FrameOn.refl _ _, by rw [ite_eq_right hj']⟩
    rw [siPartial_succ_of_ne hj']
    exact row t ht

@[expose] public def siRBody : Stmt :=
  .seq (derefWordCell 140 0 146)
  (.seq (wordOpCell .eq 146 146 137)
  (.seq (iteCell 146 skipStmt siRHit)
  (.seq (addConstCell 140 140 1)
  (.seq (addConstCell 141 141 1) (subConstCell 139 139 1)))))

@[expose] public def siRLoop : Stmt := whileCell 139 siRBody

public theorem siCount_sum (k X d : ℕ) (R : ℕ → ℕ) :
    ∑ i ∈ Finset.range k, ((37 + if R (k - (i + 1)) = d then X else 0) + 4) =
      41 * k + X * ((Finset.range k).filter fun r ↦ R r = d).card := by
  have e : ∀ i ∈ Finset.range k, ((37 + if R (k - (i + 1)) = d then X else 0) + 4) =
      41 + (fun j ↦ if R j = d then X else 0) (k - 1 - i) := by
    intro i _
    simp only []
    rw [show k - (i + 1) = k - 1 - i by omega]
    omega
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib,
    Finset.sum_range_reflect (fun j ↦ if R j = d then X else 0) k]
  simp only [Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const, Finset.card_range,
    smul_eq_mul]
  ring

public theorem siRLoop_spec {w n k MS I1 Rs d : ℕ} {vert R : ℕ → ℕ} {q : ℕ → ℝ × ℝ}
    {m : Mem w} (env : SiEnv m n k MS I1 vert q) (lay : SiLay w n k MS I1 vert Rs (Rs + k))
    (RLe : ∀ t < k, R t ≤ n) (hd : d + 1 < n) (row : ∀ t < k, Holds m (Rs + t) (R t))
    (dCell : Holds m 137 d) (d1Cell : Holds m 138 (d + 1)) (rsCell : Holds m 135 Rs)
    (cnt : Holds m 139 k) (ptr : Holds m 140 Rs) (pm : Holds m 141 MS) :
    MemSpec siRLoop m fun c m' ↦
      (∀ t < k, Holds m' (Rs + t) (siPartial (siCl q) n d R k t)) ∧
      FrameOn (fun a ↦ (139 ≤ a ∧ a < 150) ∨ (Rs ≤ a ∧ a < Rs + k)) m m' ∧
      c ≤ 41 * k + (88 * k + 43) * ((Finset.range k).filter fun r ↦ R r = d).card + 3 := by
  have lay' := lay
  obtain ⟨ms, i1, msLo, coord, loHi, hiFit, nLo⟩ := lay
  refine MemSpec.mono (MemSpec.countdown
    (cost := fun i ↦ 37 + if R (k - (i + 1)) = d then 88 * k + 43 else 0)
    (fun i m' ↦ i ≤ k ∧ Holds m' 139 i ∧ Holds m' 140 (Rs + (k - i)) ∧
      Holds m' 141 (MS + (k - i)) ∧
      (∀ t < k, Holds m' (Rs + t) (siPartial (siCl q) n d R (k - i) t)) ∧
      FrameOn (fun a ↦ (139 ≤ a ∧ a < 150) ∨ (Rs ≤ a ∧ a < Rs + k)) m m')
    (by omega) ?_ ?_ (N := k) ?_) ?_
  · rintro i m' ⟨hle, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hle, hcnt, hptr, hpm, done, f⟩
    have hj : k - (i + 1) < k := by omega
    have env₁ := env.of_frame lay' f (fun a h ↦ by omega)
    have r137 : Holds m₁ 137 d := by rw [Holds, f.read (by omega) (by omega)]; exact dCell
    have r138 : Holds m₁ 138 (d + 1) := by rw [Holds, f.read (by omega) (by omega)]; exact d1Cell
    have r135 : Holds m₁ 135 Rs := by rw [Holds, f.read (by omega) (by omega)]; exact rsCell
    have rc : Holds m₁ (Rs + (k - (i + 1)) + 0)
        (siPartial (siCl q) n d R (k - (i + 1)) (k - (i + 1))) := by
      simpa using done _ hj
    have cle := siPartial_le (cl := siCl q) (d := d) (by omega) (RLe _ hj) (k - (i + 1))
    unfold siRBody
    mstep derefWordCell_spec hptr rc
    mstep wordOpCell_spec (op := .eq) (by cell_read) (by vr_read r137)
      (evalWordBinary_eq_ofNat (w := w)
        (a := siPartial (siCl q) n d R (k - (i + 1)) (k - (i + 1))) (b := d) (by omega) (by omega))
    refine MemSpec.bind (siRIte_spec (j := k - (i + 1))
      (env₁.of_frame lay' (W := fun a ↦ 133 ≤ a ∧ a < 151) (by vr_frame) (fun a h ↦ by omega))
      lay' RLe hd hj
      (fun t ht ↦ by simp (disch := omega) only [Holds, cellUpdate_other]; exact done t ht)
      (by simp only [cellUpdate_same, siPartial_self_iff (show d ≠ n by omega)])
      (by vr_read r138) (by vr_read r135) (by vr_read hpm)) ?_
    rintro c₃ m₃ ⟨rows3, f3, hc3⟩
    have r140 : Holds m₃ 140 (Rs + (k - (i + 1))) := by
      rw [Holds, f3.read (by omega) (by omega)]; vr_read hptr
    have r141 : Holds m₃ 141 (MS + (k - (i + 1))) := by
      rw [Holds, f3.read (by omega) (by omega)]; vr_read hpm
    have r139 : Holds m₃ 139 (i + 1) := by
      rw [Holds, f3.read (by omega) (by omega)]; vr_read hcnt
    have f13 : FrameOn (fun a ↦ (139 ≤ a ∧ a < 150) ∨ (Rs ≤ a ∧ a < Rs + k)) m₁ m₃ :=
      FrameOn.trans (by vr_frame) (f3.mono fun a h ↦ by omega)
    mstep addConstCell_spec r140
    mstep addConstCell_spec (by vr_read r141)
    mlast subConstCell_spec (by vr_read r139)
    refine ⟨⟨by omega, by vr_val, by vr_val, by vr_val, fun t ht ↦ ?_, ?_⟩, by omega⟩
    · rw [show k - i = k - (i + 1) + 1 by omega]
      simp (disch := omega) only [Holds, cellUpdate_other]
      exact rows3 t ht
    · exact f.trans (by vr_frame)
  · refine ⟨le_rfl, cnt, by simpa using ptr, by simpa using pm, fun t ht ↦ ?_, FrameOn.refl _ _⟩
    rw [Nat.sub_self, siPartial_zero]
    exact row t ht
  · rintro c m' ⟨⟨-, -, -, -, done, f⟩, hc⟩
    refine ⟨fun t ht ↦ by simpa using done t ht, f, ?_⟩
    rw [siCount_sum] at hc
    exact hc

@[expose] public def siLBody : Stmt :=
  .seq (copyWordCell 130 139)
  (.seq (copyWordCell 135 140)
  (.seq (copyWordCell 131 141)
  (.seq siRLoop
  (.seq (addConstCell 137 137 1)
  (.seq (addConstCell 138 138 1) (subConstCell 136 136 1))))))

@[expose] public def siLLoop : Stmt := whileCell 136 siLBody

public theorem siLayer_sum (M a X : ℕ) (H : ℕ → ℕ) :
    ∑ j ∈ Finset.range M, (a + X * H (M - (j + 1)) + 4) =
      (a + 4) * M + X * ∑ d ∈ Finset.range M, H d := by
  have e : ∀ j ∈ Finset.range M, a + X * H (M - (j + 1)) + 4 =
      (a + 4) + (fun d ↦ X * H d) (M - 1 - j) := by
    intro j _
    simp only []
    rw [show M - (j + 1) = M - 1 - j by omega]
    omega
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib,
    Finset.sum_range_reflect (fun d ↦ X * H d) M, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

public theorem siLLoop_spec {w n k MS I1 Rs : ℕ} {vert : ℕ → ℕ} {q : ℕ → ℝ × ℝ}
    {A : ℕ → ℕ → ℕ} {m : Mem w} (env : SiEnv m n k MS I1 vert q)
    (lay : SiLay w n k MS I1 vert Rs (Rs + k)) (hkn : k ≤ n)
    (ALe : ∀ d, ∀ t < k, A d t ≤ n)
    (step : ∀ d, d + 1 < k → ∀ t < k, siPartial (siCl q) n d (A d) k t = A (d + 1) t)
    (row : ∀ t < k, Holds m (Rs + t) (A 0 t))
    (dCell : Holds m 137 0) (d1Cell : Holds m 138 1) (rsCell : Holds m 135 Rs)
    (cnt : Holds m 136 (k - 1)) :
    MemSpec siLLoop m fun c m' ↦
      (∀ t < k, Holds m' (Rs + t) (A (k - 1) t)) ∧
      FrameOn (fun a ↦ (136 ≤ a ∧ a < 150) ∨ (Rs ≤ a ∧ a < Rs + k)) m m' ∧
      c ≤ (41 * k + 37) * (k - 1) + (88 * k + 43) *
        (∑ d ∈ Finset.range (k - 1), ((Finset.range k).filter fun r ↦ A d r = d).card) + 3 := by
  have lay' := lay
  obtain ⟨ms, i1, msLo, coord, loHi, hiFit, nLo⟩ := lay
  refine MemSpec.mono (MemSpec.countdown
    (cost := fun j ↦ 41 * k + 33 + (88 * k + 43) *
      ((Finset.range k).filter fun r ↦ A (k - 1 - (j + 1)) r = k - 1 - (j + 1)).card)
    (fun j m' ↦ j ≤ k - 1 ∧ Holds m' 136 j ∧ Holds m' 137 (k - 1 - j) ∧
      Holds m' 138 (k - 1 - j + 1) ∧ (∀ t < k, Holds m' (Rs + t) (A (k - 1 - j) t)) ∧
      FrameOn (fun a ↦ (136 ≤ a ∧ a < 150) ∨ (Rs ≤ a ∧ a < Rs + k)) m m')
    (by omega) ?_ ?_ (N := k - 1) ?_) ?_
  · rintro j m' ⟨hle, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro j m₁ ⟨hle, hcnt, hd, hd1, done, f⟩
    have env₁ := env.of_frame lay' f (fun a h ↦ by omega)
    obtain ⟨-, kC, msC, -, -, -, -⟩ := id env₁
    have r135 : Holds m₁ 135 Rs := by rw [Holds, f.read (by omega) (by omega)]; exact rsCell
    unfold siLBody
    mstep copyWordCell_spec (by vr_read kC)
    mstep copyWordCell_spec (by vr_read r135)
    mstep copyWordCell_spec (by vr_read msC)
    refine MemSpec.bind (siRLoop_spec (d := k - 1 - (j + 1)) (R := A (k - 1 - (j + 1)))
      (env₁.of_frame lay' (W := fun a ↦ 133 ≤ a ∧ a < 151) (by vr_frame) (fun a h ↦ by omega))
      lay' (ALe _) (by omega)
      (fun t ht ↦ by simp (disch := omega) only [Holds, cellUpdate_other]; exact done t ht)
      (by vr_read hd) (by vr_read hd1) (by vr_read r135) (by vr_read) (by vr_read)
      (by vr_read)) ?_
    rintro c₄ m₄ ⟨rows4, f4, hc4⟩
    have r137 : Holds m₄ 137 (k - 1 - (j + 1)) := by
      rw [Holds, f4.read (by omega) (by omega)]; vr_read hd
    have r138 : Holds m₄ 138 (k - 1 - (j + 1) + 1) := by
      rw [Holds, f4.read (by omega) (by omega)]; vr_read hd1
    have r136 : Holds m₄ 136 (j + 1) := by
      rw [Holds, f4.read (by omega) (by omega)]; vr_read hcnt
    have f14 : FrameOn (fun a ↦ (136 ≤ a ∧ a < 150) ∨ (Rs ≤ a ∧ a < Rs + k)) m₁ m₄ :=
      FrameOn.trans (by vr_frame) (f4.mono fun a h ↦ by omega)
    mstep addConstCell_spec r137
    mstep addConstCell_spec (by vr_read r138)
    mlast subConstCell_spec (by vr_read r136)
    refine ⟨⟨by omega, by vr_val, by vr_val, by vr_val, fun t ht ↦ ?_, ?_⟩, by omega⟩
    · rw [show k - 1 - j = k - 1 - (j + 1) + 1 by omega,
        ← step _ (by omega) t ht]
      simp (disch := omega) only [Holds, cellUpdate_other]
      exact rows4 t ht
    · exact f.trans (by vr_frame)
  · exact ⟨le_rfl, cnt, by simpa using dCell, by simpa using d1Cell,
      fun t ht ↦ by simpa using row t ht, FrameOn.refl _ _⟩
  · rintro c m' ⟨⟨-, -, -, -, done, f⟩, hc⟩
    refine ⟨fun t ht ↦ by simpa using done t ht, f, ?_⟩
    rw [siLayer_sum (k - 1) (41 * k + 33) (88 * k + 43)
      (fun d ↦ ((Finset.range k).filter fun r ↦ A d r = d).card)] at hc
    exact hc

@[expose] public def siFillBody : Stmt :=
  .seq (storeWordDeref dir74N 143 0) (.seq (addConstCell 143 143 1) (subConstCell 142 142 1))

@[expose] public def siFill : Stmt := whileCell 142 siFillBody

public theorem siFill_spec {w n k Rs : ℕ} {m : Mem w} (lo : 256 ≤ Rs) (fit : Rs + k < 2 ^ w)
    (nCell : Holds m dir74N n) (cnt : Holds m 142 k) (ptr : Holds m 143 Rs) :
    MemSpec siFill m fun c m' ↦
      (∀ t < k, Holds m' (Rs + t) n) ∧
      FrameOn (fun a ↦ (142 ≤ a ∧ a < 144) ∨ (Rs ≤ a ∧ a < Rs + k)) m m' ∧ c ≤ 23 * k + 3 := by
  have hN : dir74N = 193 := rfl
  refine MemSpec.mono (MemSpec.countdown_const (c := 19)
    (fun i m' ↦ i ≤ k ∧ Holds m' 142 i ∧ Holds m' 143 (Rs + (k - i)) ∧
      (∀ t < k - i, Holds m' (Rs + t) n) ∧
      FrameOn (fun a ↦ (142 ≤ a ∧ a < 144) ∨ (Rs ≤ a ∧ a < Rs + k)) m m')
    (by omega) ?_ ?_ (N := k) ?_) ?_
  · rintro i m' ⟨hle, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hle, hcnt, hptr, done, f⟩
    have rn : Holds m₁ dir74N n := by rw [Holds, f.read (by omega) (by omega)]; exact nCell
    unfold siFillBody
    mstep storeWordDeref_spec (p := Rs + (k - (i + 1))) rn hptr
    mstep addConstCell_spec (by cell_read)
    mlast subConstCell_spec (by cell_read)
    refine ⟨⟨by omega, by vr_val, by vr_val, fun t ht ↦ ?_, by vr_frame⟩, by omega⟩
    by_cases e : t = k - (i + 1)
    · subst e
      simp (disch := omega) only [Holds, cellUpdate_other, cellUpdate_same, Nat.add_zero]
    · have old := done t (by omega)
      simp (disch := omega) only [Holds, cellUpdate_other]
      exact old
  · exact ⟨le_rfl, cnt, by simpa using ptr, fun t ht ↦ by omega, FrameOn.refl _ _⟩
  · rintro c m' ⟨⟨-, -, -, done, f⟩, hc⟩
    exact ⟨fun t ht ↦ done t (by omega), f, by omega⟩

@[expose] public def siSBody : Stmt :=
  .seq (copyWordCell 130 142)
  (.seq (copyWordCell 135 143)
  (.seq siFill
  (.seq (bumpCell 143 135 134 1)
  (.seq (storeConstCell 0 146)
  (.seq (storeWordDeref 146 143 0)
  (.seq (storeConstCell 0 137)
  (.seq (storeConstCell 1 138)
  (.seq (subConstCell 136 130 1)
  (.seq siLLoop
  (.seq (addConstCell 134 134 1)
  (.seq (bumpCell 135 135 130 1) (subConstCell 133 133 1))))))))))))

public theorem siSBody_spec {w n k MS I1 Rs sp c : ℕ} {vert : ℕ → ℕ} {q : ℕ → ℝ × ℝ}
    {A : ℕ → ℕ → ℕ} {m : Mem w} (env : SiEnv m n k MS I1 vert q)
    (lay : SiLay w n k MS I1 vert Rs (Rs + k)) (hsp : sp < k) (hkn : k ≤ n)
    (A0 : ∀ t < k, A 0 t = if t = sp then 0 else n)
    (ALe : ∀ d, ∀ t < k, A d t ≤ n)
    (step : ∀ d, d + 1 < k → ∀ t < k, siPartial (siCl q) n d (A d) k t = A (d + 1) t)
    (hits : ∑ d ∈ Finset.range (k - 1), ((Finset.range k).filter fun r ↦ A d r = d).card ≤ k)
    (cntS : Holds m 133 (c + 1)) (spC : Holds m 134 sp) (rsC : Holds m 135 Rs) :
    MemSpec siSBody m fun c' m' ↦
      (∀ t < k, Holds m' (Rs + t) (A (k - 1) t)) ∧ Holds m' 133 c ∧ Holds m' 134 (sp + 1) ∧
      Holds m' 135 (Rs + k) ∧
      FrameOn (fun a ↦ (133 ≤ a ∧ a < 150) ∨ (Rs ≤ a ∧ a < Rs + k)) m m' ∧
      c' ≤ 129 * k ^ 2 + 103 * k + 64 := by
  have lay' := lay
  obtain ⟨ms, i1, msLo, coord, loHi, hiFit, nLo⟩ := lay
  obtain ⟨nC, kC, msC, -, -, -, -⟩ := id env
  have hN : dir74N = 193 := rfl
  unfold siSBody
  mstep copyWordCell_spec (by vr_read kC)
  mstep copyWordCell_spec (by vr_read rsC)
  refine MemSpec.bind (siFill_spec (by omega) hiFit (by vr_read nC) (by vr_read)
    (by vr_read)) ?_
  rintro c₁ m₁ ⟨fill, f1, hc1⟩
  have fA : FrameOn (fun a ↦ (133 ≤ a ∧ a < 150) ∨ (Rs ≤ a ∧ a < Rs + k)) m m₁ :=
    FrameOn.trans (by vr_frame) (f1.mono fun a h ↦ by omega)
  have env₁ := env.of_frame lay' fA (fun a h ↦ by omega)
  obtain ⟨-, kC1, -, -, -, -, -⟩ := id env₁
  have r135 : Holds m₁ 135 Rs := by rw [Holds, f1.read (by omega) (by omega)]; vr_read rsC
  have r134 : Holds m₁ 134 sp := by rw [Holds, f1.read (by omega) (by omega)]; vr_read spC
  have r133 : Holds m₁ 133 (c + 1) := by rw [Holds, f1.read (by omega) (by omega)]; vr_read cntS
  mstep bumpCell_spec (mult := 1) r135 r134
  mstep storeConstCell_spec
  mstep storeWordDeref_spec (by cell_read) (by cell_read)
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep subConstCell_spec (by vr_read kC1)
  refine MemSpec.bind (siLLoop_spec (A := A)
    (env₁.of_frame lay' (W := fun a ↦ (133 ≤ a ∧ a < 151) ∨ Rs ≤ a) (by vr_frame)
      (fun a h ↦ by omega))
    lay' hkn ALe step (fun t ht ↦ ?_) (by vr_read) (by vr_read) (by vr_read r135)
    (by vr_read)) ?_
  · rw [A0 t ht]
    by_cases e : t = sp
    · subst e
      simp (disch := omega) only [Holds, cellUpdate_other, cellUpdate_same, Nat.add_zero, one_mul,
        ↓reduceIte]
    · rw [ite_eq_right e]
      simp (disch := omega) only [Holds, cellUpdate_other]
      exact fill t ht
  rintro c₂ m₂ ⟨rows2, f2, hc2⟩
  have r134' : Holds m₂ 134 sp := by rw [Holds, f2.read (by omega) (by omega)]; vr_read r134
  have r135' : Holds m₂ 135 Rs := by rw [Holds, f2.read (by omega) (by omega)]; vr_read r135
  have r133' : Holds m₂ 133 (c + 1) := by rw [Holds, f2.read (by omega) (by omega)]; vr_read r133
  have r130' : Holds m₂ 130 k := by rw [Holds, f2.read (by omega) (by omega)]; vr_read kC1
  have f12 : FrameOn (fun a ↦ (133 ≤ a ∧ a < 150) ∨ (Rs ≤ a ∧ a < Rs + k)) m₁ m₂ :=
    FrameOn.trans (by vr_frame) (f2.mono fun a h ↦ by omega)
  mstep addConstCell_spec r134'
  mstep bumpCell_spec (mult := 1) (by vr_read r135') (by vr_read r130')
  mlast subConstCell_spec (by vr_read r133')
  refine ⟨fun t ht ↦ ?_, by vr_val, by vr_val, by vr_val, ?_, ?_⟩
  · simp (disch := omega) only [Holds, cellUpdate_other]
    exact rows2 t ht
  · exact fA.trans (f12.trans (by vr_frame))
  · have h1 : (41 * k + 37) * (k - 1) ≤ (41 * k + 37) * k :=
      Nat.mul_le_mul_left _ (Nat.sub_le k 1)
    have h2 := Nat.mul_le_mul_left (88 * k + 43) hits
    have h3 : (41 * k + 37) * k + (88 * k + 43) * k = 129 * k ^ 2 + 80 * k := by ring
    omega

@[expose] public def siSLoop : Stmt := whileCell 133 siSBody

public theorem siSLoop_spec {w n k MS I1 X : ℕ} {vert : ℕ → ℕ} {q : ℕ → ℝ × ℝ}
    {A : ℕ → ℕ → ℕ → ℕ} {m : Mem w} (env : SiEnv m n k MS I1 vert q)
    (lay : SiLay w n k MS I1 vert X (X + k * k)) (hkn : k ≤ n)
    (A0 : ∀ s < k, ∀ t < k, A s 0 t = if t = s then 0 else n)
    (ALe : ∀ s < k, ∀ d, ∀ t < k, A s d t ≤ n)
    (step : ∀ s < k, ∀ d, d + 1 < k → ∀ t < k,
      siPartial (siCl q) n d (A s d) k t = A s (d + 1) t)
    (hits : ∀ s < k,
      ∑ d ∈ Finset.range (k - 1), ((Finset.range k).filter fun r ↦ A s d r = d).card ≤ k)
    (cnt : Holds m 133 k) (sC : Holds m 134 0) (rsC : Holds m 135 X) :
    MemSpec siSLoop m fun c m' ↦
      (∀ s < k, ∀ t < k, Holds m' (X + s * k + t) (A s (k - 1) t)) ∧
      FrameOn (fun a ↦ (133 ≤ a ∧ a < 150) ∨ (X ≤ a ∧ a < X + k * k)) m m' ∧
      c ≤ (129 * k ^ 2 + 103 * k + 68) * k + 3 := by
  have lay' := lay
  obtain ⟨ms, i1, msLo, coord, loHi, hiFit, nLo⟩ := lay
  refine MemSpec.mono (MemSpec.countdown_const (c := 129 * k ^ 2 + 103 * k + 64)
    (fun i m' ↦ i ≤ k ∧ Holds m' 133 i ∧ Holds m' 134 (k - i) ∧
      Holds m' 135 (X + (k - i) * k) ∧
      (∀ s < k - i, ∀ t < k, Holds m' (X + s * k + t) (A s (k - 1) t)) ∧
      FrameOn (fun a ↦ (133 ≤ a ∧ a < 150) ∨ (X ≤ a ∧ a < X + k * k)) m m')
    (by omega) ?_ ?_ (N := k) ?_) ?_
  · rintro i m' ⟨hle, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hle, hcnt, hsp, hrs, done, f⟩
    have hs : k - (i + 1) < k := by omega
    have hrow : (k - (i + 1)) * k + k ≤ k * k := by
      have := Nat.mul_le_mul_right k (show k - (i + 1) + 1 ≤ k by omega)
      rwa [add_mul, one_mul] at this
    have e1 : (k - i) * k = (k - (i + 1)) * k + k := by
      rw [show k - i = k - (i + 1) + 1 by omega, add_mul, one_mul]
    have env₁ := env.of_frame lay' f (fun a h ↦ by omega)
    refine MemSpec.mono (siSBody_spec (A := A (k - (i + 1))) (Rs := X + (k - (i + 1)) * k)
      (c := i) env₁ (lay'.mono (by omega) (by omega) (by omega)) hs hkn (A0 _ hs) (ALe _ hs)
      (step _ hs) (hits _ hs) hcnt hsp hrs) ?_
    rintro c m' ⟨rows, h133, h134, h135, fb, hc⟩
    refine ⟨⟨by omega, h133, ?_, ?_, fun s hs' t ht ↦ ?_, f.trans (fb.mono fun a h ↦ by omega)⟩,
      hc⟩
    · rw [show k - i = k - (i + 1) + 1 by omega]
      exact h134
    · rw [e1, ← Nat.add_assoc]
      exact h135
    · by_cases e : s = k - (i + 1)
      · subst e
        exact rows t ht
      · have hsk : s * k + k ≤ (k - (i + 1)) * k := by
          have := Nat.mul_le_mul_right k (show s + 1 ≤ k - (i + 1) by omega)
          rwa [add_mul, one_mul] at this
        rw [Holds, fb.read (by omega) (by omega)]
        exact done s (by omega) t ht
  · exact ⟨le_rfl, cnt, by simpa using sC, by simpa using rsC, fun s hs ↦ by omega,
      FrameOn.refl _ _⟩
  · rintro c m' ⟨⟨-, -, -, -, done, f⟩, hc⟩
    exact ⟨fun s hs t ht ↦ done s (by omega) t ht, f, hc⟩

@[expose] public def siMember {n : ℕ} (L : StaticData74 n) (p : Fin L.count) {a : ℕ}
    (ha : a < (L.piece p).card) : Fin n :=
  L.member ⟨L.pieceStart p + a, by have := L.pieceStart_add_card_le p; omega⟩

public theorem siVert_eq {n : ℕ} {L : StaticData74 n} {p : Fin L.count} {a : ℕ}
    (h : L.pieceStart p + a < n) : siVert L p a = L.member ⟨L.pieceStart p + a, h⟩ := by
  unfold siVert
  rw [dite_eq_left h]

public theorem siPt_eq {n : ℕ} {L : StaticData74 n} {p : Fin L.count}
    {point : Fin n → ℝ × ℝ} {a : ℕ} (h : L.pieceStart p + a < n) :
    siPt L p point a = point (L.member ⟨L.pieceStart p + a, h⟩) := by
  unfold siPt
  rw [dite_eq_left h]

@[expose] public def smallInside74 : Stmt :=
  .seq (addConstCell 150 dir74N 1)
  (.seq (bumpCell 145 (dir74Base .staticData) 150 8)
  (.seq (bumpCell 145 145 128 1)
  (.seq (derefWordCell 145 16 130)
  (.seq (bumpCell 145 (dir74Base .staticData) 150 7)
  (.seq (bumpCell 145 145 128 1)
  (.seq (derefWordCell 145 16 131)
  (.seq (bumpCell 131 131 150 3)
  (.seq (bumpCell 131 (dir74Base .staticData) 131 1)
  (.seq (addConstCell 131 131 16)
  (.seq (addConstCell 132 (dir74Base .input) 1)
  (.seq (copyWordCell 130 133)
  (.seq (storeConstCell 0 134)
  (.seq (copyWordCell 129 135) siSLoop)))))))))))))

public theorem smallInside74_spec {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {p : Fin L.count} {X : ℕ} {m : Mem (wordWidth 96 n)}
    (dir : Dir74 m n ctx.Δ) (input : InputAt m (regionBase n .input) ctx.point)
    (hv : L.Valid ctx.point ctx.Δ)
    (memC : ∀ i : Fin n, Holds m (regionBase n .staticData + stVec n 3 + i) (L.member i))
    (startC : Holds m (regionBase n .staticData + stVec n 7 + p) (L.pieceStart p))
    (sizeC : Holds m (regionBase n .staticData + stVec n 8 + p) (L.piece p).card)
    (pC : Holds m 128 p) (xC : Holds m 129 X) (xLo : regionBase n .bfsWork ≤ X)
    (xHi : X + (L.piece p).card * (L.piece p).card < 2 ^ wordWidth 96 n) :
    MemSpec smallInside74 m fun c m' ↦
      (∀ a b (ha : a < (L.piece p).card) (hb : b < (L.piece p).card),
        Holds m' (X + a * (L.piece p).card + b)
          (L.inDist ctx.graph p (siMember L p ha) (siMember L p hb))) ∧
      FrameOn (fun x ↦ (130 ≤ x ∧ x < 151) ∨
        (X ≤ x ∧ x < X + (L.piece p).card * (L.piece p).card)) m m' ∧
      c ≤ 129 * (L.piece p).card ^ 3 + 103 * (L.piece p).card ^ 2 + 68 * (L.piece p).card + 109 := by
  have fit := L.pieceStart_add_card_le p
  have pn : (p : ℕ) < n := lt_of_lt_of_le p.isLt hv.count_le
  obtain ⟨bI, -, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have q2 := quadratic_le_seg n
  have fits := static74_fits n
  have hN : dir74N = 193 := rfl
  have hdS : dir74Base .staticData = 227 := rfl
  have hdI : dir74Base .input = 225 := rfl
  obtain ⟨dN, -, -, -, dB⟩ := dir
  have dS := dB .staticData
  have dI := dB .input
  have big : 16 * n + 64 ≤ seg n := by nlinarith
  have sz : Holds m (regionBase n .staticData + 8 * (n + 1) + (p : ℕ) + 16) (L.piece p).card := by
    rw [show regionBase n .staticData + 8 * (n + 1) + (p : ℕ) + 16 =
      regionBase n .staticData + stVec n 8 + p by unfold stVec; ring]
    exact sizeC
  have st : Holds m (regionBase n .staticData + 7 * (n + 1) + (p : ℕ) + 16) (L.pieceStart p) := by
    rw [show regionBase n .staticData + 7 * (n + 1) + (p : ℕ) + 16 =
      regionBase n .staticData + stVec n 7 + p by unfold stVec; ring]
    exact startC
  unfold smallInside74
  mstep addConstCell_spec dN
  mstep bumpCell_spec (mult := 8) (by vr_read dS) (by vr_read)
  mstep bumpCell_spec (mult := 1) (by vr_read) (by vr_read pC)
  mstep derefWordCell_spec (by vr_read) (by vr_read sz)
  mstep bumpCell_spec (mult := 7) (by vr_read dS) (by vr_read)
  mstep bumpCell_spec (mult := 1) (by vr_read) (by vr_read pC)
  mstep derefWordCell_spec (by vr_read) (by vr_read st)
  mstep bumpCell_spec (mult := 3) (by vr_read) (by vr_read)
  mstep bumpCell_spec (mult := 1) (by vr_read dS) (by vr_read)
  mstep addConstCell_spec (by vr_read)
  mstep addConstCell_spec (by vr_read dI)
  mstep copyWordCell_spec (by vr_read)
  mstep storeConstCell_spec
  mstep copyWordCell_spec (by vr_read xC)
  refine MemSpec.mono (siSLoop_spec
    (MS := regionBase n .staticData + (16 + 3 * (n + 1)) + L.pieceStart p)
    (I1 := regionBase n .input + 1) (vert := siVert L p) (q := siPt L p ctx.point)
    (A := fun s d t ↦ if h : s < (L.piece p).card then
      siRow L p ctx.graph (siMember L p h) d t else 0)
    ⟨by vr_read dN, by vr_read, by vr_val, by vr_read, fun t ht ↦ ?_, fun t ht ↦ ?_,
      fun t ht ↦ ?_⟩
    ⟨by omega, by omega, by omega, fun t ht ↦ ?_, by omega, xHi, by omega⟩ (by omega)
    (fun s hs t ht ↦ ?_) (fun s hs d t ht ↦ ?_) (fun s hs d hd t ht ↦ ?_) (fun s hs ↦ ?_)
    (by vr_read) (by vr_read) (by vr_read)) ?_
  ·
    have h : L.pieceStart p + t < n := by omega
    simp (disch := omega) only [Holds, cellUpdate_other]
    rw [siVert_eq h, show regionBase n .staticData + (16 + 3 * (n + 1)) + L.pieceStart p + t =
      regionBase n .staticData + stVec n 3 + (L.pieceStart p + t) by unfold stVec; omega]
    exact memC ⟨L.pieceStart p + t, h⟩
  ·
    have h : L.pieceStart p + t < n := by omega
    have vlt := (L.member ⟨L.pieceStart p + t, h⟩).isLt
    rw [siVert_eq h, siPt_eq h]
    simp (disch := omega) only [cellUpdate_other]
    exact input.x_cell _
  ·
    have h : L.pieceStart p + t < n := by omega
    have vlt := (L.member ⟨L.pieceStart p + t, h⟩).isLt
    rw [siVert_eq h, siPt_eq h]
    simp (disch := omega) only [cellUpdate_other]
    exact input.y_cell _
  ·
    have h : L.pieceStart p + t < n := by omega
    have vlt := (L.member ⟨L.pieceStart p + t, h⟩).isLt
    rw [siVert_eq h]
    omega
  ·
    simp only [dite_eq_left hs]
    exact siInit_eq (by omega) (by omega)
  · simp only [dite_eq_left hs]
    exact siRow_le _ _ _ _ _ _
  · simp only [dite_eq_left hs]
    exact siStep_eq rfl hv (by omega) ht
  · have := siHits_sum_le (L := L) (p := p) ctx.graph (siMember L p hs) (M := (L.piece p).card - 1)
      (by omega) (L.piece p).card
    simpa only [dite_eq_left hs] using this
  · rintro c m' ⟨rows, f, hc⟩
    refine ⟨fun a b ha hb ↦ ?_, FrameOn.trans (by vr_frame) (f.mono fun x h ↦ by omega), ?_⟩
    · have := rows a ha b hb
      simp only [dite_eq_left ha] at this
      rw [siFinal_eq (G := ctx.graph) (s := siMember L p ha) (si_mem_piece hv ha (by omega)) (t := b)
        (by omega)] at this
      exact this
    · have e : (129 * (L.piece p).card ^ 2 + 103 * (L.piece p).card + 68) * (L.piece p).card =
          129 * (L.piece p).card ^ 3 + 103 * (L.piece p).card ^ 2 + 68 * (L.piece p).card := by
        ring
      omega

public theorem smallInside74_cost_le (k : ℕ) :
    129 * k ^ 3 + 103 * k ^ 2 + 68 * k + 109 ≤ 300 * (k ^ 3 + 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · norm_num
  · have h2 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right hk (by norm_num)
    have h1 : k ≤ k ^ 3 := by simpa using Nat.pow_le_pow_right hk (show 1 ≤ 3 by norm_num)
    omega

public theorem smallInside74_static {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {p : Fin L.count} {X : ℕ} {m : Mem (wordWidth 96 n)} (h : Static74 m ctx L)
    (pC : Holds m 128 p) (xC : Holds m 129 X) (xLo : regionBase n .bfsWork ≤ X)
    (xHi : X + (L.piece p).card * (L.piece p).card < 2 ^ wordWidth 96 n) :
    MemSpec smallInside74 m fun c m' ↦
      (∀ a b (ha : a < (L.piece p).card) (hb : b < (L.piece p).card),
        Holds m' (X + a * (L.piece p).card + b)
          (L.inDist ctx.graph p (siMember L p ha) (siMember L p hb))) ∧
      FrameOn (fun x ↦ (130 ≤ x ∧ x < 151) ∨
        (X ≤ x ∧ x < X + (L.piece p).card * (L.piece p).card)) m m' ∧
      c ≤ 129 * (L.piece p).card ^ 3 + 103 * (L.piece p).card ^ 2 + 68 * (L.piece p).card + 109 :=
  smallInside74_spec h.dirs.dir h.input h.valid h.member (h.pStart p) (h.pSize p) pC xC xLo xHi

#print axioms siPartial_zero
#print axioms siPartial_self_iff
#print axioms siPartial_le
#print axioms siPartial_succ_of_ne
#print axioms siPartial_succ_of_eq
#print axioms seedDist_eq_n_iff
#print axioms seedDist_eq_self_iff
#print axioms seedDist_succ_cut
#print axioms remGraph_support_subset
#print axioms seedLayer_rem_lt_card
#print axioms seedDist_zero_cut
#print axioms seedDist_rem_cut_eq
#print axioms siRow_le
#print axioms si_mem_piece
#print axioms si_exists_pos
#print axioms siStep_eq
#print axioms siInit_eq
#print axioms siFinal_eq
#print axioms siHits_sum_le
#print axioms SiLay.mono
#print axioms SiEnv.of_frame
#print axioms siCondStore_spec
#print axioms siNew_eq_bool
#print axioms siTLoop_spec
#print axioms SiEnv.update
#print axioms siRHit_spec
#print axioms siRIte_spec
#print axioms siCount_sum
#print axioms siRLoop_spec
#print axioms siLayer_sum
#print axioms siLLoop_spec
#print axioms siFill_spec
#print axioms siSBody_spec
#print axioms siSLoop_spec
#print axioms siVert_eq
#print axioms siPt_eq
#print axioms smallInside74_spec
#print axioms smallInside74_cost_le
#print axioms smallInside74_static

end BaselineAudit
