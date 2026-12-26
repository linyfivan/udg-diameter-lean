module

public import Imp12BridgeAudit
public import Grow74Step11UnionAudit
public import Grow74Step5TypedPieceAudit
public import Grow74QueryPieceAudit
public import Query74CanonExportAudit
public import BinaryRankReportRunsAudit
public import RankThresholdTreeAudit

namespace ImproveAudit

open Finset BaselineAudit UDG.Ram

section Pad

variable {n : ℕ}

public structure CgLocalList (lam : List (Fin n)) (ground : Finset (Fin n)) : Prop where
  nodup : lam.Nodup
  mem_iff : ∀ x, x ∈ lam ↔ x ∈ ground

public theorem CgLocalList.length_eq {lam : List (Fin n)} {ground : Finset (Fin n)}
    (h : CgLocalList lam ground) : lam.length = ground.card := by
  rw [← List.toFinset_card_of_nodup h.nodup]
  congr 1
  ext x
  rw [List.mem_toFinset, h.mem_iff]

public theorem cg_restrictOrder_nodup (order : Fin n ≃ Fin n) (ground : Finset (Fin n)) :
    (restrictOrder order ground).Nodup :=
  (restrictOrder_sorted order ground).imp (fun h ↦ fun eq ↦ by subst eq; exact lt_irrefl _ h)

public theorem cg_localList_restrictOrder (order : Fin n ≃ Fin n) (ground : Finset (Fin n)) :
    CgLocalList (restrictOrder order ground) ground :=
  ⟨cg_restrictOrder_nodup order ground, mem_restrictOrder order ground⟩

@[expose] public def cgComplement (ground : Finset (Fin n)) : List (Fin n) :=
  (List.finRange n).filter (fun x ↦ decide (x ∉ ground))

public theorem cg_mem_complement {ground : Finset (Fin n)} {x : Fin n} :
    x ∈ cgComplement ground ↔ x ∉ ground := by
  simp [cgComplement]

@[expose] public def cgPadList (lam : List (Fin n)) (ground : Finset (Fin n)) : List (Fin n) :=
  lam ++ cgComplement ground

public theorem cg_padList_nodup {lam : List (Fin n)} {ground : Finset (Fin n)}
    (h : CgLocalList lam ground) : (cgPadList lam ground).Nodup := by
  rw [cgPadList, List.nodup_append]
  refine ⟨h.nodup, (List.nodup_finRange n).filter _, ?_⟩
  intro a ha b hb e
  subst e
  exact (cg_mem_complement.mp hb) ((h.mem_iff a).mp ha)

public theorem cg_padList_length {lam : List (Fin n)} {ground : Finset (Fin n)}
    (h : CgLocalList lam ground) : (cgPadList lam ground).length = n := by
  rw [← List.toFinset_card_of_nodup (cg_padList_nodup h)]
  have : (cgPadList lam ground).toFinset = Finset.univ := by
    ext x
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true, cgPadList, List.mem_append,
      cg_mem_complement, h.mem_iff x]
    exact em _
  rw [this, Finset.card_univ, Fintype.card_fin]

@[expose] public noncomputable def cgPadOrder (lam : List (Fin n)) (ground : Finset (Fin n))
    (h : CgLocalList lam ground) : Fin n ≃ Fin n :=
  listOrder (cgPadList lam ground) (cg_padList_nodup h) (cg_padList_length h)

public theorem cg_restrictOrder_padOrder {lam : List (Fin n)} {ground : Finset (Fin n)}
    (h : CgLocalList lam ground) : restrictOrder (cgPadOrder lam ground h) ground = lam := by
  rw [cgPadOrder, restrictOrder_listOrder, cgPadList, List.filter_append,
    List.filter_eq_self.mpr (fun a ha ↦ decide_eq_true ((h.mem_iff a).mp ha)),
    List.filter_eq_nil_iff.mpr (fun a ha ↦ by simpa using cg_mem_complement.mp ha),
    List.append_nil]

public theorem cg_listOrder_symm_apply {π : List (Fin n)} (hnd : π.Nodup) (hlen : π.length = n)
    (k : Fin n) : (listOrder π hnd hlen).symm k = π[k.val]'(by rw [hlen]; exact k.isLt) := rfl

public theorem cg_listOrder_getElem_apply {π : List (Fin n)} (hnd : π.Nodup) (hlen : π.length = n)
    (x : Fin n) :
    π[(listOrder π hnd hlen x).val]'(by rw [hlen]; exact (listOrder π hnd hlen x).isLt) = x := by
  rw [← cg_listOrder_symm_apply hnd hlen, Equiv.symm_apply_apply]

public theorem cg_padOrder_lt_card_iff {lam : List (Fin n)} {ground : Finset (Fin n)}
    (h : CgLocalList lam ground) (x : Fin n) :
    (cgPadOrder lam ground h x).val < ground.card ↔ x ∈ ground := by
  have hx := cg_listOrder_getElem_apply (cg_padList_nodup h) (cg_padList_length h) x
  have hlen := h.length_eq
  set k := (cgPadOrder lam ground h x).val with hk
  change (cgPadList lam ground)[k]'_ = x at hx
  constructor
  · intro hlt
    have hl : k < lam.length := by omega
    simp only [cgPadList] at hx
    rw [List.getElem_append_left hl] at hx
    rw [← hx]
    exact (h.mem_iff _).mp (List.getElem_mem _)
  · intro hg
    by_contra hge
    have hl : lam.length ≤ k := by omega
    simp only [cgPadList] at hx
    rw [List.getElem_append_right hl] at hx
    exact cg_mem_complement.mp (hx ▸ List.getElem_mem _) hg

private theorem idxOf_eq_of_getElem? {l : List (Fin n)} (nd : l.Nodup) {i : ℕ} {x : Fin n}
    (h : l[i]? = some x) : l.idxOf x = i := by
  obtain ⟨hi, hx⟩ := List.getElem?_eq_some_iff.mp h
  have hmem : x ∈ l := hx ▸ List.getElem_mem hi
  have hlt : l.idxOf x < l.length := List.idxOf_lt_length_iff.mpr hmem
  have e : l[l.idxOf x]'hlt = l[i]'hi := by rw [List.getElem_idxOf, hx]
  exact (List.Nodup.getElem_inj_iff nd).mp e

public theorem cg_localRank_eq_idxOf (order : Fin n ≃ Fin n) (ground : Finset (Fin n))
    {x : Fin n} (hx : x ∈ ground) :
    localRank order ground x = (restrictOrder order ground).idxOf x :=
  (idxOf_eq_of_getElem? (cg_restrictOrder_nodup order ground)
    (restrictOrder_getElem?_localRank order ground hx)).symm

public theorem cg_localRank_padOrder_eq_idxOf {lam : List (Fin n)} {ground : Finset (Fin n)}
    (h : CgLocalList lam ground) {x : Fin n} (hx : x ∈ ground) :
    localRank (cgPadOrder lam ground h) ground x = lam.idxOf x := by
  rw [cg_localRank_eq_idxOf _ _ hx, cg_restrictOrder_padOrder]

public theorem cg_localRank_padOrder_of_mem {lam : List (Fin n)} {ground : Finset (Fin n)}
    (h : CgLocalList lam ground) {x : Fin n} (hx : x ∈ ground) :
    localRank (cgPadOrder lam ground h) ground x = (cgPadOrder lam ground h x).val := by
  rw [cg_localRank_padOrder_eq_idxOf h hx]
  have hlt := (cg_padOrder_lt_card_iff h x).mpr hx
  have hlen := h.length_eq
  have hk : (cgPadOrder lam ground h x).val < lam.length := by omega
  refine idxOf_eq_of_getElem? h.nodup ?_
  rw [List.getElem?_eq_getElem hk]
  congr 1
  have hx' := cg_listOrder_getElem_apply (cg_padList_nodup h) (cg_padList_length h) x
  change (cgPadList lam ground)[(cgPadOrder lam ground h x).val]'_ = x at hx'
  simp only [cgPadList] at hx'
  rwa [List.getElem_append_left hk] at hx'

public theorem cg_localRank_padOrder_of_not_mem {lam : List (Fin n)} {ground : Finset (Fin n)}
    (h : CgLocalList lam ground) {x : Fin n} (hx : x ∉ ground) :
    localRank (cgPadOrder lam ground h) ground x = ground.card := by
  rw [localRank_eq_card]
  congr 1
  refine Finset.filter_true_of_mem fun y hy ↦ ?_
  have h1 := (cg_padOrder_lt_card_iff h y).mpr hy
  have h2 : ¬ (cgPadOrder lam ground h x).val < ground.card :=
    fun c ↦ hx ((cg_padOrder_lt_card_iff h x).mp c)
  rw [Fin.lt_def]
  omega

public theorem cg_lt_of_mem_runSet {runs : List (ℕ × ℕ)} {B : ℕ} (hstop : ∀ r ∈ runs, r.2 ≤ B)
    {k : ℕ} (hk : k ∈ runSet runs) : k < B := by
  obtain ⟨r, hr, -, hi⟩ := hk
  exact lt_of_lt_of_le hi (hstop r hr)

public theorem cg_pad_localRuns_iff_global {lam : List (Fin n)} {ground : Finset (Fin n)}
    (h : CgLocalList lam ground) {X : Set (Fin n)} {runs : List (ℕ × ℕ)}
    (hstop : ∀ r ∈ runs, r.2 ≤ ground.card) :
    LocalRuns (cgPadOrder lam ground h) ground X runs ↔
      X = {x | (cgPadOrder lam ground h x).val ∈ runSet runs} := by
  have key : (ground : Set (Fin n)) ∩ localRank (cgPadOrder lam ground h) ground ⁻¹' runSet runs =
      {x | (cgPadOrder lam ground h x).val ∈ runSet runs} := by
    ext x
    simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hg, hm⟩
      rwa [cg_localRank_padOrder_of_mem h hg] at hm
    · intro hm
      have hg := (cg_padOrder_lt_card_iff h x).mp (cg_lt_of_mem_runSet hstop hm)
      exact ⟨hg, by rwa [cg_localRank_padOrder_of_mem h hg]⟩
  unfold LocalRuns
  rw [key]

public theorem cg_pad_global_needs_stop :
    ∃ h : CgLocalList ([] : List (Fin 1)) ∅,
      LocalRuns (cgPadOrder [] ∅ h) ∅ ∅ [(0, 1)] ∧
        (0 : Fin 1) ∈ {x : Fin 1 | (cgPadOrder [] ∅ h x).val ∈ runSet [(0, 1)]} := by
  refine ⟨⟨List.nodup_nil, fun x ↦ by simp⟩, by simp [LocalRuns], ?_⟩
  simp only [Set.mem_ofPred_eq]
  exact ⟨(0, 1), List.mem_singleton_self _, Nat.zero_le _, (Fin.isLt _)⟩

private theorem runsFrom_of_false {X : Type*} (p : X → Bool) :
    ∀ (prev : Bool) (r : List X), (∀ x ∈ r, p x = false) → runsFrom p prev r = 0
  | _, [], _ => rfl
  | prev, a :: r, h => by
    have ha := h a List.mem_cons_self
    simp only [runsFrom, ha, Bool.false_eq_true, false_and, ite_false, zero_add]
    exact runsFrom_of_false p false r fun x hx ↦ h x (List.mem_cons_of_mem _ hx)

private theorem runsFrom_append_false {X : Type*} (p : X → Bool) (r : List X)
    (hr : ∀ x ∈ r, p x = false) : ∀ (prev : Bool) (l : List X),
    runsFrom p prev (l ++ r) = runsFrom p prev l
  | prev, [] => by rw [List.nil_append, runsFrom_of_false p prev r hr]; rfl
  | prev, a :: l => by
    rw [List.cons_append]
    simp only [runsFrom]
    rw [runsFrom_append_false p r hr (p a) l]

public theorem cg_rowRuns_append_false {X : Type*} (p : X → Bool) (l r : List X)
    (hr : ∀ x ∈ r, p x = false) : rowRuns p (l ++ r) = rowRuns p l :=
  runsFrom_append_false p r hr false l

public theorem cg_rowRuns_padList {lam : List (Fin n)} {ground : Finset (Fin n)}
    (p : Fin n → Bool) (hp : ∀ x, x ∉ ground → p x = false) :
    rowRuns p (cgPadList lam ground) = rowRuns p lam :=
  cg_rowRuns_append_false p lam _ fun x hx ↦ hp x (cg_mem_complement.mp hx)

public theorem cg_rowRuns_global_ne_local :
    rowRuns (fun x : Fin 3 ↦ decide (x ≠ 1)) [0, 1, 2] = 2 ∧
      rowRuns (fun x : Fin 3 ↦ decide (x ≠ 1)) ([0, 1, 2].filter (fun x ↦ decide (x ≠ 1))) = 1 := by
  decide

end Pad

section Invariance

variable {n : ℕ}

@[expose] public def CgListRuns (lam : List (Fin n)) (X : Set (Fin n)) (runs : List (ℕ × ℕ)) :
    Prop :=
  X = {x | x ∈ lam ∧ lam.idxOf x ∈ runSet runs}

public theorem cg_localRuns_iff_listRuns (order : Fin n ≃ Fin n) (ground : Finset (Fin n))
    (X : Set (Fin n)) (runs : List (ℕ × ℕ)) :
    LocalRuns order ground X runs ↔ CgListRuns (restrictOrder order ground) X runs := by
  have key : (ground : Set (Fin n)) ∩ localRank order ground ⁻¹' runSet runs =
      {x | x ∈ restrictOrder order ground ∧
        (restrictOrder order ground).idxOf x ∈ runSet runs} := by
    ext x
    simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_preimage, Set.mem_ofPred_eq,
      mem_restrictOrder]
    constructor
    · rintro ⟨hg, hm⟩
      exact ⟨hg, by rwa [← cg_localRank_eq_idxOf order ground hg]⟩
    · rintro ⟨hg, hm⟩
      exact ⟨hg, by rwa [cg_localRank_eq_idxOf order ground hg]⟩
  unfold LocalRuns CgListRuns
  rw [key]

public theorem cg_localRuns_eq_of_restrict {o₁ o₂ : Fin n ≃ Fin n} {ground : Finset (Fin n)}
    (h : restrictOrder o₁ ground = restrictOrder o₂ ground) :
    LocalRuns o₁ ground = LocalRuns o₂ ground := by
  funext X runs
  apply propext
  rw [cg_localRuns_iff_listRuns, cg_localRuns_iff_listRuns, h]

public theorem cg_localRank_congr {o₁ o₂ : Fin n ≃ Fin n} {ground : Finset (Fin n)}
    (h : restrictOrder o₁ ground = restrictOrder o₂ ground) {x : Fin n} (hx : x ∈ ground) :
    localRank o₁ ground x = localRank o₂ ground x := by
  rw [cg_localRank_eq_idxOf o₁ ground hx, cg_localRank_eq_idxOf o₂ ground hx, h]

public theorem cg_localRuns_padOrder {lam : List (Fin n)} {ground : Finset (Fin n)}
    (h : CgLocalList lam ground) (X : Set (Fin n)) (runs : List (ℕ × ℕ)) :
    LocalRuns (cgPadOrder lam ground h) ground X runs ↔ CgListRuns lam X runs := by
  rw [cg_localRuns_iff_listRuns, cg_restrictOrder_padOrder]

public theorem cg_localRuns_listOrder (π : List (Fin n)) (hnd : π.Nodup) (hlen : π.length = n)
    (ground : Finset (Fin n)) (X : Set (Fin n)) (runs : List (ℕ × ℕ)) :
    LocalRuns (listOrder π hnd hlen) ground X runs ↔
      CgListRuns (π.filter (· ∈ ground)) X runs := by
  rw [cg_localRuns_iff_listRuns, restrictOrder_listOrder]

public theorem cg_localRuns_pad_eq_listOrder (π : List (Fin n)) (hnd : π.Nodup)
    (hlen : π.length = n) (ground : Finset (Fin n))
    (h : CgLocalList (π.filter (· ∈ ground)) ground) :
    LocalRuns (cgPadOrder (π.filter (· ∈ ground)) ground h) ground =
      LocalRuns (listOrder π hnd hlen) ground :=
  cg_localRuns_eq_of_restrict (by rw [cg_restrictOrder_padOrder, restrictOrder_listOrder])

public theorem cg_localList_filter (π : List (Fin n)) (hnd : π.Nodup) (hlen : π.length = n)
    (ground : Finset (Fin n)) : CgLocalList (π.filter (· ∈ ground)) ground := by
  rw [← restrictOrder_listOrder π hnd hlen]
  exact cg_localList_restrictOrder _ _

public theorem cg_localRank_outside_not_restricted :
    restrictOrder (Equiv.refl (Fin 2)) ({0} : Finset (Fin 2)) =
        restrictOrder (Equiv.swap (0 : Fin 2) 1) {0} ∧
      localRank (Equiv.refl (Fin 2)) ({0} : Finset (Fin 2)) 1 = 1 ∧
      localRank (Equiv.swap (0 : Fin 2) 1) {0} 1 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [restrictOrder_eq_filter, restrictOrder_eq_filter]
    decide
  · rw [localRank_eq_card]; decide
  · rw [localRank_eq_card]; decide

public theorem cg_layerPositions_congr (G : SimpleGraph (Fin n)) (r : ℤ) (s : Fin n)
    {o₁ o₂ : Fin n ≃ Fin n} {ground : Finset (Fin n)}
    (h : restrictOrder o₁ ground = restrictOrder o₂ ground) :
    layerPositions G r s o₁ ground = layerPositions G r s o₂ ground := by
  unfold layerPositions
  refine Finset.image_congr fun x hx ↦ ?_
  exact cg_localRank_congr h (mem_boundaryInsertions.mp (Finset.mem_coe.mp hx)).1

public theorem cg_bdInsertRow_congr (as : List (ℕ × ℕ)) (G : SimpleGraph (Fin n)) (r : ℤ)
    (s : Fin n) {o₁ o₂ : Fin n ≃ Fin n} {ground : Finset (Fin n)}
    (h : restrictOrder o₁ ground = restrictOrder o₂ ground) :
    bdInsertRow as G r s o₁ ground = bdInsertRow as G r s o₂ ground := by
  unfold bdInsertRow
  rw [cg_layerPositions_congr G r s h]

public theorem cg_layerPositions_padOrder (G : SimpleGraph (Fin n)) (r : ℤ) (s : Fin n)
    {lam : List (Fin n)} {ground : Finset (Fin n)} (h : CgLocalList lam ground) :
    layerPositions G r s (cgPadOrder lam ground h) ground =
      (boundaryInsertions G r s ground).image lam.idxOf := by
  unfold layerPositions
  refine Finset.image_congr fun x hx ↦ ?_
  exact cg_localRank_padOrder_eq_idxOf h (mem_boundaryInsertions.mp (Finset.mem_coe.mp hx)).1

public theorem cg_q5Row_congr (ctx : Section74Context n) (prev : Fin n → Set (Fin n))
    {o₁ o₂ : Fin n ≃ Fin n} {ground : Finset (Fin n)}
    (h : restrictOrder o₁ ground = restrictOrder o₂ ground) :
    Q5Row ctx prev o₁ ground = Q5Row ctx prev o₂ ground := by
  funext o s r
  unfold Q5Row
  rw [cg_localRuns_eq_of_restrict h]

public theorem cg_q5GroupRows_congr (ctx : Section74Context n) (prev : Fin n → Set (Fin n))
    {o₁ o₂ : Fin n ≃ Fin n} {ground : Finset (Fin n)}
    (h : restrictOrder o₁ ground = restrictOrder o₂ ground) :
    Q5GroupRows ctx prev o₁ ground = Q5GroupRows ctx prev o₂ ground := by
  funext D L g rows
  unfold Q5GroupRows
  rw [cg_q5Row_congr ctx prev h]

public theorem cg_q5PieceOut_congr (ctx : Section74Context n) (L : StaticData74 n)
    (p : Fin L.count) (D bT kT : ℕ) (prev : Fin n → Set (Fin n)) {o₁ o₂ : Fin n ≃ Fin n}
    {ground : Finset (Fin n)} (h : restrictOrder o₁ ground = restrictOrder o₂ ground)
    (rows0 : List (List (ℕ × ℕ))) (m m' : Mem (wordWidth 96 n))
    (gb : List (List (List (ℕ × ℕ)))) :
    Q5PieceOut ctx L p D bT kT prev o₁ ground rows0 m m' gb ↔
      Q5PieceOut ctx L p D bT kT prev o₂ ground rows0 m m' gb := by
  unfold Q5PieceOut
  rw [cg_q5GroupRows_congr ctx prev h]

public theorem cg_target74Post_congr {m m' : Mem (wordWidth 96 n)} {ctx : Section74Context n}
    {L : StaticData74 n} {s : Fin n} {o : ℕ} {g' : Fin L.G} {row : Fin n → List (ℕ × ℕ)}
    {D b k : ℕ} {rows : List (List (ℕ × ℕ))} {prev : Fin n → Set (Fin n)}
    {o₁ o₂ : Fin n ≃ Fin n} {ground : Finset (Fin n)} {C ε : ℝ} {c : ℕ}
    (h : restrictOrder o₁ ground = restrictOrder o₂ ground) :
    Target74Post m m' ctx L s o g' row D b k rows prev o₁ ground C ε c ↔
      Target74Post m m' ctx L s o g' row D b k rows prev o₂ ground C ε c := by
  unfold Target74Post
  rw [cg_localRuns_eq_of_restrict h]

public theorem cg_target74PostC_congr {m m' : Mem (wordWidth 96 n)} {ctx : Section74Context n}
    {L : StaticData74 n} {s : Fin n} {o : ℕ} {g' : Fin L.G} {row : Fin n → List (ℕ × ℕ)}
    {D b k : ℕ} {rows : List (List (ℕ × ℕ))} {prev : Fin n → Set (Fin n)}
    {o₁ o₂ : Fin n ≃ Fin n} {ground : Finset (Fin n)} {C ε : ℝ} {c : ℕ}
    (h : restrictOrder o₁ ground = restrictOrder o₂ ground) :
    Target74PostC m m' ctx L s o g' row D b k rows prev o₁ ground C ε c ↔
      Target74PostC m m' ctx L s o g' row D b k rows prev o₂ ground C ε c := by
  unfold Target74PostC
  rw [cg_localRuns_eq_of_restrict h]

public theorem cg_q5Run74Ok_congr {K : RoundConsts74} {ctx : Section74Context n}
    {L : StaticData74 n} {prev : Fin L.count → Fin n → Set (Fin n)} {o₁ o₂ : Fin n ≃ Fin n}
    {t : ℕ} {p : Fin L.count} {srcRuns : ℕ} {q : Q5Run74 n}
    (h : restrictOrder o₁ (pieceGround74 ctx L p) = restrictOrder o₂ (pieceGround74 ctx L p)) :
    q.Ok K ctx L prev o₁ t p srcRuns ↔ q.Ok K ctx L prev o₂ t p srcRuns := by
  have e := cg_localRuns_eq_of_restrict h
  constructor
  · intro hq
    exact ⟨hq.cost_le, hq.targets_le, fun s hs ↦ by rw [← e]; exact hq.rows s hs⟩
  · intro hq
    exact ⟨hq.cost_le, hq.targets_le, fun s hs ↦ by rw [e]; exact hq.rows s hs⟩

public theorem cg_pieceScratch74_pad_iff (ctx : Section74Context n) (L : StaticData74 n)
    (p : Fin L.count) {lam : List (Fin n)} (h : CgLocalList lam (pieceGround74 ctx L p))
    (m : Mem (wordWidth 96 n)) :
    PieceScratch74 ctx L p (cgPadOrder lam (pieceGround74 ctx L p) h) m ↔
      (∀ t : Fin n, Holds m (pieceMem74 n + (t : ℕ))
        (if t ∈ pieceGround74 ctx L p then 1 else 0)) ∧
      ∀ x : Fin n, Holds m (pieceRankB74 n + (x : ℕ))
        (if x ∈ pieceGround74 ctx L p then lam.idxOf x else (pieceGround74 ctx L p).card) := by
  have e : ∀ x : Fin n, localRank (cgPadOrder lam (pieceGround74 ctx L p) h)
      (pieceGround74 ctx L p) x =
      if x ∈ pieceGround74 ctx L p then lam.idxOf x else (pieceGround74 ctx L p).card := by
    intro x
    split_ifs with hx
    · exact cg_localRank_padOrder_eq_idxOf h hx
    · exact cg_localRank_padOrder_of_not_mem h hx
  unfold PieceScratch74
  simp only [e]

public theorem cg_step11Union74_compressed (ctx : Section74Context n) (L : StaticData74 n)
    (p : Fin L.count) {lam : List (Fin n)} (h : CgLocalList lam (pieceGround74 ctx L p))
    (a b : Fin n → List (ℕ × ℕ)) (X Y : Fin n → Set (Fin n)) (m : Mem (wordWidth 96 n))
    (hp : p ∈ largePieces74 ctx L) (st : Static74 m ctx L)
    (ra : RowList74 m (slotBase74 n 5) (L.pieceRows74 p a))
    (rb : RowList74 m (slotBase74 n 6) (L.pieceRows74 p b))
    (ha : ∀ v ∈ L.piece p \ L.bd, CanonicalRuns (a v) ∧
      (∀ x ∈ a v, x.2 ≤ (pieceGround74 ctx L p).card) ∧ CgListRuns lam (X v) (a v))
    (hb : ∀ v ∈ L.piece p \ L.bd, CanonicalRuns (b v) ∧
      (∀ x ∈ b v, x.2 ≤ (pieceGround74 ctx L p).card) ∧ CgListRuns lam (Y v) (b v))
    (c178 : Holds m ctl74Piece p) (c175 : Holds m convRCell74 (pieceGround74 ctx L p).card) :
    MemSpec step11Union74 m fun k m' ↦ ∃ (unionCost : Fin n → ℕ) (u : Fin n → List (ℕ × ℕ)),
      (∀ v ∈ L.piece p \ L.bd, unionCost v ≤ 1000 * ((a v).length + (b v).length + 1) ∧
        CanonicalRuns (u v) ∧ (∀ x ∈ u v, x.2 ≤ (pieceGround74 ctx L p).card) ∧
        CgListRuns lam (X v ∪ Y v) (u v)) ∧
      (∀ v ∈ L.piece p ∩ L.bd, u v = []) ∧
      RowList74 m' (slotBase74 n 7) (L.pieceRows74 p u) ∧ Static74 m' ctx L ∧
      FrameOn (fun x ↦ x < 176 ∨ (regionBase n .leg ≤ x ∧ x < regionBase n .leg + seg n) ∨
        (slotBase74 n 7 ≤ x ∧ x < slotBase74 n 7 + seg n)) m m' ∧
      k ≤ ∑ v ∈ L.piece p \ L.bd, unionCost v + 1000 * ((L.piece p).card + 1) := by
  have tr := fun X r ↦ cg_localRuns_padOrder h X r
  refine MemSpec.mono (step11Union74_spec ctx L p (cgPadOrder lam _ h) a b X Y m hp st ra rb
    (fun v hv ↦ ⟨(ha v hv).1, (ha v hv).2.1, (tr _ _).mpr (ha v hv).2.2⟩)
    (fun v hv ↦ ⟨(hb v hv).1, (hb v hv).2.1, (tr _ _).mpr (hb v hv).2.2⟩) c178 c175) ?_
  rintro k m' ⟨uc, u, hu, hbd, rl, st', fr, cost⟩
  exact ⟨uc, u, fun v hv ↦ ⟨(hu v hv).1, (hu v hv).2.1, (hu v hv).2.2.1,
    (tr _ _).mp (hu v hv).2.2.2⟩, hbd, rl, st', fr, cost⟩

public theorem cg_report_runs_within {runs : List (ℕ × ℕ)} {lo hi : ℕ} {Q : ℕ → Prop}
    (pos : ∀ r ∈ runs, r.1 < r.2)
    (cover : ∀ k, (∃ r ∈ runs, r.1 ≤ k ∧ k < r.2) ↔ lo ≤ k ∧ k < hi ∧ Q k) :
    ∀ r ∈ runs, lo ≤ r.1 ∧ r.2 ≤ hi := by
  intro r hr
  have h1 := (cover r.1).mp ⟨r, hr, le_rfl, pos r hr⟩
  have h2 := (cover (r.2 - 1)).mp ⟨r, hr, by have := pos r hr; omega, by have := pos r hr; omega⟩
  exact ⟨h1.1, by omega⟩

end Invariance

section Step13

variable {n : ℕ}

public theorem cg_stop_le_of_runSet_lt {runs : List (ℕ × ℕ)} {B : ℕ}
    (pos : ∀ r ∈ runs, r.1 < r.2) (h : ∀ k ∈ runSet runs, k < B) : ∀ r ∈ runs, r.2 ≤ B := by
  intro r hr
  have := pos r hr
  have hk := h (r.2 - 1) ⟨r, hr, by omega, by omega⟩
  omega

public theorem cg_bdInsertRow_stop_le (G : SimpleGraph (Fin n)) (r : ℤ) (order : Fin n ≃ Fin n)
    (ground : Finset (Fin n)) (s : Fin n) {as : List (ℕ × ℕ)}
    (posA : ∀ x ∈ as, x.1 < x.2) (sortA : as.Pairwise (fun a b ↦ a.1 ≤ b.1))
    (stopA : ∀ x ∈ as, x.2 ≤ ground.card) :
    ∀ x ∈ bdInsertRow as G r s order ground, x.2 ≤ ground.card := by
  obtain ⟨posB, sortB, coverB, -⟩ := bdInsert_unitRuns (layerPositions G r s order ground)
  obtain ⟨pos, -, cover, -⟩ := unionRuns_correct posA posB sortA sortB
  refine cg_stop_le_of_runSet_lt pos fun k hk ↦ ?_
  unfold bdInsertRow at hk
  rw [cover] at hk
  rcases hk with hk | hk
  · exact cg_lt_of_mem_runSet stopA hk
  · rw [coverB] at hk
    exact layerPositions_lt G r s order ground hk

public theorem cg_bdInsertRow_spec_bounded (G : SimpleGraph (Fin n)) (r : ℤ)
    (order : Fin n ≃ Fin n) (ground : Finset (Fin n)) (prev : Fin n → Set (Fin n)) (s : Fin n)
    {as : List (ℕ × ℕ)} (posA : ∀ x ∈ as, x.1 < x.2)
    (sortA : as.Pairwise (fun a b ↦ a.1 ≤ b.1)) (stopA : ∀ x ∈ as, x.2 ≤ ground.card)
    (old : LocalRuns order ground (prev s) as) :
    LocalRuns order ground (pieceBoundary G r (ground : Set (Fin n)) prev s)
        (bdInsertRow as G r s order ground) ∧
      CanonicalRuns (bdInsertRow as G r s order ground) ∧
      (∀ x ∈ bdInsertRow as G r s order ground, x.2 ≤ ground.card) ∧
      (bdInsertRow as G r s order ground).length ≤
        as.length + (boundaryInsertions G r s ground).card := by
  obtain ⟨rep, can, len⟩ := bdInsertRow_spec G r order ground prev s posA sortA old
  exact ⟨rep, can, cg_bdInsertRow_stop_le G r order ground s posA sortA stopA, len⟩

public theorem cg_bdInsertRow_length_eq_rowRuns (G : SimpleGraph (Fin n)) (r : ℤ)
    (order : Fin n ≃ Fin n) (ground : Finset (Fin n)) (prev : Fin n → Set (Fin n)) (s : Fin n)
    {as : List (ℕ × ℕ)} (posA : ∀ x ∈ as, x.1 < x.2)
    (sortA : as.Pairwise (fun a b ↦ a.1 ≤ b.1)) (stopA : ∀ x ∈ as, x.2 ≤ ground.card)
    (old : LocalRuns order ground (prev s) as) (p : Fin n → Bool)
    (hp : ∀ x ∈ ground, p x = true ↔ x ∈ pieceBoundary G r (ground : Set (Fin n)) prev s) :
    (bdInsertRow as G r s order ground).length = rowRuns p (restrictOrder order ground) := by
  obtain ⟨rep, can, stop, -⟩ :=
    cg_bdInsertRow_spec_bounded G r order ground prev s posA sortA stopA old
  exact localRuns_length_eq_rowRuns p hp can rep stop

public theorem cg_bdInsertRow_stop_needs_input (G : SimpleGraph (Fin 1)) (r : ℤ) (s : Fin 1) :
    LocalRuns (Equiv.refl (Fin 1)) ∅ ∅ [(0, 1)] ∧
      bdInsertRow [(0, 1)] G r s (Equiv.refl (Fin 1)) ∅ = [(0, 1)] ∧
      ¬ (1 ≤ (∅ : Finset (Fin 1)).card) := by
  have hl : layerPositions G r s (Equiv.refl (Fin 1)) ∅ = ∅ := by
    ext q
    simp only [Finset.notMem_empty, iff_false]
    intro hq
    have := layerPositions_lt G r s (Equiv.refl (Fin 1)) ∅ hq
    simp at this
  refine ⟨by simp [LocalRuns], ?_, by simp⟩
  unfold bdInsertRow
  rw [hl, Finset.sort_empty, unitRuns, List.map_nil, unionRuns_nil_right]
  rfl

end Step13

section Cost

variable {n : ℕ}

public theorem cg_orderWords_listOrder (π : List (Fin n)) (hnd : π.Nodup) (hlen : π.length = n) :
    orderWords (listOrder π hnd hlen) = π.map Fin.val := by
  have e := map_listOrder π hnd hlen
  calc orderWords (listOrder π hnd hlen)
      = ((List.finRange n).map (listOrder π hnd hlen).symm).map Fin.val := by
        unfold orderWords; rw [List.map_map]; rfl
    _ = π.map Fin.val := by rw [e]

public theorem cg_orderWords_padOrder {lam : List (Fin n)} {ground : Finset (Fin n)}
    (h : CgLocalList lam ground) :
    orderWords (cgPadOrder lam ground h) = (cgPadList lam ground).map Fin.val :=
  cg_orderWords_listOrder _ _ _

public theorem cg_piece74Ranks_list {w C ordBase outBase memBase rankBase : ℕ} {m : Mem w}
    (π : List (Fin n)) (hnd : π.Nodup) (hlen : π.length = n) (ground : Finset (Fin n))
    (ordAbove : C + 9 ≤ ordBase) (ordBelow : ordBase + n ≤ outBase)
    (memAbove : C + 9 ≤ memBase) (memBelow : memBase + n ≤ outBase)
    (outBelow : outBase + (n + 1) ≤ rankBase) (fits : rankBase + n < 2 ^ w)
    (countCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w n)))
    (ordCell : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w ordBase)))
    (outCell : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w outBase)))
    (memCell : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w memBase)))
    (rankCell : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w rankBase)))
    (ordWords : PositionWords ordBase (π.map Fin.val) m)
    (memWords : ∀ x : Fin n, m (BitVec.ofNat w (memBase + x.val)) =
      some (.word (BitVec.ofNat w (if x ∈ ground then 1 else 0)))) :
    MemSpec (piece74Ranks C) m fun k m' ↦
      PositionWords outBase ((π.filter (· ∈ ground)).map Fin.val) m' ∧
      (∀ x : Fin n, m' (BitVec.ofNat w (rankBase + x.val)) =
        some (.word (BitVec.ofNat w (localRank (listOrder π hnd hlen) ground x)))) ∧
      m' (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w ground.card)) ∧
      Keeps (C + 9) outBase (rankBase + n) m m' ∧ Same 0 C m m' ∧ k ≤ 76 * n + 10 := by
  rw [← cg_orderWords_listOrder π hnd hlen] at ordWords
  refine MemSpec.mono (piece74Ranks_spec (listOrder π hnd hlen) ground ordAbove ordBelow memAbove
    memBelow outBelow fits countCell ordCell outCell memCell rankCell ordWords memWords) ?_
  rintro k m' ⟨out, ranks, card, keeps, same, cost⟩
  rw [restrictOrder_listOrder] at out
  exact ⟨out, ranks, card, keeps, same, cost⟩

end Cost

end ImproveAudit

#print axioms ImproveAudit.CgLocalList.length_eq
#print axioms ImproveAudit.cg_restrictOrder_nodup
#print axioms ImproveAudit.cg_localList_restrictOrder
#print axioms ImproveAudit.cg_mem_complement
#print axioms ImproveAudit.cg_padList_nodup
#print axioms ImproveAudit.cg_padList_length
#print axioms ImproveAudit.cg_restrictOrder_padOrder
#print axioms ImproveAudit.cg_listOrder_symm_apply
#print axioms ImproveAudit.cg_listOrder_getElem_apply
#print axioms ImproveAudit.cg_padOrder_lt_card_iff
#print axioms ImproveAudit.cg_localRank_eq_idxOf
#print axioms ImproveAudit.cg_localRank_padOrder_eq_idxOf
#print axioms ImproveAudit.cg_localRank_padOrder_of_mem
#print axioms ImproveAudit.cg_localRank_padOrder_of_not_mem
#print axioms ImproveAudit.cg_lt_of_mem_runSet
#print axioms ImproveAudit.cg_pad_localRuns_iff_global
#print axioms ImproveAudit.cg_pad_global_needs_stop
#print axioms ImproveAudit.cg_rowRuns_append_false
#print axioms ImproveAudit.cg_rowRuns_padList
#print axioms ImproveAudit.cg_rowRuns_global_ne_local
#print axioms ImproveAudit.cg_localRuns_iff_listRuns
#print axioms ImproveAudit.cg_localRuns_eq_of_restrict
#print axioms ImproveAudit.cg_localRank_congr
#print axioms ImproveAudit.cg_localRuns_padOrder
#print axioms ImproveAudit.cg_localRuns_listOrder
#print axioms ImproveAudit.cg_localRuns_pad_eq_listOrder
#print axioms ImproveAudit.cg_localList_filter
#print axioms ImproveAudit.cg_localRank_outside_not_restricted
#print axioms ImproveAudit.cg_layerPositions_congr
#print axioms ImproveAudit.cg_bdInsertRow_congr
#print axioms ImproveAudit.cg_layerPositions_padOrder
#print axioms ImproveAudit.cg_q5Row_congr
#print axioms ImproveAudit.cg_q5GroupRows_congr
#print axioms ImproveAudit.cg_q5PieceOut_congr
#print axioms ImproveAudit.cg_target74Post_congr
#print axioms ImproveAudit.cg_target74PostC_congr
#print axioms ImproveAudit.cg_q5Run74Ok_congr
#print axioms ImproveAudit.cg_pieceScratch74_pad_iff
#print axioms ImproveAudit.cg_step11Union74_compressed
#print axioms ImproveAudit.cg_report_runs_within
#print axioms ImproveAudit.cg_stop_le_of_runSet_lt
#print axioms ImproveAudit.cg_bdInsertRow_stop_le
#print axioms ImproveAudit.cg_bdInsertRow_spec_bounded
#print axioms ImproveAudit.cg_bdInsertRow_length_eq_rowRuns
#print axioms ImproveAudit.cg_bdInsertRow_stop_needs_input
#print axioms ImproveAudit.cg_orderWords_listOrder
#print axioms ImproveAudit.cg_orderWords_padOrder
#print axioms ImproveAudit.cg_piece74Ranks_list
