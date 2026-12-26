module

public import Imp13RoundSpecAudit
public import Imp12RepTableRamAudit
public import View74BuildAudit
public import Cache74OwnAudit

namespace ImproveAudit

open Finset BaselineAudit UDG.Ram

section FirstOcc

@[expose] public def rp31New (lab : ℕ → ℕ) (y : ℕ) : Bool := decide (∀ z < y, lab z ≠ lab y)

@[expose] public def rp31Reps (lab : ℕ → ℕ) (t : ℕ) : List ℕ := (List.range t).filter (rp31New lab)

@[expose] public def rp31Labs (lab : ℕ → ℕ) (t : ℕ) : List ℕ := (rp31Reps lab t).map lab

@[expose] public def rp31M (lab : ℕ → ℕ) (t l : ℕ) : ℕ :=
  if l ∈ rp31Labs lab t then (rp31Labs lab t).idxOf l + 1 else 0

public theorem rp31Reps_succ (lab : ℕ → ℕ) (t : ℕ) :
    rp31Reps lab (t + 1) = rp31Reps lab t ++ (if rp31New lab t then [t] else []) := by
  unfold rp31Reps
  rw [List.range_succ, List.filter_append]
  cases h : rp31New lab t <;> simp [h]

public theorem rp31_mem_reps (lab : ℕ → ℕ) (t y : ℕ) :
    y ∈ rp31Reps lab t ↔ y < t ∧ rp31New lab y = true := by
  simp [rp31Reps]

public theorem rp31_mem_labs (lab : ℕ → ℕ) (t l : ℕ) :
    l ∈ rp31Labs lab t ↔ ∃ y < t, lab y = l := by
  induction t with
  | zero => simp [rp31Labs, rp31Reps]
  | succ t ih =>
    unfold rp31Labs at ih ⊢
    rw [rp31Reps_succ, List.map_append, List.mem_append, ih]
    by_cases hn : rp31New lab t = true
    · simp only [hn, ↓reduceIte, List.map_cons, List.map_nil, List.mem_singleton]
      constructor
      · rintro (⟨y, hy, e⟩ | e)
        · exact ⟨y, by omega, e⟩
        · exact ⟨t, by omega, e.symm⟩
      · rintro ⟨y, hy, e⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hy with h | rfl
        · exact Or.inl ⟨y, h, e⟩
        · exact Or.inr e.symm
    · simp only [hn, Bool.false_eq_true, ↓reduceIte, List.map_nil, List.not_mem_nil, or_false]
      have hn' : ∃ z < t, lab z = lab t := by
        by_contra hc
        apply hn
        simp only [rp31New, decide_eq_true_eq]
        intro z hz e
        exact hc ⟨z, hz, e⟩
      constructor
      · rintro ⟨y, hy, e⟩
        exact ⟨y, by omega, e⟩
      · rintro ⟨y, hy, e⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hy with h | rfl
        · exact ⟨y, h, e⟩
        · obtain ⟨z, hz, ez⟩ := hn'
          exact ⟨z, hz, ez.trans e⟩

public theorem rp31_new_iff (lab : ℕ → ℕ) (t : ℕ) :
    rp31New lab t = true ↔ lab t ∉ rp31Labs lab t := by
  rw [rp31_mem_labs]
  simp only [rp31New, decide_eq_true_eq, not_exists, not_and]

public theorem rp31Labs_succ_new {lab : ℕ → ℕ} {t : ℕ} (h : rp31New lab t = true) :
    rp31Labs lab (t + 1) = rp31Labs lab t ++ [lab t] := by
  unfold rp31Labs
  rw [rp31Reps_succ]
  simp [h]

public theorem rp31Labs_succ_old {lab : ℕ → ℕ} {t : ℕ} (h : rp31New lab t = false) :
    rp31Labs lab (t + 1) = rp31Labs lab t := by
  unfold rp31Labs
  rw [rp31Reps_succ]
  simp [h]

public theorem rp31Reps_length (lab : ℕ → ℕ) (t : ℕ) :
    (rp31Labs lab t).length = (rp31Reps lab t).length := by
  simp [rp31Labs]

public theorem rp31Reps_length_le (lab : ℕ → ℕ) (t : ℕ) : (rp31Reps lab t).length ≤ t :=
  (List.length_filter_le _ _).trans (by simp)

public theorem rp31M_succ_new {lab : ℕ → ℕ} {t : ℕ} (h : rp31New lab t = true) (l : ℕ) :
    rp31M lab (t + 1) l = if l = lab t then (rp31Reps lab t).length + 1 else rp31M lab t l := by
  have nm := (rp31_new_iff lab t).mp h
  unfold rp31M
  rw [rp31Labs_succ_new h]
  by_cases hl : l = lab t
  · subst hl
    simp only [List.mem_append, List.mem_singleton, or_true, ↓reduceIte,
      List.idxOf_append_of_notMem nm, rp31Reps_length]
    simp
  · simp only [hl, ↓reduceIte, List.mem_append, List.mem_singleton, or_false]
    split_ifs with hm
    · rw [List.idxOf_append_of_mem hm]
    · rfl

public theorem rp31M_succ_old {lab : ℕ → ℕ} {t : ℕ} (h : rp31New lab t = false) (l : ℕ) :
    rp31M lab (t + 1) l = rp31M lab t l := by
  unfold rp31M
  rw [rp31Labs_succ_old h]

public theorem rp31_idx_succ_new {lab : ℕ → ℕ} {t : ℕ} (h : rp31New lab t = true) :
    (rp31Labs lab (t + 1)).idxOf (lab t) = (rp31Reps lab t).length := by
  rw [rp31Labs_succ_new h, List.idxOf_append_of_notMem ((rp31_new_iff lab t).mp h),
    rp31Reps_length]
  simp

public theorem rp31_idx_succ_old {lab : ℕ → ℕ} {t : ℕ} (h : rp31New lab t = false) :
    (rp31Labs lab (t + 1)).idxOf (lab t) = rp31M lab t (lab t) - 1 := by
  have hm : lab t ∈ rp31Labs lab t := by
    by_contra hc
    have := (rp31_new_iff lab t).mpr hc
    rw [h] at this
    exact Bool.false_ne_true this
  rw [rp31Labs_succ_old h]
  unfold rp31M
  simp [hm]

public theorem rp31M_le (lab : ℕ → ℕ) (t l : ℕ) : rp31M lab t l ≤ t := by
  unfold rp31M
  split_ifs with hm
  · have := List.idxOf_lt_length_of_mem hm
    have := rp31Reps_length_le lab t
    rw [rp31Reps_length] at *
    omega
  · omega

public theorem rp31M_pos_iff (lab : ℕ → ℕ) (t l : ℕ) : rp31M lab t l = 0 ↔ l ∉ rp31Labs lab t := by
  unfold rp31M
  split_ifs with hm <;> simp [hm]

public theorem rp31_reps_inj {lab : ℕ → ℕ} {t a b : ℕ} (ha : a ∈ rp31Reps lab t)
    (hb : b ∈ rp31Reps lab t) (e : lab a = lab b) : a = b := by
  have na := ((rp31_mem_reps lab t a).mp ha).2
  have nb := ((rp31_mem_reps lab t b).mp hb).2
  simp only [rp31New, decide_eq_true_eq] at na nb
  rcases lt_trichotomy a b with h | h | h
  · exact absurd e (nb a h)
  · exact h
  · exact absurd e.symm (na b h)

public theorem rp31Reps_prefix (lab : ℕ → ℕ) {t t' : ℕ} (h : t ≤ t') :
    ∃ rest, rp31Reps lab t' = rp31Reps lab t ++ rest := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold rp31Reps
  rw [List.range_add, List.filter_append]
  exact ⟨_, rfl⟩

public theorem rp31_idxOf_map {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α → β)
    (l : List α) (a : α) (h : ∀ b ∈ l, f b = f a → b = a) :
    (l.map f).idxOf (f a) = l.idxOf a := by
  induction l with
  | nil => simp
  | cons b l ih =>
    by_cases hb : b = a
    · subst hb
      simp
    · have hf : f b ≠ f a := fun e ↦ hb (h b (by simp) e)
      rw [List.map_cons, List.idxOf_cons_ne _ hf, List.idxOf_cons_ne _ hb,
        ih fun c hc e ↦ h c (by simp [hc]) e]

end FirstOcc

section Bridge

variable {n : ℕ}

@[expose] public def rp31LabN (lab : Fin n → ℕ) (y : ℕ) : ℕ := if h : y < n then lab ⟨y, h⟩ else 0

public theorem rp31LabN_fin (lab : Fin n → ℕ) (x : Fin n) : rp31LabN lab x = lab x := by
  simp [rp31LabN]

@[expose] public def rp31Cls (lab : Fin n → ℕ) (x : Fin n) : Fin n :=
  (univ.filter fun y ↦ lab y = lab x).min' ⟨x, by simp⟩

public theorem rp31Cls_lab (lab : Fin n → ℕ) (x : Fin n) : lab (rp31Cls lab x) = lab x := by
  have := min'_mem (univ.filter fun y ↦ lab y = lab x) ⟨x, by simp⟩
  exact (mem_filter.mp this).2

public theorem rp31Cls_min (lab : Fin n → ℕ) {x z : Fin n} (h : lab z = lab x) :
    rp31Cls lab x ≤ z :=
  min'_le _ _ (by simp [h])

public theorem rp31Cls_le (lab : Fin n → ℕ) (x : Fin n) : rp31Cls lab x ≤ x :=
  rp31Cls_min lab rfl

public theorem rp31_new_cls (lab : Fin n → ℕ) (x : Fin n) :
    rp31New (rp31LabN lab) (rp31Cls lab x) = true := by
  simp only [rp31New, decide_eq_true_eq]
  intro z hz e
  have hzn : z < n := lt_trans hz (rp31Cls lab x).isLt
  rw [rp31LabN_fin, rp31Cls_lab lab x] at e
  simp only [rp31LabN, hzn, ↓reduceDIte] at e
  have := rp31Cls_min lab (z := ⟨z, hzn⟩) e
  rw [Fin.le_def] at this
  simp only at this
  omega

public theorem rp31_cls_of_new (lab : Fin n → ℕ) (y : Fin n)
    (h : rp31New (rp31LabN lab) y = true) : rp31Cls lab y = y := by
  refine le_antisymm (rp31Cls_le lab y) ?_
  by_contra hc
  simp only [rp31New, decide_eq_true_eq] at h
  have lt : ((rp31Cls lab y : Fin n) : ℕ) < y := by
    rw [not_le, Fin.lt_def] at hc
    exact hc
  apply h _ lt
  rw [rp31LabN_fin, rp31LabN_fin, rp31Cls_lab lab y]

public theorem rp31_mem_image_iff (lab : Fin n → ℕ) (y : Fin n) :
    y ∈ univ.image (rp31Cls lab) ↔ rp31New (rp31LabN lab) y = true := by
  constructor
  · intro hy
    obtain ⟨x, -, rfl⟩ := mem_image.mp hy
    exact rp31_new_cls lab x
  · intro h
    exact mem_image.mpr ⟨y, mem_univ _, rp31_cls_of_new lab y h⟩

public theorem rp31_sort_eq (lab : Fin n → ℕ) :
    ((univ.image (rp31Cls lab)).sort (· ≤ ·)).map Fin.val = rp31Reps (rp31LabN lab) n := by
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) ?_ ?_ ?_
  · exact (Finset.sortedLT_sort _).pairwise.map _ fun a b h ↦ h
  · exact List.pairwise_lt_range.filter _
  · intro a
    rw [rp31_mem_reps, List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [Finset.mem_sort, rp31_mem_image_iff] at hy
      exact ⟨y.isLt, hy⟩
    · rintro ⟨ha, hn⟩
      refine ⟨⟨a, ha⟩, ?_, rfl⟩
      rw [Finset.mem_sort, rp31_mem_image_iff]
      exact hn

public theorem rp31_idx_eq (lab : Fin n → ℕ) (x : Fin n) :
    ((univ.image (rp31Cls lab)).sort (· ≤ ·)).idxOf (rp31Cls lab x) =
      (rp31Labs (rp31LabN lab) (x + 1)).idxOf (lab x) := by
  set S := (univ.image (rp31Cls lab)).sort (· ≤ ·)
  have e1 : S.idxOf (rp31Cls lab x) = (S.map Fin.val).idxOf (rp31Cls lab x : ℕ) :=
    (rp31_idxOf_map Fin.val S _ fun b _ e ↦ Fin.ext e).symm
  have hmem : ((rp31Cls lab x : Fin n) : ℕ) ∈ rp31Reps (rp31LabN lab) n :=
    (rp31_mem_reps _ _ _).mpr ⟨(rp31Cls lab x).isLt, rp31_new_cls lab x⟩
  have e2 : (rp31Reps (rp31LabN lab) n).idxOf (rp31Cls lab x : ℕ) =
      (rp31Labs (rp31LabN lab) n).idxOf (rp31LabN lab (rp31Cls lab x)) :=
    (rp31_idxOf_map (rp31LabN lab) _ _ fun b hb e ↦ rp31_reps_inj hb hmem e).symm
  have hlx : rp31LabN lab (rp31Cls lab x) = lab x := by rw [rp31LabN_fin, rp31Cls_lab lab x]
  obtain ⟨rest, hrest⟩ := rp31Reps_prefix (rp31LabN lab) (show (x : ℕ) + 1 ≤ n from x.isLt)
  have hin : lab x ∈ rp31Labs (rp31LabN lab) (x + 1) :=
    (rp31_mem_labs _ _ _).mpr ⟨x, by omega, rp31LabN_fin lab x⟩
  have e3 : rp31Labs (rp31LabN lab) n = rp31Labs (rp31LabN lab) (x + 1) ++ rest.map (rp31LabN lab) := by
    unfold rp31Labs
    rw [hrest, List.map_append]
  rw [e1, rp31_sort_eq, e2, hlx, e3, List.idxOf_append_of_mem hin]

public theorem rp31_famRep_eq {K : Type*} [DecidableEq K] (hn : 0 < n) (κ : Fin n → K)
    (lab : Fin n → ℕ) (h : ∀ x y, lab x = lab y ↔ κ x = κ y) (x : Fin n) :
    famRep (ordChoices (⟨0, hn⟩ : Fin n)) κ univ x = rp31Cls lab x := by
  unfold famRep rp31Cls
  have e : (univ.filter fun y ↦ κ y = κ x) = univ.filter fun y ↦ lab y = lab x :=
    filter_congr fun y _ ↦ (h y x).symm
  rw [e, ordChoices_pick _ ⟨x, by simp⟩]

end Bridge

section Family

variable {n : ℕ}

@[expose] public noncomputable def rp31Rows (ctx : Section74Context n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (s : Fin (2 * ctx.σ + 1)) : List (Fin n → Bool) :=
  (familyIdx (fun i ↦ raw (roundTableIndex j i)) s).map (ctx.rowMatrix j)

@[expose] public noncomputable def rp31Lab (ctx : Section74Context n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (s : Fin (2 * ctx.σ + 1)) : Fin n → ℕ :=
  refineMembershipRows (fun _ ↦ 0) (rp31Rows ctx raw j s)

public theorem rp31_lab_iff (ctx : Section74Context n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    {s : Fin (2 * ctx.σ + 1)} {f : RoundRowFamily} (hs : slotFamily ctx.σ s = f) (x y : Fin n) :
    rp31Lab ctx raw j s x = rp31Lab ctx raw j s y ↔
      famKey (famRows ctx.σ n f) (unitRow ctx.point ctx.kind (ctx.radius j) ctx.σ)
          (fun i ↦ raw (roundTableIndex j i)) x =
        famKey (famRows ctx.σ n f) (unitRow ctx.point ctx.kind (ctx.radius j) ctx.σ)
          (fun i ↦ raw (roundTableIndex j i)) y := by
  have hl := familyIdx_sampleRowList (fun i ↦ raw (roundTableIndex j i)) s (ctx.rowMatrix j)
  have hidx : ∀ i, i ∈ familyIdx (fun i ↦ raw (roundTableIndex j i)) s ↔
      i ∈ famRows ctx.σ n f ∧ raw (roundTableIndex j i) = true := by
    intro i
    rw [hl.mem_iff]
    simp [famRows, hs]
  have hrow : ∀ i, ctx.rowMatrix j i = unitRow ctx.point ctx.kind (ctx.radius j) ctx.σ i :=
    fun i ↦ rfl
  unfold rp31Lab
  rw [refineMembershipRows_zero_eq_iff]
  constructor
  · intro h
    ext i
    simp only [famKey, mem_filter]
    constructor
    · rintro ⟨⟨hi, hd⟩, hx⟩
      have := h _ (List.mem_map.mpr ⟨i, (hidx i).mpr ⟨hi, hd⟩, rfl⟩)
      rw [hrow] at this
      exact ⟨⟨hi, hd⟩, this ▸ hx⟩
    · rintro ⟨⟨hi, hd⟩, hy⟩
      have := h _ (List.mem_map.mpr ⟨i, (hidx i).mpr ⟨hi, hd⟩, rfl⟩)
      rw [hrow] at this
      exact ⟨⟨hi, hd⟩, this ▸ hy⟩
  · intro h r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hf, hd⟩ := (hidx i).mp hi
    have key := congrArg (fun t ↦ i ∈ t) h
    simp only [famKey, mem_filter, hf, hd, true_and, eq_iff_iff] at key
    rw [hrow]
    cases hx : unitRow ctx.point ctx.kind (ctx.radius j) ctx.σ i x <;>
      cases hy : unitRow ctx.point ctx.kind (ctx.radius j) ctx.σ i y <;> simp_all

public theorem rp31_rep_eq (ctx : Section74Context n) (hn : 0 < n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    {s : Fin (2 * ctx.σ + 1)} {f : RoundRowFamily} (hs : slotFamily ctx.σ s = f) :
    rep31 ctx raw j f = rp31Cls (rp31Lab ctx raw j s) := by
  funext x
  unfold rep31 roundRep
  simp only [hn, ↓reduceDIte]
  exact rp31_famRep_eq hn _ _ (rp31_lab_iff ctx raw j hs) x

public theorem rp31_famZ (ctx : Section74Context n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    {s : Fin (2 * ctx.σ + 1)} {f : RoundRowFamily} (hs : slotFamily ctx.σ s = f) :
    (familyIdx (fun i ↦ raw (roundTableIndex j i)) s).length = famZ31 ctx raw j f := by
  have hl := familyIdx_sampleRowList (fun i ↦ raw (roundTableIndex j i)) s (ctx.rowMatrix j)
  unfold famZ31
  rw [← List.toFinset_card_of_nodup hl.nodup]
  congr 1
  ext i
  rw [List.mem_toFinset, hl.mem_iff]
  simp [famRows, hs]

public theorem rp31_repList_eq (ctx : Section74Context n) (hn : 0 < n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    {s : Fin (2 * ctx.σ + 1)} {f : RoundRowFamily} (hs : slotFamily ctx.σ s = f) :
    (repList31 ctx raw j f).map Fin.val = rp31Reps (rp31LabN (rp31Lab ctx raw j s)) n := by
  unfold repList31
  rw [rp31_rep_eq ctx hn raw j hs, rp31_sort_eq]

public theorem rp31_repQ_eq (ctx : Section74Context n) (hn : 0 < n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    {s : Fin (2 * ctx.σ + 1)} {f : RoundRowFamily} (hs : slotFamily ctx.σ s = f) :
    repQ31 ctx raw j f = (rp31Reps (rp31LabN (rp31Lab ctx raw j s)) n).length := by
  rw [← repList31_length, ← rp31_repList_eq ctx hn raw j hs, List.length_map]

public theorem rp31_repId_eq (ctx : Section74Context n) (hn : 0 < n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    {s : Fin (2 * ctx.σ + 1)} {f : RoundRowFamily} (hs : slotFamily ctx.σ s = f) (x : Fin n) :
    repId31 ctx raw j f x =
      (rp31Labs (rp31LabN (rp31Lab ctx raw j s)) (x + 1)).idxOf (rp31Lab ctx raw j s x) := by
  unfold repId31 repList31
  rw [rp31_rep_eq ctx hn raw j hs, rp31_idx_eq]

end Family

section Scan

@[expose] public def rp31NewBranch (C : ℕ) : Stmt :=
  .seq (bumpCell (C + 10) (C + 5) (C + 3) 1)
  (.seq (storeWordDeref (C + 6) (C + 10) 0)
  (.seq (addConstCell (C + 3) (C + 3) 1)
  (.seq (storeWordDeref (C + 3) (C + 8) 0) (copyWordCell (C + 3) (C + 9)))))

@[expose] public def rp31ScanBody (C : ℕ) : Stmt :=
  .seq (derefWordCell (C + 1) 0 (C + 7))
  (.seq (bumpCell (C + 8) (C + 2) (C + 7) 1)
  (.seq (derefWordCell (C + 8) 0 (C + 9))
  (.seq (iteCell (C + 9) (rp31NewBranch C) skipStmt)
  (.seq (subConstCell (C + 11) (C + 9) 1)
  (.seq (storeWordDeref (C + 11) (C + 4) 0)
  (.seq (addConstCell (C + 1) (C + 1) 1)
  (.seq (addConstCell (C + 4) (C + 4) 1)
  (.seq (addConstCell (C + 6) (C + 6) 1) (subConstCell C C 1)))))))))

@[expose] public def rp31ScanLoop (C : ℕ) : Stmt := whileCell C (rp31ScanBody C)

public theorem rp31_idx_eq_M (lab : ℕ → ℕ) (t : ℕ) :
    0 < rp31M lab (t + 1) (lab t) ∧
      (rp31Labs lab (t + 1)).idxOf (lab t) = rp31M lab (t + 1) (lab t) - 1 := by
  have hm : lab t ∈ rp31Labs lab (t + 1) := (rp31_mem_labs _ _ _).mpr ⟨t, by omega, rfl⟩
  unfold rp31M
  simp [hm]

public theorem rp31Branch_spec {w C Mb Lb n t : ℕ} {lab : ℕ → ℕ} {m : Mem w}
    (hMb : C + 12 ≤ Mb) (hLb : Mb + n ≤ Lb) (fit : Lb + n < 2 ^ w) (ht : t < n) (hl : lab t < n)
    (maddr : Holds m (C + 8) (Mb + lab t)) (vCell : Holds m (C + 9) (rp31M lab t (lab t)))
    (cntCell : Holds m (C + 3) (rp31Reps lab t).length) (lbCell : Holds m (C + 5) Lb)
    (xCell : Holds m (C + 6) t)
    (mCells : ∀ l, l < n → Holds m (Mb + l) (rp31M lab t l))
    (lCells : ∀ a, a < (rp31Reps lab t).length → Holds m (Lb + a) ((rp31Reps lab t).getD a 0)) :
    MemSpec (iteCell (C + 9) (rp31NewBranch C) skipStmt) m fun k m' ↦
      Holds m' (C + 9) (rp31M lab (t + 1) (lab t)) ∧
      Holds m' (C + 3) (rp31Reps lab (t + 1)).length ∧
      (∀ l, l < n → Holds m' (Mb + l) (rp31M lab (t + 1) l)) ∧
      (∀ a, a < (rp31Reps lab (t + 1)).length →
        Holds m' (Lb + a) ((rp31Reps lab (t + 1)).getD a 0)) ∧
      FrameOn (fun a ↦ a = C + 3 ∨ a = C + 9 ∨ a = C + 10 ∨ (Mb ≤ a ∧ a < Mb + n) ∨
        (Lb ≤ a ∧ a < Lb + n)) m m' ∧ k ≤ 36 := by
  have lenle := rp31Reps_length_le lab t
  cases hnew : rp31New lab t with
  | true =>
    have hz : rp31M lab t (lab t) = 0 :=
      (rp31M_pos_iff lab t (lab t)).mpr ((rp31_new_iff lab t).mp hnew)
    rw [hz] at vCell
    have hreps : rp31Reps lab (t + 1) = rp31Reps lab t ++ [t] := by
      rw [rp31Reps_succ]; simp [hnew]
    refine MemSpec.iteCell_zero (by simpa using vCell) ?_ (by omega)
    unfold rp31NewBranch
    mstep bumpCell_spec (mult := 1) (a := Lb) (b := (rp31Reps lab t).length) lbCell cntCell
    mstep storeWordDeref_spec (p := Lb + (rp31Reps lab t).length) (off := 0)
      (by vr_read xCell) (by vr_read)
    mstep addConstCell_spec (by vr_read cntCell)
    mstep storeWordDeref_spec (p := Mb + lab t) (off := 0) (by vr_read) (by vr_read maddr)
    mlast copyWordCell_spec (by vr_read)
    refine ⟨?_, ?_, fun l hl' ↦ ?_, fun a ha ↦ ?_, by vr_frame, by omega⟩
    · rw [rp31M_succ_new hnew]
      simp only [↓reduceIte]
      vr_val
    · rw [hreps, List.length_append, List.length_singleton]
      vr_val
    · rw [rp31M_succ_new hnew]
      by_cases he : l = lab t
      · subst he
        simp only [↓reduceIte]
        vr_val
      · simp only [he, ↓reduceIte]
        have := mCells l hl'
        vr_read this
    · rw [hreps] at ha ⊢
      rw [List.length_append, List.length_singleton] at ha
      by_cases hal : a < (rp31Reps lab t).length
      · rw [List.getD_append _ _ _ _ hal]
        vr_read (lCells a hal)
      · have e : a = (rp31Reps lab t).length := by omega
        subst e
        rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
        simp only [List.getD_cons_zero]
        vr_val
  | false =>
    have hm : lab t ∈ rp31Labs lab t := by
      by_contra hc
      have := (rp31_new_iff lab t).mpr hc
      rw [hnew] at this
      exact Bool.false_ne_true this
    have hpos : 0 < rp31M lab t (lab t) := by
      unfold rp31M; simp [hm]
    have hle := rp31M_le lab t (lab t)
    refine MemSpec.iteCell_nonzero vCell (ofNat_word_ne_zero hpos (by omega))
      (MemSpec.mono (skipStmt_spec m) ?_) (by omega)
    rintro k m' ⟨rfl, rfl⟩
    have hreps : rp31Reps lab (t + 1) = rp31Reps lab t := by
      rw [rp31Reps_succ]; simp [hnew]
    refine ⟨?_, ?_, fun l hl' ↦ ?_, fun a ha ↦ ?_, FrameOn.refl _ _, by omega⟩
    · rw [rp31M_succ_old hnew]; exact vCell
    · rw [hreps]; exact cntCell
    · rw [rp31M_succ_old hnew]; exact mCells l hl'
    · rw [hreps] at ha ⊢; exact lCells a ha

@[expose] public def rp31ScanW (C Mb I Lb n : ℕ) (a : ℕ) : Prop :=
  (C ≤ a ∧ a < C + 12) ∨ (Mb ≤ a ∧ a < Mb + n) ∨ (I ≤ a ∧ a < I + n) ∨ (Lb ≤ a ∧ a < Lb + n)

@[expose] public def Rp31ScanInv {w : ℕ} (C V Mb I Lb n : ℕ) (lab : ℕ → ℕ) (m : Mem w) (i : ℕ)
    (m' : Mem w) : Prop :=
  i ≤ n ∧ Holds m' C i ∧ Holds m' (C + 1) (V + (n - i)) ∧ Holds m' (C + 2) Mb ∧
  Holds m' (C + 3) (rp31Reps lab (n - i)).length ∧ Holds m' (C + 4) (I + (n - i)) ∧
  Holds m' (C + 5) Lb ∧ Holds m' (C + 6) (n - i) ∧
  (∀ l, l < n → Holds m' (Mb + l) (rp31M lab (n - i) l)) ∧
  (∀ a, a < (rp31Reps lab (n - i)).length →
    Holds m' (Lb + a) ((rp31Reps lab (n - i)).getD a 0)) ∧
  (∀ x, x < n - i → Holds m' (I + x) ((rp31Labs lab (x + 1)).idxOf (lab x))) ∧
  FrameOn (rp31ScanW C Mb I Lb n) m m'

set_option maxHeartbeats 4000000 in

public theorem rp31ScanBody_spec {w C V Mb I Lb n i : ℕ} {lab : ℕ → ℕ} {m m₁ : Mem w}
    (hMb : C + 12 ≤ Mb) (hV : Mb + n ≤ V) (hI : V + n ≤ I) (hLb : I + n ≤ Lb)
    (fit : Lb + n < 2 ^ w) (labLt : ∀ y, y < n → lab y < n)
    (labCells : ∀ y, y < n → Holds m (V + y) (lab y))
    (inv : Rp31ScanInv C V Mb I Lb n lab m (i + 1) m₁) :
    MemSpec (rp31ScanBody C) m₁ fun k m' ↦ Rp31ScanInv C V Mb I Lb n lab m i m' ∧ k ≤ 95 := by
  obtain ⟨hi, h0, h1, h2, h3, h4, h5, h6, mC, lC, rC, f⟩ := inv
  set t := n - (i + 1) with ht
  have tn : t < n := by omega
  have e : n - i = t + 1 := by omega
  have hl := labLt t tn
  have lab1 : Holds m₁ (V + t + 0) (lab t) := by
    rw [Nat.add_zero, Holds, f.read (by omega) (by unfold rp31ScanW; omega)]
    exact labCells t tn
  unfold rp31ScanBody
  mstep derefWordCell_spec (p := V + t) (off := 0) h1 lab1
  mstep bumpCell_spec (mult := 1) (a := Mb) (b := lab t) (by vr_read h2) (by vr_read)
  mstep derefWordCell_spec (p := Mb + 1 * lab t) (off := 0) (by vr_read) (by vr_read (mC _ hl))
  refine MemSpec.bind (rp31Branch_spec (C := C) (Mb := Mb) (Lb := Lb) (t := t) (by omega)
    (by omega) fit tn hl (by vr_read) (by vr_read (mC _ hl)) (by vr_read h3) (by vr_read h5)
    (by vr_read h6) (fun l hl' ↦ by vr_read (mC l hl')) (fun a ha ↦ by
      have := rp31Reps_length_le lab t
      vr_read (lC a ha))) ?_
  rintro k₄ m₄ ⟨v4, c4, mc4, lc4, f4, k4⟩
  have rd : ∀ a, a < 2 ^ w → a ≠ C + 3 → a ≠ C + 9 → a ≠ C + 10 → ¬ (Mb ≤ a ∧ a < Mb + n) →
      ¬ (Lb ≤ a ∧ a < Lb + n) → m₄ (BitVec.ofNat w a) = _ :=
    fun a fa h1 h2 h3 h4 h5 ↦ f4.read fa (by omega)
  obtain ⟨pos, idxv⟩ := rp31_idx_eq_M lab t
  have r4 : Holds m₄ (C + 4) (I + t) := by
    rw [Holds, rd _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    vr_read h4
  have r1 : Holds m₄ (C + 1) (V + t) := by
    rw [Holds, rd _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    vr_read h1
  have r6 : Holds m₄ (C + 6) t := by
    rw [Holds, rd _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    vr_read h6
  have r0 : Holds m₄ C (i + 1) := by
    rw [Holds, rd _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    vr_read h0
  have r2 : Holds m₄ (C + 2) Mb := by
    rw [Holds, rd _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    vr_read h2
  have r5 : Holds m₄ (C + 5) Lb := by
    rw [Holds, rd _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    vr_read h5
  have rR : ∀ x, x < t → Holds m₄ (I + x) ((rp31Labs lab (x + 1)).idxOf (lab x)) := by
    intro x hx
    rw [Holds, rd _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    vr_read (rC x hx)
  mstep subConstCell_spec (k := 1) v4 (by omega) (by omega) (by omega) pos
  mstep storeWordDeref_spec (p := I + t) (off := 0) (by vr_read) (by vr_read r4)
  mstep addConstCell_spec (by vr_read r1)
  mstep addConstCell_spec (by vr_read r4)
  mstep addConstCell_spec (by vr_read r6)
  mlast subConstCell_spec (by vr_read r0)
  unfold Rp31ScanInv
  rw [e]
  refine ⟨⟨by omega, by vr_val, by vr_val, by vr_read r2, by vr_read c4, by vr_val, by vr_read r5,
    by vr_val, fun l hl' ↦ ?_, fun a ha ↦ ?_, fun x hx ↦ ?_, ?_⟩, by omega⟩
  · have := mc4 l hl'
    vr_read this
  · have hb := rp31Reps_length_le lab (t + 1)
    have hla := lc4 a ha
    vr_read hla
  · by_cases hxt : x = t
    · subst hxt
      rw [idxv]
      vr_val
    · have := rR x (by omega)
      vr_read this
  · refine (f.trans ?_)
    have fh : FrameOn (rp31ScanW C Mb I Lb n) m₁ (cellUpdate (cellUpdate (cellUpdate m₁ (C + 7)
        (.word (BitVec.ofNat w (lab t)))) (C + 8) (.word (BitVec.ofNat w (Mb + 1 * lab t))))
        (C + 9) (.word (BitVec.ofNat w (rp31M lab t (lab t))))) := by
      unfold rp31ScanW; vr_frame
    refine fh.trans ((f4.mono fun a h ↦ by unfold rp31ScanW; omega).trans ?_)
    unfold rp31ScanW
    vr_frame

public theorem rp31Scan_spec {w C V Mb I Lb n : ℕ} {lab : ℕ → ℕ} {m : Mem w}
    (hMb : C + 12 ≤ Mb) (hV : Mb + n ≤ V) (hI : V + n ≤ I) (hLb : I + n ≤ Lb)
    (fit : Lb + n < 2 ^ w) (labLt : ∀ y, y < n → lab y < n)
    (labCells : ∀ y, y < n → Holds m (V + y) (lab y))
    (mZero : ∀ l, l < n → Holds m (Mb + l) 0)
    (c0 : Holds m C n) (c1 : Holds m (C + 1) V) (c2 : Holds m (C + 2) Mb) (c3 : Holds m (C + 3) 0)
    (c4 : Holds m (C + 4) I) (c5 : Holds m (C + 5) Lb) (c6 : Holds m (C + 6) 0) :
    MemSpec (rp31ScanLoop C) m fun k m' ↦
      Holds m' (C + 3) (rp31Reps lab n).length ∧ Holds m' (C + 5) Lb ∧
      (∀ a, a < (rp31Reps lab n).length → Holds m' (Lb + a) ((rp31Reps lab n).getD a 0)) ∧
      (∀ x, x < n → Holds m' (I + x) ((rp31Labs lab (x + 1)).idxOf (lab x))) ∧
      FrameOn (rp31ScanW C Mb I Lb n) m m' ∧ k ≤ 99 * n + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 95)
    (Rp31ScanInv C V Mb I Lb n lab m) (by omega) ?_ ?_ (N := n) ?_) ?_
  · rintro i m' ⟨hi, hc, -⟩
    exact ⟨by omega, hc⟩
  · intro i m₁ inv
    exact rp31ScanBody_spec hMb hV hI hLb fit labLt labCells inv
  · have r0 : rp31Reps lab 0 = [] := by simp [rp31Reps]
    have m0 : ∀ l, rp31M lab 0 l = 0 := fun l ↦ by simp [rp31M, rp31Labs, r0]
    unfold Rp31ScanInv
    simp only [Nat.sub_self, Nat.add_zero, r0, List.length_nil, m0]
    exact ⟨le_rfl, c0, c1, c2, c3, c4, c5, c6, mZero, fun a ha ↦ by omega, fun x hx ↦ by omega,
      FrameOn.refl _ _⟩
  · rintro k m' ⟨⟨-, -, -, -, h3, -, h5, -, -, lC, rC, f⟩, hk⟩
    simp only [Nat.sub_zero] at h3 lC rC
    exact ⟨h3, h5, lC, rC, f, by omega⟩

end Scan

section Glue

@[expose] public def rp31RowsSetup : Stmt :=
  .seq (copyWordCell 148 128)
  (.seq (addConstCell 129 (dir74Base .rows) 2)
  (.seq (copyWordCell 152 130)
  (.seq (copyWordCell 149 131)
  (.seq (copyWordCell 150 132) (copyWordCell 151 133)))))

public theorem rp31RowsSetup_spec {w tb Rb k lo hi : ℕ} {nbr : BitVec w} {m : Mem w}
    (big : 256 ≤ 2 ^ w) (c148 : Holds m 148 tb) (cRb : Holds m 230 Rb) (c152 : Holds m 152 k)
    (c149 : m (BitVec.ofNat w 149) = some (.word nbr)) (c150 : Holds m 150 lo)
    (c151 : Holds m 151 hi) :
    MemSpec rp31RowsSetup m fun c m' ↦
      Holds m' 128 tb ∧ Holds m' 129 (Rb + 2) ∧ Holds m' 130 k ∧
      m' (BitVec.ofNat w 131) = some (.word nbr) ∧ Holds m' 132 lo ∧ Holds m' 133 hi ∧
      FrameOn (fun i ↦ 128 ≤ i ∧ i < 134) m m' ∧ c = 26 := by
  unfold rp31RowsSetup
  rw [show dir74Base .rows = 230 from rfl]
  mstep copyWordCell_spec c148
  mstep addConstCell_spec (by vr_read cRb)
  mstep copyWordCell_spec (by vr_read c152)
  mstep copyWordCell_spec (by vr_read c149)
  mstep copyWordCell_spec (by vr_read c150)
  mlast copyWordCell_spec (by vr_read c151)
  exact ⟨by vr_read, by vr_read, by vr_read, by vr_read, by vr_read, by vr_read, by vr_frame, rfl⟩

@[expose] public def rp31DescSetup : Stmt :=
  .seq (copyWordCell (dir74Base .rows) 156)
  (.seq (addConstCell 157 156 2)
  (.seq (storeWordDeref 157 156 0)
  (.seq (storeWordDeref 137 156 1)
  (.seq (storeConstCell 1 160)
  (.seq (copyWordCell 156 163) (copyWordCell (dir74Base .views) 165))))))

public theorem rp31DescSetup_spec {w Rb Vb Z : ℕ} {m : Mem w} (big : 256 ≤ 2 ^ w)
    (rbLo : 256 ≤ Rb) (rbFit : Rb + 2 < 2 ^ w)
    (cRb : Holds m 230 Rb) (cVb : Holds m 232 Vb) (c137 : Holds m 137 Z) :
    MemSpec rp31DescSetup m fun c m' ↦
      Holds m' Rb (Rb + 2) ∧ Holds m' (Rb + 1) Z ∧ Holds m' 160 1 ∧ Holds m' 163 Rb ∧
      Holds m' 165 Vb ∧
      FrameOn (fun i ↦ i = 156 ∨ i = 157 ∨ i = 160 ∨ i = 163 ∨ i = 165 ∨ i = Rb ∨ i = Rb + 1)
        m m' ∧ c = 35 := by
  unfold rp31DescSetup
  rw [show dir74Base .rows = 230 from rfl, show dir74Base .views = 232 from rfl]
  mstep copyWordCell_spec cRb
  mstep addConstCell_spec (by vr_read)
  mstep storeWordDeref_spec (p := Rb) (off := 0) (by vr_read) (by vr_read)
  mstep storeWordDeref_spec (p := Rb) (off := 1) (by vr_read c137) (by vr_read)
  mstep storeConstCell_spec
  mstep copyWordCell_spec (by vr_read)
  mlast copyWordCell_spec (by vr_read cVb)
  exact ⟨by vr_read, by vr_read, by vr_read, by vr_read, by vr_read, by vr_frame, rfl⟩

@[expose] public def rp31FillSetup : Stmt :=
  .seq (copyWordCell dir74N 155)
  (.seq (copyWordCell (dir74Base .sort) 156) (storeConstCell 0 157))

public theorem rp31FillSetup_spec {w n Mb : ℕ} {m : Mem w} (big : 256 ≤ 2 ^ w)
    (cN : Holds m 193 n) (cMb : Holds m 231 Mb) :
    MemSpec rp31FillSetup m fun c m' ↦
      Holds m' 155 n ∧ Holds m' 156 Mb ∧ Holds m' 157 0 ∧
      FrameOn (fun i ↦ 155 ≤ i ∧ i < 158) m m' ∧ c = 11 := by
  unfold rp31FillSetup
  rw [show dir74Base .sort = 231 from rfl, show dir74N = 193 from rfl]
  mstep copyWordCell_spec cN
  mstep copyWordCell_spec (by vr_read cMb)
  mlast storeConstCell_spec
  exact ⟨by vr_read, by vr_read, by vr_read, by vr_frame, rfl⟩

@[expose] public def rp31ScanSetup : Stmt :=
  .seq (copyWordCell dir74N 155)
  (.seq (copyWordCell (dir74Base .views) 156)
  (.seq (copyWordCell (dir74Base .sort) 157)
  (.seq (storeConstCell 0 158)
  (.seq (copyWordCell 153 159)
  (.seq (bumpCell 160 153 dir74N 1) (storeConstCell 0 161))))))

public theorem rp31ScanSetup_spec {w n Vb Mb I : ℕ} {m : Mem w} (big : 256 ≤ 2 ^ w)
    (cN : Holds m 193 n) (cVb : Holds m 232 Vb) (cMb : Holds m 231 Mb) (cI : Holds m 153 I) :
    MemSpec rp31ScanSetup m fun c m' ↦
      Holds m' 155 n ∧ Holds m' 156 Vb ∧ Holds m' 157 Mb ∧ Holds m' 158 0 ∧ Holds m' 159 I ∧
      Holds m' 160 (I + n) ∧ Holds m' 161 0 ∧
      FrameOn (fun i ↦ 155 ≤ i ∧ i < 162) m m' ∧ c = 30 := by
  unfold rp31ScanSetup
  rw [show dir74Base .sort = 231 from rfl, show dir74Base .views = 232 from rfl,
    show dir74N = 193 from rfl]
  mstep copyWordCell_spec cN
  mstep copyWordCell_spec (by vr_read cVb)
  mstep copyWordCell_spec (by vr_read cMb)
  mstep storeConstCell_spec
  mstep copyWordCell_spec (by vr_read cI)
  mstep bumpCell_spec (mult := 1) (a := I) (b := n) (by vr_read cI) (by vr_read cN)
  mlast storeConstCell_spec
  exact ⟨by vr_read, by vr_read, by vr_read, by vr_read, by vr_read, by vr_val, by vr_read,
    by vr_frame, rfl⟩

@[expose] public def rp31TableSetup : Stmt :=
  .seq (bumpCell 156 153 dir74N 2)
  (.seq (storeWordDeref 158 156 0)
  (.seq (copyWordCell 154 129)
  (.seq (copyWordCell 152 130)
  (.seq (copyWordCell 149 131)
  (.seq (copyWordCell 150 132)
  (.seq (copyWordCell 151 133)
  (.seq (copyWordCell 158 134) (copyWordCell 160 135))))))))

public theorem rp31TableSetup_spec {w n I B k lo hi q Lb : ℕ} {nbr : BitVec w} {m : Mem w}
    (big : 256 ≤ 2 ^ w) (iLo : 256 ≤ I) (iFit : I + 2 * n < 2 ^ w)
    (cN : Holds m 193 n) (cI : Holds m 153 I) (cB : Holds m 154 B) (c152 : Holds m 152 k)
    (c149 : m (BitVec.ofNat w 149) = some (.word nbr)) (c150 : Holds m 150 lo)
    (c151 : Holds m 151 hi) (c158 : Holds m 158 q) (c160 : Holds m 160 Lb) :
    MemSpec rp31TableSetup m fun c m' ↦
      Holds m' (I + 2 * n) q ∧ Holds m' 129 B ∧ Holds m' 130 k ∧
      m' (BitVec.ofNat w 131) = some (.word nbr) ∧ Holds m' 132 lo ∧ Holds m' 133 hi ∧
      Holds m' 134 q ∧ Holds m' 135 Lb ∧
      FrameOn (fun i ↦ (129 ≤ i ∧ i < 136) ∨ i = 156 ∨ i = I + 2 * n) m m' ∧ c = 44 := by
  unfold rp31TableSetup
  rw [show dir74N = 193 from rfl]
  mstep bumpCell_spec (mult := 2) (a := I) (b := n) cI cN
  mstep storeWordDeref_spec (p := I + 2 * n) (off := 0) (by vr_read c158) (by vr_read)
  mstep copyWordCell_spec (by vr_read cB)
  mstep copyWordCell_spec (by vr_read c152)
  mstep copyWordCell_spec (by vr_read c149)
  mstep copyWordCell_spec (by vr_read c150)
  mstep copyWordCell_spec (by vr_read c151)
  mstep copyWordCell_spec (by vr_read c158)
  mlast copyWordCell_spec (by vr_read c160)
  exact ⟨by vr_read, by vr_read, by vr_read, by vr_read, by vr_read, by vr_read, by vr_read,
    by vr_read, by vr_frame, rfl⟩

end Glue

section Family

variable {n : ℕ}

public theorem rp31_colBit (G : SimpleGraph (Fin n)) (kind : Fin n → ℕ) {r : ℤ} (hr : 1 ≤ r)
    (σ : ℕ) (f : RoundRowFamily) (a s : Fin n) :
    repColumnBit G kind (familyParams σ f).1 (familyParams σ f).2.1 (familyParams σ f).2.2
      (r - 1).toNat a s = roundBallBit G kind r f s a := by
  have h := repColumnBit_eq G kind hr f a s
  cases f with
  | previousFull =>
    simp only [familyParams, repParams, repColumnBit, Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact h
  | typed t => exact h
  | cumulative t => exact h

@[expose] public def Rp31Caller {w : ℕ} (m : Mem w) (tb : ℕ) (nbr : BitVec w) (lo hi k I B : ℕ) :
    Prop :=
  Holds m 148 tb ∧ m (BitVec.ofNat w 149) = some (.word nbr) ∧ Holds m 150 lo ∧
    Holds m 151 hi ∧ Holds m 152 k ∧ Holds m 153 I ∧ Holds m 154 B

public theorem Rp31Caller.frame {w tb lo hi k I B : ℕ} {nbr : BitVec w} {m m' : Mem w}
    {W : ℕ → Prop} (h : Rp31Caller m tb nbr lo hi k I B) (f : FrameOn W m m')
    (big : 256 ≤ 2 ^ w) (hW : ∀ i, 148 ≤ i → i < 155 → ¬ W i) :
    Rp31Caller m' tb nbr lo hi k I B := by
  obtain ⟨a, b, c, d, e, g, i⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Holds, f.read (by omega) (hW _ (by omega) (by omega))]; exact a
  · rw [f.read (by omega) (hW _ (by omega) (by omega))]; exact b
  · rw [Holds, f.read (by omega) (hW _ (by omega) (by omega))]; exact c
  · rw [Holds, f.read (by omega) (hW _ (by omega) (by omega))]; exact d
  · rw [Holds, f.read (by omega) (hW _ (by omega) (by omega))]; exact e
  · rw [Holds, f.read (by omega) (hW _ (by omega) (by omega))]; exact g
  · rw [Holds, f.read (by omega) (hW _ (by omega) (by omega))]; exact i

@[expose] public def rp31Program (bfs : Stmt) : Stmt :=
  .seq rp31RowsSetup
  (.seq (view74RowsProgram bfs 128)
  (.seq rp31DescSetup
  (.seq (.seq view74LabelsHeader (view74LabelsProgram 128))
  (.seq rp31FillSetup
  (.seq (fillProgram 155)
  (.seq rp31ScanSetup
  (.seq (rp31ScanLoop 155)
  (.seq rp31TableSetup (repTable74 bfs 128)))))))))

@[expose] public def rp31Steps (T : ℕ → ℕ) (n Z q : ℕ) : ℕ :=
  Z * (T n + 188 * n + 203) + q * (2 * T n + 190 * n + 190) + 197 * n + 309

@[expose] public def rp31W (n I B : ℕ) (a : ℕ) : Prop :=
  a < 147 ∨ (155 ≤ a ∧ a < 167) ∨ (cstackBase ≤ a ∧ a < seg n) ∨
    (regionBase n .bfsWork ≤ a ∧ a < regionBase n .views + seg n) ∨
    (I ≤ a ∧ a < I + 2 * n + 1) ∨ (B ≤ a ∧ a < B + n * n)

private theorem rp31_toNat_ite (b : Bool) : b.toNat = if b then 1 else 0 := by
  cases b <;> rfl

set_option maxHeartbeats 8000000 in

public theorem rp31Program_spec {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsCore74 bfs T)
    {ctx : Section74Context n} {L : StaticData74 n} {m : Mem (wordWidth 96 n)}
    (hn : 0 < n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (s : Fin (2 * ctx.σ + 1)) {f : RoundRowFamily} (hs : slotFamily ctx.σ s = f) {I B : ℕ}
    (st : Static74 m ctx L) (ready : BfsReady74 ctx.point m) (bits : View74TableBits ctx raw m)
    (iLo : regionBase n .views + seg n ≤ I) (iFit : I + 2 * n + 1 < 2 ^ wordWidth 96 n)
    (bLo : regionBase n .views + seg n ≤ B) (bFit : B + n * n < 2 ^ wordWidth 96 n)
    (disj : I + 2 * n + 1 ≤ B ∨ B + n * n ≤ I)
    (hk : ctx.E - 4 * ctx.Δ + j < 2 ^ wordWidth 96 n)
    (caller : Rp31Caller m (regionBase n .table + familyBitOffset ctx.σ n j s)
      (bitWord _ (familyParams ctx.σ f).1) (familyParams ctx.σ f).2.1 (familyParams ctx.σ f).2.2
      (ctx.E - 4 * ctx.Δ + j) I B) :
    MemSpec (rp31Program bfs) m fun k m' ↦
      RepWords31 ctx raw j f I B m' ∧ Static74 m' ctx L ∧ BfsReady74 ctx.point m' ∧
      FrameOn (rp31W n I B) m m' ∧
      k ≤ rp31Steps T n (famZ31 ctx raw j f) (repQ31 ctx raw j f) := by
  subst hs
  obtain ⟨bI, bT, bS, bB, bL⟩ := static74_bases n
  have low := low_le_seg n
  have segFit := segments_fit n
  have quad := quadratic_le_seg n
  have hR : regionBase n .rows = 6 * seg n := by simp [regionBase, segBase, Region74.index]
  have hSo : regionBase n .sort = 7 * seg n := by simp [regionBase, segBase, Region74.index]
  have hV : regionBase n .views = 8 * seg n := by simp [regionBase, segBase, Region74.index]
  have big : 256 ≤ 2 ^ wordWidth 96 n := by omega
  have nn : n * n + 4 * n + 8 ≤ seg n := by nlinarith
  have sig := st.sigma_eq
  obtain ⟨loLe, hiLe⟩ := familyParams_le ctx.σ s
  set Rb := regionBase n .rows with hRb
  set Vb := regionBase n .views with hVb
  set Mb := regionBase n .sort with hMb
  set idx := familyIdx (fun i ↦ raw (roundTableIndex j i)) s with hidx
  have hZ : idx.length ≤ n := familyIdx_length_le _ _
  have nZ : n * idx.length ≤ n * n := Nat.mul_le_mul_left _ hZ
  set lab := rp31Lab ctx raw j s with hlab
  set labN := rp31LabN lab with hlabN
  set q := (rp31Reps labN n).length with hqdef
  have hq : q ≤ n := rp31Reps_length_le _ _
  have qn : q * n ≤ n * n := Nat.mul_le_mul_right _ hq
  have hQ : repQ31 ctx raw j (slotFamily ctx.σ s) = q := rp31_repQ_eq ctx hn raw j rfl
  unfold rp31Program

  obtain ⟨c148, c149, c150, c151, c152, c153, c154⟩ := caller
  obtain ⟨dN, -, -, -, dB⟩ := st.dirs.dir
  refine MemSpec.bind (rp31RowsSetup_spec big c148 (dB .rows) c152 c149 c150 c151) ?_
  rintro k₁ m₁ ⟨d128, d129, d130, d131, d132, d133, f₁, rfl⟩
  obtain ⟨st₁, ready₁⟩ := rt_keep st ready f₁ fun i h ↦ by omega
  have cl₁ := Rp31Caller.frame ⟨c148, c149, c150, c151, c152, c153, c154⟩ f₁ big
    fun i h1 h2 ↦ by omega

  refine MemSpec.bind (view74Rows_paper (Ready := fun _ ctx m ↦ BfsReady74 ctx.point m)
    hbfs.toBfsSeeds74 (C := 128) (P := Rb + 2) j s raw st₁ ready₁ (by omega) (by omega) bits.1
    (fun q ↦ by
      have := q.isLt
      have := bits.1
      rw [f₁.read (by omega) (by omega)]
      exact bits.2 q)
    (by omega) (by omega) hk d128 d129 d130 d131 d132 d133) ?_
  rintro k₂ m₂ ⟨words, -, -, h137, ready₂, st₂, f₂, c₂⟩
  rw [← hidx] at words h137 f₂ c₂
  have cl₂ := cl₁.frame f₂ big fun i h1 h2 ↦ by omega

  obtain ⟨dN₂, -, -, -, dB₂⟩ := st₂.dirs.dir
  refine MemSpec.bind (rp31DescSetup_spec big (by omega) (by omega) (dB₂ .rows) (dB₂ .views)
    h137) ?_
  rintro k₃ m₃ ⟨e0, e1, e160, e163, e165, f₃, rfl⟩
  obtain ⟨st₃, ready₃⟩ := rt_keep st₂ ready₂ f₃ fun i h ↦ by omega
  have cl₃ := cl₂.frame f₃ big fun i h1 h2 ↦ by omega
  have words₃ : SampledMembershipWords m₃ (Rb + 2) (idx.map (ctx.rowMatrix j)) :=
    sampledMembershipWords_frame words fun i h1 h2 ↦ by
      simp only [List.length_map] at h2
      exact f₃.read (by omega) (by omega)

  obtain ⟨dN₃, -, -, -, dB₃⟩ := st₃.dirs.dir
  refine MemSpec.bind (view74LabelsPhase_spec (F := 1) (D := Rb) (V := Vb)
    (blocks := [idx.map (ctx.rowMatrix j)]) (base := fun _ ↦ Rb + 2) rfl dN₃ (dB₃ .labels)
    e160 e163 e165 le_rfl (by omega) (fun i h ↦ by omega)
    (fun i h ↦ by
      simp only [List.length_cons, List.length_nil] at h
      obtain rfl : i = 0 := by omega
      simp only [List.getElem_cons_zero, List.length_map]
      omega)
    (fun i h ↦ by
      simp only [List.length_cons, List.length_nil] at h
      obtain rfl : i = 0 := by omega
      simp only [List.getElem_cons_zero, List.length_map]
      omega)
    (by omega) (by omega)
    (fun i h ↦ by
      obtain rfl : i = 0 := by omega
      simpa using e0)
    (fun i h ↦ by
      simp only [List.length_cons, List.length_nil] at h
      obtain rfl : i = 0 := by omega
      simpa using e1)
    (fun i h ↦ by
      simp only [List.length_cons, List.length_nil] at h
      obtain rfl : i = 0 := by omega
      simpa using words₃)) ?_
  rintro k₄ m₄ ⟨labs, -, -, f₄, c₄⟩
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_map] at labs c₄
  obtain ⟨st₄, ready₄⟩ := rt_keep st₃ ready₃ f₄ fun i h ↦ by omega
  have cl₄ := cl₃.frame f₄ big fun i h1 h2 ↦ by omega

  obtain ⟨dN₄, -, -, -, dB₄⟩ := st₄.dirs.dir
  refine MemSpec.bind (rp31FillSetup_spec big dN₄ (dB₄ .sort)) ?_
  rintro k₅ m₅ ⟨e155, e156, e157, f₅, rfl⟩
  refine MemSpec.bind (fillProgram_spec (C := 155) (P := Mb) (n := n) (z := 0) (by omega)
    (by omega) e155 e156 e157) ?_
  rintro k₆ m₆ ⟨zero, keep₆, same₆, c₆⟩
  have f₆ : FrameOn (fun i ↦ (155 ≤ i ∧ i < 158) ∨ (Mb ≤ i ∧ i < Mb + n)) m₅ m₆ := by
    intro i fi wi
    rcases Nat.lt_or_ge i 155 with h | h
    · exact same₆ i fi (by omega) h
    · exact keep₆ i fi (by omega) (by omega)
  have f₅₆ : FrameOn (fun i ↦ (155 ≤ i ∧ i < 158) ∨ (Mb ≤ i ∧ i < Mb + n)) m₄ m₆ :=
    (f₅.mono fun i h ↦ by omega).trans f₆
  obtain ⟨st₆, ready₆⟩ := rt_keep st₄ ready₄ f₅₆ fun i h ↦ by omega
  have cl₆ := cl₄.frame f₅₆ big fun i h1 h2 ↦ by omega

  obtain ⟨dN₆, -, -, -, dB₆⟩ := st₆.dirs.dir
  refine MemSpec.bind (rp31ScanSetup_spec big dN₆ (dB₆ .views) (dB₆ .sort) cl₆.2.2.2.2.2.1) ?_
  rintro k₇ m₇ ⟨s155, s156, s157, s158, s159, s160, s161, f₇, rfl⟩
  have f₄₇ : FrameOn (fun i ↦ (155 ≤ i ∧ i < 162) ∨ (Mb ≤ i ∧ i < Mb + n)) m₄ m₇ :=
    (f₅₆.mono fun i h ↦ by omega).trans (f₇.mono fun i h ↦ by omega)
  have labLt : ∀ y, y < n → labN y < n := fun y hy ↦ by
    simp only [hlabN, rp31LabN, hy, ↓reduceDIte]
    exact refineMembershipRows_lt (fun _ ↦ hn) _ _
  have labCells : ∀ y, y < n → Holds m₇ (Vb + y) (labN y) := fun y hy ↦ by
    rw [Holds, f₄₇.read (by omega) (by omega)]
    have := labs y (by simp [hy])
    simp only [List.getElem_map, List.getElem_finRange] at this
    simp only [hlabN, rp31LabN, hy, ↓reduceDIte]
    exact this
  have mZero : ∀ l, l < n → Holds m₇ (Mb + l) 0 := fun l hl ↦ by
    rw [Holds, f₇.read (by omega) (by omega)]
    exact zero l hl
  refine MemSpec.bind (rp31Scan_spec (C := 155) (V := Vb) (Mb := Mb) (I := I) (Lb := I + n)
    (lab := labN) (by omega) (by omega) (by omega) le_rfl (by omega) labLt labCells mZero
    s155 s156 s157 s158 s159 s160 s161) ?_
  rintro k₈ m₈ ⟨q8, lb8, list8, r8, f₈, c₈⟩
  rw [← hqdef] at q8 list8
  have f₇₈ : FrameOn (rp31ScanW 155 Mb I (I + n) n) m₆ m₈ :=
    (f₇.mono fun i h ↦ by unfold rp31ScanW; omega).trans f₈
  obtain ⟨st₈, ready₈⟩ := rt_keep st₆ ready₆ f₇₈ fun i h ↦ by unfold rp31ScanW at h; omega
  have cl₈ := cl₆.frame f₇₈ big fun i h1 h2 ↦ by unfold rp31ScanW; omega

  obtain ⟨dN₈, -, -, -, -⟩ := st₈.dirs.dir
  obtain ⟨-, x149, x150, x151, x152, x153, x154⟩ := cl₈
  refine MemSpec.bind (rp31TableSetup_spec big (by omega) (by omega) dN₈ x153 x154 x152 x149
    x150 x151 q8 lb8) ?_
  rintro k₉ m₉ ⟨qI, t129, t130, t131, t132, t133, t134, t135, f₉, rfl⟩
  obtain ⟨st₉, ready₉⟩ := rt_keep st₈ ready₈ f₉ fun i h ↦ by omega

  have hL : (repList31 ctx raw j (slotFamily ctx.σ s)).map Fin.val = rp31Reps labN n :=
    rp31_repList_eq ctx hn raw j rfl
  have hlen : (repList31 ctx raw j (slotFamily ctx.σ s)).length = q := by
    rw [hqdef, ← hL, List.length_map]
  have hget : ∀ a (ha : a < q), (((repList31 ctx raw j (slotFamily ctx.σ s))[a]'(by rw [hlen]; exact ha) :
      Fin n) : ℕ) = (rp31Reps labN n).getD a 0 := by
    intro a ha
    rw [List.getD_eq_getElem _ _ (by omega)]
    simp only [← hL, List.getElem_map]
  let ids : Fin q → Fin n := fun ℓ ↦ (repList31 ctx raw j (slotFamily ctx.σ s))[(ℓ : ℕ)]'(by
    rw [hlen]; exact ℓ.isLt)
  have idCells : ∀ ℓ : Fin q, Holds m₉ (I + n + ℓ) (ids ℓ) := by
    intro ℓ
    rw [Holds, f₉.read (by omega) (by omega)]
    rw [hget ℓ ℓ.isLt]
    exact list8 ℓ ℓ.isLt
  have hk' : (ctx.radius j - 1).toNat = ctx.E - 4 * ctx.Δ + j := radius_sub_one_toNat ctx j
  refine MemSpec.mono (repTable74_spec hbfs (C := 128) (P := B) (A := I + n) (q := q)
    (k := ctx.E - 4 * ctx.Δ + j) ids st₉ ready₉ (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) hk (by omega) (by omega) idCells t129 t130 t131
    t132 t133 t134 t135) ?_
  rintro k₁₀ m₁₀ ⟨tab, -, ready₁₀, st₁₀, f₁₀, c₁₀⟩
  have r10 : ∀ a, seg n ≤ a →
      (a < regionBase n .bfsWork ∨ regionBase n .bfsWork + seg n ≤ a) →
      (a < B ∨ B + q * n ≤ a) → a < 2 ^ wordWidth 96 n →
      m₁₀ (BitVec.ofNat _ a) = m₉ (BitVec.ofNat _ a) := by
    intro a h2 h3 h4 fa
    refine f₁₀.read fa ?_
    unfold repTableW
    omega
  refine ⟨⟨fun x ↦ ?_, fun a ↦ ?_, ?_, fun a t ↦ ?_⟩, st₁₀, ready₁₀, ?_, ?_⟩
  ·
    rw [rp31_repId_eq ctx hn raw j rfl x, Holds, r10 _ (by omega) (by omega) (by omega) (by omega), f₉.read (by omega) (by omega)]
    have := r8 x x.isLt
    have e : labN x = lab x := rp31LabN_fin lab x
    rw [e] at this
    exact this
  ·
    have ha : (a : ℕ) < q := by rw [← hQ]; exact a.isLt
    rw [Holds, r10 _ (by omega) (by omega) (by omega) (by omega),
      f₉.read (by omega) (by omega), hget a ha]
    exact list8 a ha
  ·
    rw [hQ, Holds, r10 _ (by omega) (by omega) (by omega) (by omega)]
    exact qI
  ·
    have ha : (a : ℕ) < q := by rw [← hQ]; exact a.isLt
    have := tab ⟨a, ha⟩ t
    rw [hk'.symm, rp31_colBit ctx.graph ctx.kind (ctx.radius_spec.1 j), rp31_toNat_ite] at this
    exact this
  ·
    refine (f₁.mono fun i h ↦ by unfold rp31W; omega).trans ?_
    refine (f₂.mono fun i h ↦ by unfold rp31W cstackBase; omega).trans ?_
    refine (f₃.mono fun i h ↦ by unfold rp31W; omega).trans ?_
    refine (f₄.mono fun i h ↦ by unfold rp31W; omega).trans ?_
    refine (f₅₆.mono fun i h ↦ by unfold rp31W; omega).trans ?_
    refine (f₇₈.mono fun i h ↦ by unfold rp31ScanW at h; unfold rp31W; omega).trans ?_
    refine (f₉.mono fun i h ↦ by unfold rp31W; omega).trans ?_
    exact f₁₀.mono fun i h ↦ by unfold repTableW at h; unfold rp31W cstackBase; omega
  ·
    rw [← rp31_famZ ctx raw j rfl, ← hidx, hQ]
    unfold rp31Steps
    unfold rowSteps at c₂
    unfold repTableSteps at c₁₀
    nlinarith

end Family

section Round

variable {n : ℕ}

public theorem rp31_bases (n fi : ℕ) :
    repIdBase31 n fi = segBase n 31 + fi * (2 * n + 1) ∧
      repTabBase31 n fi = segBase n 30 + fi * (n * n) := by
  unfold repIdBase31 repTabBase31 lay31RepIdArr lay31RepId lay31RepTable lay31RepTab
  exact ⟨rfl, rfl⟩

public theorem rp31_layout (n : ℕ) {fi : ℕ} (hfi : fi < 73) :
    segBase n 31 ≤ repIdBase31 n fi ∧
    repIdBase31 n fi + (2 * n + 1) ≤ segBase n 31 + 73 * (2 * n + 1) ∧
    segBase n 31 + 73 * (2 * n + 1) + 512 ≤ segBase n 32 ∧
    segBase n 30 ≤ repTabBase31 n fi ∧ repTabBase31 n fi + n * n ≤ segBase n 31 ∧
    segBase n 32 + seg n ≤ 2 ^ wordWidth 96 n ∧ regionBase n .views + seg n ≤ segBase n 30 := by
  obtain ⟨hI, hB⟩ := rp31_bases n fi
  have quad := quadratic_le_seg n
  have segFit := segments_fit n
  have m1 : (fi + 1) * (2 * n + 1) ≤ 73 * (2 * n + 1) := Nat.mul_le_mul_right _ (by omega)
  have m2 : (fi + 1) * (n * n) ≤ 73 * (n * n) := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.succ_mul] at m1 m2
  have e1 : 73 * (2 * n + 1) + 512 ≤ seg n := by nlinarith
  have e2 : 73 * (n * n) ≤ seg n := by nlinarith
  have hV : regionBase n .views = 8 * seg n := by simp [regionBase, segBase, Region74.index]
  rw [hI, hB, hV]
  simp only [segBase]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

public theorem rp31W_views {n fi : ℕ} (hfi : fi < 73) (a : ℕ)
    (h : rp31W n (repIdBase31 n fi) (repTabBase31 n fi) a) : views31Writes n a := by
  obtain ⟨i1, i2, i3, b1, b2, -, -⟩ := rp31_layout n hfi
  unfold rp31W at h
  unfold views31Writes
  have e28 : segBase n 28 + 2 * seg n = segBase n 30 := by simp only [segBase]; ring
  omega

public theorem rp31Steps_le (T : ℕ → ℕ) {cg : ℕ} (hcg : 309 ≤ cg) (n Z q : ℕ) :
    rp31Steps T n Z q ≤ repCharge31 T cg n Z q := by
  unfold rp31Steps repCharge31
  have h1 : 309 ≤ cg * (lg31 n + 1) := le_trans hcg (Nat.le_mul_of_pos_right _ (by omega))
  calc Z * (T n + 188 * n + 203) + q * (2 * T n + 190 * n + 190) + 197 * n + 309
      ≤ 309 * ((Z + q + 1) * (T n + n + 1)) := by nlinarith
    _ ≤ cg * (lg31 n + 1) * ((Z + q + 1) * (T n + n + 1)) := Nat.mul_le_mul_right _ h1

public theorem rp31Family_spec {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsCore74 bfs T)
    {ctx : Section74Context n} {L : StaticData74 n} {m : Mem (wordWidth 96 n)} {cg : ℕ}
    (hcg : 309 ≤ cg) (hn : 0 < n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (j : Fin ctx.rounds) (s : Fin (2 * ctx.σ + 1)) {f : RoundRowFamily}
    (hs : slotFamily ctx.σ s = f) {fi : ℕ} (hfi : fi < 73)
    (st : Static74 m ctx L) (ready : BfsReady74 ctx.point m) (bits : View74TableBits ctx raw m)
    (hk : ctx.E - 4 * ctx.Δ + j < 2 ^ wordWidth 96 n)
    (caller : Rp31Caller m (regionBase n .table + familyBitOffset ctx.σ n j s)
      (bitWord _ (familyParams ctx.σ f).1) (familyParams ctx.σ f).2.1 (familyParams ctx.σ f).2.2
      (ctx.E - 4 * ctx.Δ + j) (repIdBase31 n fi) (repTabBase31 n fi)) :
    MemSpec (rp31Program bfs) m fun k m' ↦
      RepWords31 ctx raw j f (repIdBase31 n fi) (repTabBase31 n fi) m' ∧ Static74 m' ctx L ∧
      BfsReady74 ctx.point m' ∧ FrameOn (rp31W n (repIdBase31 n fi) (repTabBase31 n fi)) m m' ∧
      FrameOn (views31Writes n) m m' ∧
      k ≤ repCharge31 T cg n (famZ31 ctx raw j f) (repQ31 ctx raw j f) := by
  obtain ⟨i1, i2, i3, b1, b2, fit, vb⟩ := rp31_layout n hfi
  refine MemSpec.mono (rp31Program_spec hbfs hn raw j s hs st ready bits (by omega) (by omega)
    (by omega) (by omega) (Or.inr (by omega)) hk caller) ?_
  rintro k m' ⟨rw, st', ready', fr, cost⟩
  exact ⟨rw, st', ready', fr, fr.mono (rp31W_views hfi), cost.trans (rp31Steps_le T hcg _ _ _)⟩

public theorem rp31_repWords_frame {ctx : Section74Context n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {j : Fin ctx.rounds}
    {f : RoundRowFamily} {I B : ℕ} {W : ℕ → Prop} {m m' : Mem (wordWidth 96 n)}
    (h : RepWords31 ctx raw j f I B m) (fr : FrameOn W m m')
    (iFit : I + 2 * n + 1 ≤ 2 ^ wordWidth 96 n) (bFit : B + n * n ≤ 2 ^ wordWidth 96 n)
    (hI : ∀ a, I ≤ a → a < I + 2 * n + 1 → ¬ W a) (hB : ∀ a, B ≤ a → a < B + n * n → ¬ W a) :
    RepWords31 ctx raw j f I B m' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hq := repQ31_le ctx raw j f
  refine ⟨fun x ↦ ?_, fun a ↦ ?_, ?_, fun a s ↦ ?_⟩
  · have := x.isLt
    rw [Holds, fr.read (by omega) (hI _ (by omega) (by omega))]
    exact h1 x
  · have := a.isLt
    rw [Holds, fr.read (by omega) (hI _ (by omega) (by omega))]
    exact h2 a
  · rw [Holds, fr.read (by omega) (hI _ (by omega) (by omega))]
    exact h3
  · have ha := a.isLt
    have hs := s.isLt
    have hm : (a : ℕ) * n + n ≤ n * n := by
      have := Nat.mul_le_mul_right n (show (a : ℕ) + 1 ≤ n by omega)
      rwa [Nat.succ_mul] at this
    rw [Holds, fr.read (by omega) (hB _ (by omega) (by omega))]
    exact h4 a s

public theorem rp31_blocks_not_W (n : ℕ) {fi fi' : ℕ} (h : fi < 73) (h' : fi' < 73)
    (ne : fi ≠ fi') (a : ℕ)
    (ha : (repIdBase31 n fi ≤ a ∧ a < repIdBase31 n fi + 2 * n + 1) ∨
      (repTabBase31 n fi ≤ a ∧ a < repTabBase31 n fi + n * n)) :
    ¬ rp31W n (repIdBase31 n fi') (repTabBase31 n fi') a := by
  obtain ⟨i1, i2, i3, b1, b2, -, vb⟩ := rp31_layout n h
  obtain ⟨i1', i2', -, b1', b2', -, -⟩ := rp31_layout n h'
  obtain ⟨hI, hB⟩ := rp31_bases n fi
  obtain ⟨hI', hB'⟩ := rp31_bases n fi'
  have hlow := low_le_seg n
  have sep : (fi * (2 * n + 1) + (2 * n + 1) ≤ fi' * (2 * n + 1) ∧
      fi * (n * n) + n * n ≤ fi' * (n * n)) ∨
      (fi' * (2 * n + 1) + (2 * n + 1) ≤ fi * (2 * n + 1) ∧
      fi' * (n * n) + n * n ≤ fi * (n * n)) := by
    rcases Nat.lt_or_gt_of_ne ne with c | c
    · left
      have a1 := Nat.mul_le_mul_right (2 * n + 1) (show fi + 1 ≤ fi' by omega)
      have a2 := Nat.mul_le_mul_right (n * n) (show fi + 1 ≤ fi' by omega)
      rw [Nat.succ_mul] at a1 a2
      exact ⟨a1, a2⟩
    · right
      have a1 := Nat.mul_le_mul_right (2 * n + 1) (show fi' + 1 ≤ fi by omega)
      have a2 := Nat.mul_le_mul_right (n * n) (show fi' + 1 ≤ fi by omega)
      rw [Nat.succ_mul] at a1 a2
      exact ⟨a1, a2⟩
  have s30 : segBase n 30 + seg n = segBase n 31 := by simp only [segBase]; ring
  have s9 : regionBase n .bfsWork + 0 ≤ regionBase n .views := by
    simp [regionBase, segBase, Region74.index]; omega
  unfold rp31W cstackBase
  omega

end Round

section Loop

variable {n : ℕ}

@[expose] public def Rp31FamTable (ctx : Section74Context n) (j : Fin ctx.rounds)
    (slots : List (Fin (2 * ctx.σ + 1))) (FT : ℕ) (m : Mem (wordWidth 96 n)) : Prop :=
  ∀ i (h : i < slots.length),
    Holds m (FT + 6 * i) (regionBase n .table + familyBitOffset ctx.σ n j slots[i]) ∧
    m (BitVec.ofNat _ (FT + 6 * i + 1)) =
      some (.word (bitWord _ (familyParams ctx.σ (slotFamily ctx.σ slots[i])).1)) ∧
    Holds m (FT + 6 * i + 2) (familyParams ctx.σ (slotFamily ctx.σ slots[i])).2.1 ∧
    Holds m (FT + 6 * i + 3) (familyParams ctx.σ (slotFamily ctx.σ slots[i])).2.2 ∧
    Holds m (FT + 6 * i + 4) (repIdBase31 n (famIdx31 ctx.σ (slotFamily ctx.σ slots[i]))) ∧
    Holds m (FT + 6 * i + 5) (repTabBase31 n (famIdx31 ctx.σ (slotFamily ctx.σ slots[i])))

@[expose] public def rp31LoopBody (bfs : Stmt) : Stmt :=
  .seq (derefWordCell 168 0 148)
  (.seq (derefWordCell 168 1 149)
  (.seq (derefWordCell 168 2 150)
  (.seq (derefWordCell 168 3 151)
  (.seq (derefWordCell 168 4 153)
  (.seq (derefWordCell 168 5 154)
  (.seq (rp31Program bfs)
  (.seq (addConstCell 168 168 6) (subConstCell 167 167 1))))))))

@[expose] public def rp31Loop (bfs : Stmt) : Stmt := whileCell 167 (rp31LoopBody bfs)

@[expose] public def rp31LoopW (n : ℕ) (a : ℕ) : Prop :=
  a < 176 ∨ (cstackBase ≤ a ∧ a < seg n) ∨
    (regionBase n .bfsWork ≤ a ∧ a < regionBase n .views + seg n) ∨
    (segBase n 30 ≤ a ∧ a < repIdBase31 n 73)

public theorem rp31LoopW_views (n a : ℕ) (h : rp31LoopW n a) : views31Writes n a := by
  have := (rp31_layout n (fi := 0) (by norm_num)).2.2.2.2.2.2
  obtain ⟨hI, -⟩ := rp31_bases n 73
  obtain ⟨-, -, i3, -, -, -, -⟩ := rp31_layout n (fi := 0) (by norm_num)
  unfold rp31LoopW at h
  unfold views31Writes
  have e28 : segBase n 28 + 2 * seg n = segBase n 30 := by simp only [segBase]; ring
  omega

@[expose] public noncomputable def rp31LoopCost (T : ℕ → ℕ) (ctx : Section74Context n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (slots : List (Fin (2 * ctx.σ + 1))) (p : ℕ) : ℕ :=
  if h : p < slots.length then
    rp31Steps T n (famZ31 ctx raw j (slotFamily ctx.σ slots[p]))
      (repQ31 ctx raw j (slotFamily ctx.σ slots[p])) + 54
  else 0

@[expose] public def Rp31LoopInv (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (slots : List (Fin (2 * ctx.σ + 1))) (FT : ℕ) (m : Mem (wordWidth 96 n)) (i : ℕ)
    (m' : Mem (wordWidth 96 n)) : Prop :=
  i ≤ slots.length ∧ Holds m' 167 i ∧ Holds m' 168 (FT + 6 * (slots.length - i)) ∧
  Holds m' 152 (ctx.E - 4 * ctx.Δ + j) ∧ Static74 m' ctx L ∧ BfsReady74 ctx.point m' ∧
  View74TableBits ctx raw m' ∧ Rp31FamTable ctx j slots FT m' ∧
  (∀ p (h : p < slots.length), p < slots.length - i →
    RepWords31 ctx raw j (slotFamily ctx.σ slots[p])
      (repIdBase31 n (famIdx31 ctx.σ (slotFamily ctx.σ slots[p])))
      (repTabBase31 n (famIdx31 ctx.σ (slotFamily ctx.σ slots[p]))) m') ∧
  FrameOn (rp31LoopW n) m m'

set_option maxHeartbeats 8000000 in

public theorem rp31LoopBody_spec {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsCore74 bfs T)
    {ctx : Section74Context n} {L : StaticData74 n} {m m₁ : Mem (wordWidth 96 n)} (hn : 0 < n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    {slots : List (Fin (2 * ctx.σ + 1))} {FT i : ℕ}
    (hfi : ∀ p (h : p < slots.length), famIdx31 ctx.σ (slotFamily ctx.σ slots[p]) < 73)
    (hnd : (slots.map fun s ↦ famIdx31 ctx.σ (slotFamily ctx.σ s)).Nodup)
    (ftLo : regionBase n .views + seg n ≤ FT) (ftFit : FT + 6 * slots.length < 2 ^ wordWidth 96 n)
    (ftFree : ∀ a, FT ≤ a → a < FT + 6 * slots.length → a < segBase n 30 ∨ repIdBase31 n 73 ≤ a)
    (hk : ctx.E - 4 * ctx.Δ + j < 2 ^ wordWidth 96 n)
    (inv : Rp31LoopInv ctx L raw j slots FT m (i + 1) m₁) :
    MemSpec (rp31LoopBody bfs) m₁ fun k m' ↦
      Rp31LoopInv ctx L raw j slots FT m i m' ∧
        k ≤ rp31LoopCost T ctx raw j slots (slots.length - 1 - i) := by
  obtain ⟨hi, h167, h168, h152, st, ready, bits, tab, reps, fr⟩ := inv
  set F := slots.length with hF
  set p := F - (i + 1) with hp
  have pF : p < F := by omega
  have e1 : F - 1 - i = p := by omega
  have e2 : F - i = p + 1 := by omega
  have low := low_le_seg n
  have segFit := segments_fit n
  obtain ⟨bI, bT, bS, bB, bL⟩ := static74_bases n
  have hs30 : segBase n 30 = 30 * seg n := rfl
  have hs31 : segBase n 31 = 31 * seg n := rfl
  have hs32 : segBase n 32 = 32 * seg n := rfl
  have hV : regionBase n .views = 8 * seg n := by simp [regionBase, segBase, Region74.index]
  have big : 256 ≤ 2 ^ wordWidth 96 n := by omega
  set fi := famIdx31 ctx.σ (slotFamily ctx.σ slots[p]) with hfidef
  have hfp : fi < 73 := hfi p pF
  obtain ⟨i1, i2, i3, b1, b2, fit, vb⟩ := rp31_layout n hfp
  obtain ⟨top, -⟩ := rp31_bases n 73
  obtain ⟨hI, hB⟩ := rp31_bases n fi
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := tab p pF
  have ftp : FT + 6 * p + 5 < FT + 6 * F := by omega
  unfold rp31LoopBody
  mstep derefWordCell_spec (p := FT + 6 * p) (off := 0) h168 (by rw [Nat.add_zero]; exact t0)
  mstep derefWordCell_spec (p := FT + 6 * p) (off := 1) (by vr_read h168) (by vr_read t1)
  mstep derefWordCell_spec (p := FT + 6 * p) (off := 2) (by vr_read h168) (by vr_read t2)
  mstep derefWordCell_spec (p := FT + 6 * p) (off := 3) (by vr_read h168) (by vr_read t3)
  mstep derefWordCell_spec (p := FT + 6 * p) (off := 4) (by vr_read h168) (by vr_read t4)
  mstep derefWordCell_spec (p := FT + 6 * p) (off := 5) (by vr_read h168) (by vr_read t5)
  set m₇ := cellUpdate (cellUpdate (cellUpdate (cellUpdate (cellUpdate (cellUpdate m₁ 148
    (.word (BitVec.ofNat _ (regionBase n .table + familyBitOffset ctx.σ n j slots[p]))))
    149 (.word (bitWord _ (familyParams ctx.σ (slotFamily ctx.σ slots[p])).1)))
    150 (.word (BitVec.ofNat _ (familyParams ctx.σ (slotFamily ctx.σ slots[p])).2.1)))
    151 (.word (BitVec.ofNat _ (familyParams ctx.σ (slotFamily ctx.σ slots[p])).2.2)))
    153 (.word (BitVec.ofNat _ (repIdBase31 n fi))))
    154 (.word (BitVec.ofNat _ (repTabBase31 n fi))) with hm₇
  have f₇ : FrameOn (fun a ↦ (148 ≤ a ∧ a < 152) ∨ a = 153 ∨ a = 154) m₁ m₇ := by vr_frame
  obtain ⟨st₇, ready₇⟩ := rt_keep st ready f₇ fun a h ↦ by omega
  have bits₇ : View74TableBits ctx raw m₇ := ⟨bits.1, fun q ↦ by
    have := q.isLt
    have := bits.1
    rw [f₇.read (by omega) (by omega)]
    exact bits.2 q⟩
  have caller : Rp31Caller m₇ (regionBase n .table + familyBitOffset ctx.σ n j slots[p])
      (bitWord _ (familyParams ctx.σ (slotFamily ctx.σ slots[p])).1)
      (familyParams ctx.σ (slotFamily ctx.σ slots[p])).2.1
      (familyParams ctx.σ (slotFamily ctx.σ slots[p])).2.2 (ctx.E - 4 * ctx.Δ + j)
      (repIdBase31 n fi) (repTabBase31 n fi) := by
    refine ⟨by rw [hm₇]; vr_read, by rw [hm₇]; vr_read, by rw [hm₇]; vr_read,
      by rw [hm₇]; vr_read, ?_, by rw [hm₇]; vr_read, by rw [hm₇]; vr_read⟩
    rw [Holds, f₇.read (by omega) (by omega)]
    exact h152
  refine MemSpec.bind (rp31Program_spec hbfs hn raw j slots[p] rfl st₇ ready₇ bits₇ (by omega)
    (by omega) (by omega) (by omega) (Or.inr (by omega)) hk caller) ?_
  rintro k₈ m₈ ⟨rw₈, st₈, ready₈, f₈, c₈⟩
  have r8 : ∀ a, a < 2 ^ wordWidth 96 n → ¬ rp31W n (repIdBase31 n fi) (repTabBase31 n fi) a →
      ¬ ((148 ≤ a ∧ a < 152) ∨ a = 153 ∨ a = 154) → m₈ (BitVec.ofNat _ a) = m₁ (BitVec.ofNat _ a) :=
    fun a fa h1 h2 ↦ (f₈.read fa h1).trans (f₇.read fa h2)
  have r168 : Holds m₈ 168 (FT + 6 * p) := by
    rw [Holds, r8 _ (by omega) (by unfold rp31W cstackBase; omega) (by omega)]
    exact h168
  have r167 : Holds m₈ 167 (i + 1) := by
    rw [Holds, r8 _ (by omega) (by unfold rp31W cstackBase; omega) (by omega)]
    exact h167
  mstep addConstCell_spec r168
  mlast subConstCell_spec (by vr_read r167)
  have f₁₀ : FrameOn (fun a ↦ a = 167 ∨ a = 168) m₈ (cellUpdate (cellUpdate m₈ 168
      (.word (BitVec.ofNat _ (FT + 6 * p + 6)))) 167 (.word (BitVec.ofNat _ (i + 1 - 1)))) := by
    vr_frame
  obtain ⟨st₁₀, ready₁₀⟩ := rt_keep st₈ ready₈ f₁₀ fun a h ↦ by omega

  have keep : ∀ a, a < 2 ^ wordWidth 96 n → ¬ rp31W n (repIdBase31 n fi) (repTabBase31 n fi) a →
      ¬ ((148 ≤ a ∧ a < 152) ∨ a = 153 ∨ a = 154) → a ≠ 167 → a ≠ 168 →
      cellUpdate (cellUpdate m₈ 168 (.word (BitVec.ofNat _ (FT + 6 * p + 6)))) 167
        (.word (BitVec.ofNat _ (i + 1 - 1))) (BitVec.ofNat _ a) = m₁ (BitVec.ofNat _ a) := by
    intro a fa h1 h2 h3 h4
    rw [f₁₀.read fa (by omega)]
    exact r8 a fa h1 h2
  refine ⟨⟨by omega, by vr_val, ?_, ?_, st₁₀, ready₁₀, ?_, fun q hq ↦ ?_, fun p' hp' hlt ↦ ?_, ?_⟩,
    ?_⟩
  · simp (disch := omega) only [Holds, cellUpdate_other, cellUpdate_same]
    rw [e2]
    exact holds_word_congr (by ring)
  · rw [Holds, keep _ (by omega) (by unfold rp31W cstackBase; omega) (by omega) (by omega)
      (by omega)]
    exact h152
  · refine ⟨bits.1, fun q ↦ ?_⟩
    have := q.isLt
    have := bits.1
    rw [keep _ (by omega) (by unfold rp31W cstackBase; omega) (by omega) (by omega) (by omega)]
    exact bits.2 q
  ·
    obtain ⟨u0, u1, u2, u3, u4, u5⟩ := tab q hq
    have hqF : FT + 6 * q + 5 < FT + 6 * F := by omega
    have nw : ∀ r, r ≤ 5 → ¬ rp31W n (repIdBase31 n fi) (repTabBase31 n fi) (FT + 6 * q + r) := by
      intro r hr
      have := ftFree (FT + 6 * q + r) (by omega) (by omega)
      unfold rp31W cstackBase
      omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Holds, ← Nat.add_zero (FT + 6 * q), keep _ (by omega) (nw 0 (by omega)) (by omega)
        (by omega) (by omega)]
      simpa using u0
    · rw [keep _ (by omega) (nw 1 (by omega)) (by omega) (by omega) (by omega)]; exact u1
    · rw [Holds, keep _ (by omega) (nw 2 (by omega)) (by omega) (by omega) (by omega)]; exact u2
    · rw [Holds, keep _ (by omega) (nw 3 (by omega)) (by omega) (by omega) (by omega)]; exact u3
    · rw [Holds, keep _ (by omega) (nw 4 (by omega)) (by omega) (by omega) (by omega)]; exact u4
    · rw [Holds, keep _ (by omega) (nw 5 (by omega)) (by omega) (by omega) (by omega)]; exact u5
  ·
    have fi' := hfi p' hp'
    obtain ⟨i1', i2', -, b1', b2', -, -⟩ := rp31_layout n fi'
    by_cases hpp : p' = p
    · subst hpp
      refine rp31_repWords_frame rw₈ f₁₀ (by omega) (by omega) (fun a h1 h2 ↦ by omega)
        (fun a h1 h2 ↦ by omega)
    · have ne : famIdx31 ctx.σ (slotFamily ctx.σ slots[p']) ≠ fi := by
        intro e
        have e' : (slots.map fun s ↦ famIdx31 ctx.σ (slotFamily ctx.σ s))[p']'(by simp; omega) =
            (slots.map fun s ↦ famIdx31 ctx.σ (slotFamily ctx.σ s))[p]'(by simp; omega) := by
          simp only [List.getElem_map]
          exact e
        exact hpp ((List.Nodup.getElem_inj_iff hnd).mp e')
      have old := reps p' hp' (by omega)
      have fr' : FrameOn (fun a ↦ rp31W n (repIdBase31 n fi) (repTabBase31 n fi) a ∨
          ((148 ≤ a ∧ a < 152) ∨ a = 153 ∨ a = 154) ∨ a = 167 ∨ a = 168) m₁ (cellUpdate (cellUpdate m₈ 168
          (.word (BitVec.ofNat _ (FT + 6 * p + 6)))) 167 (.word (BitVec.ofNat _ (i + 1 - 1)))) :=
        fun a fa h ↦ keep a fa (fun h' ↦ h (Or.inl h')) (fun h' ↦ h (Or.inr (Or.inl h')))
          (fun h' ↦ h (Or.inr (Or.inr (Or.inl h')))) (fun h' ↦ h (Or.inr (Or.inr (Or.inr h'))))
      refine rp31_repWords_frame old fr' (by omega) (by omega) (fun a h1 h2 ↦ ?_)
        (fun a h1 h2 ↦ ?_)
      · have := rp31_blocks_not_W n fi' hfp ne a (Or.inl ⟨h1, h2⟩)
        rintro (hc | hc | hc | hc)
        exacts [this hc, by omega, by omega, by omega]
      · have := rp31_blocks_not_W n fi' hfp ne a (Or.inr ⟨h1, h2⟩)
        rintro (hc | hc | hc | hc)
        exacts [this hc, by omega, by omega, by omega]
  ·
    refine fr.trans ((f₇.mono fun a h ↦ by unfold rp31LoopW; omega).trans
      ((f₈.mono fun a h ↦ ?_).trans (f₁₀.mono fun a h ↦ by unfold rp31LoopW; omega)))
    unfold rp31W at h
    unfold rp31LoopW
    omega
  ·
    unfold rp31LoopCost
    rw [e1, dite_eq_left pF]
    omega

public theorem rp31Loop_spec {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsCore74 bfs T)
    {ctx : Section74Context n} {L : StaticData74 n} {m : Mem (wordWidth 96 n)} (hn : 0 < n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (slots : List (Fin (2 * ctx.σ + 1))) (FT : ℕ)
    (hfi : ∀ p (h : p < slots.length), famIdx31 ctx.σ (slotFamily ctx.σ slots[p]) < 73)
    (hnd : (slots.map fun s ↦ famIdx31 ctx.σ (slotFamily ctx.σ s)).Nodup)
    (ftLo : regionBase n .views + seg n ≤ FT) (ftFit : FT + 6 * slots.length < 2 ^ wordWidth 96 n)
    (ftFree : ∀ a, FT ≤ a → a < FT + 6 * slots.length → a < segBase n 30 ∨ repIdBase31 n 73 ≤ a)
    (hk : ctx.E - 4 * ctx.Δ + j < 2 ^ wordWidth 96 n)
    (st : Static74 m ctx L) (ready : BfsReady74 ctx.point m) (bits : View74TableBits ctx raw m)
    (tab : Rp31FamTable ctx j slots FT m) (c167 : Holds m 167 slots.length)
    (c168 : Holds m 168 FT) (c152 : Holds m 152 (ctx.E - 4 * ctx.Δ + j)) :
    MemSpec (rp31Loop bfs) m fun k m' ↦
      (∀ p (h : p < slots.length), RepWords31 ctx raw j (slotFamily ctx.σ slots[p])
        (repIdBase31 n (famIdx31 ctx.σ (slotFamily ctx.σ slots[p])))
        (repTabBase31 n (famIdx31 ctx.σ (slotFamily ctx.σ slots[p]))) m') ∧
      Static74 m' ctx L ∧ BfsReady74 ctx.point m' ∧ View74TableBits ctx raw m' ∧
      Rp31FamTable ctx j slots FT m' ∧ FrameOn (rp31LoopW n) m m' ∧
      k ≤ (∑ p ∈ Finset.range slots.length, (rp31LoopCost T ctx raw j slots p + 4)) + 3 := by
  have big := segments_fit n
  have low := low_le_seg n
  refine MemSpec.mono (MemSpec.countdown (Rp31LoopInv ctx L raw j slots FT m)
    (fun i ↦ rp31LoopCost T ctx raw j slots (slots.length - 1 - i)) (by omega) ?_ ?_
    (N := slots.length) ?_) ?_
  · rintro i m' ⟨hi, hc, -⟩
    exact ⟨by omega, hc⟩
  · intro i m₁ inv
    exact rp31LoopBody_spec hbfs hn raw j hfi hnd ftLo ftFit ftFree hk inv
  · refine ⟨le_rfl, c167, by simpa using c168, c152, st, ready, bits, tab,
      fun p hp h ↦ by omega, FrameOn.refl _ _⟩
  · rintro k m' ⟨⟨-, -, -, -, st', ready', bits', tab', reps, fr⟩, hk'⟩
    refine ⟨fun p hp ↦ reps p hp (by omega), st', ready', bits', tab', fr, ?_⟩
    have := Finset.sum_range_reflect (fun p ↦ rp31LoopCost T ctx raw j slots p + 4) slots.length
    rw [← this]
    exact hk'

public theorem rp31Loop_repReady {ctx : Section74Context n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {j : Fin ctx.rounds}
    {slots : List (Fin (2 * ctx.σ + 1))} {m : Mem (wordWidth 96 n)}
    (cover : ∀ leg : RoundLeg ctx.σ, leg.source ctx ≠ none →
      ∃ p, ∃ h : p < slots.length, slotFamily ctx.σ slots[p] = leg.family)
    (h : ∀ p (h : p < slots.length), RepWords31 ctx raw j (slotFamily ctx.σ slots[p])
      (repIdBase31 n (famIdx31 ctx.σ (slotFamily ctx.σ slots[p])))
      (repTabBase31 n (famIdx31 ctx.σ (slotFamily ctx.σ slots[p]))) m) :
    RepReady31 ctx raw j m := by
  intro leg hs
  obtain ⟨p, hp, e⟩ := cover leg hs
  have := h p hp
  rw [e] at this
  exact this

end Loop

section RoundFams

variable {n : ℕ}

@[expose] public def rp31Slots (σ : ℕ) : List (Fin (2 * σ + 1)) :=
  (List.finRange (2 * σ)).map Fin.castSucc

public theorem rp31Slots_length (σ : ℕ) : (rp31Slots σ).length = 2 * σ := by
  simp [rp31Slots]

public theorem rp31Slots_getElem (σ p : ℕ) (h : p < (rp31Slots σ).length) :
    ((rp31Slots σ)[p] : ℕ) = p := by
  simp [rp31Slots]

public theorem rp31_famIdx_slot (σ : ℕ) (s : Fin (2 * σ + 1)) :
    famIdx31 σ (slotFamily σ s) = if (s : ℕ) ≤ σ then (s : ℕ) else s + 1 := by
  unfold slotFamily
  split_ifs with h0 h1 h1 <;> simp only [famIdx31] <;> omega

public theorem rp31Slots_famIdx_lt {σ : ℕ} (hσ : σ ≤ 36) (p : ℕ) (h : p < (rp31Slots σ).length) :
    famIdx31 σ (slotFamily σ (rp31Slots σ)[p]) < 73 := by
  rw [rp31_famIdx_slot, rp31Slots_getElem]
  rw [rp31Slots_length] at h
  split_ifs <;> omega

public theorem rp31Slots_nodup (σ : ℕ) :
    ((rp31Slots σ).map fun s ↦ famIdx31 σ (slotFamily σ s)).Nodup := by
  refine List.Nodup.map_on ?_ ((List.nodup_finRange _).map (Fin.castSucc_injective _))
  intro x _ y _ e
  rw [rp31_famIdx_slot, rp31_famIdx_slot] at e
  apply Fin.ext
  split_ifs at e <;> omega

public theorem rp31Slots_cover (ctx : Section74Context n) (leg : RoundLeg ctx.σ)
    (hs : leg.source ctx ≠ none) :
    ∃ p, ∃ h : p < (rp31Slots ctx.σ).length, slotFamily ctx.σ (rp31Slots ctx.σ)[p] = leg.family := by
  have pos := ctx.sigmaPos
  have key : ∀ p (h : p < 2 * ctx.σ), slotFamily ctx.σ ⟨p, by omega⟩ = leg.family →
      ∃ p, ∃ h : p < (rp31Slots ctx.σ).length,
        slotFamily ctx.σ (rp31Slots ctx.σ)[p] = leg.family := by
    intro p hp e
    refine ⟨p, by rw [rp31Slots_length]; exact hp, ?_⟩
    rw [← e]
    congr 1
    exact Fin.ext (rp31Slots_getElem _ _ _)
  cases leg with
  | step3 t => exact key 0 (by omega) (by simp [slotFamily, RoundLeg.family])
  | step13 => exact key 0 (by omega) (by simp [slotFamily, RoundLeg.family])
  | step10 t =>
    have := t.isLt
    refine key (t + 1) (by omega) ?_
    simp only [slotFamily, RoundLeg.family]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  | step9 t =>
    have := t.isLt
    have t0 : (t : ℕ) ≠ 0 := by
      intro h0
      apply hs
      simp [RoundLeg.source, h0]
    refine key (ctx.σ + t) (by omega) ?_
    simp only [slotFamily, RoundLeg.family]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    congr 1
    simp

public theorem rp31_mem_roundFams (ctx : Section74Context n) (f : RoundRowFamily) :
    f ∈ roundFams31 ctx ↔
      ∃ p, ∃ h : p < (rp31Slots ctx.σ).length, slotFamily ctx.σ (rp31Slots ctx.σ)[p] = f := by
  have pos := ctx.sigmaPos
  unfold roundFams31
  simp only [mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨leg, hs, rfl⟩
    exact rp31Slots_cover ctx leg hs
  · rintro ⟨p, hp, rfl⟩
    rw [rp31Slots_length] at hp
    have e : (rp31Slots ctx.σ)[p]'(by rw [rp31Slots_length]; exact hp) = ⟨p, by omega⟩ :=
      Fin.ext (rp31Slots_getElem _ _ _)
    rw [e]
    by_cases h0 : p = 0
    · refine ⟨.step3 ⟨0, pos⟩, by simp [RoundLeg.source], ?_⟩
      simp [slotFamily, RoundLeg.family, h0]
    · by_cases h1 : p ≤ ctx.σ
      · refine ⟨.step10 ⟨p - 1, by omega⟩, by simp [RoundLeg.source], ?_⟩
        simp only [slotFamily, RoundLeg.family]
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        congr 1
        omega
      · refine ⟨.step9 ⟨p - ctx.σ, by omega⟩, ?_, ?_⟩
        · simp only [RoundLeg.source]
          rw [ite_eq_right (by omega)]
          simp
        · simp only [slotFamily, RoundLeg.family]
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]

public theorem rp31_sum_roundFams (ctx : Section74Context n) (G : RoundRowFamily → ℕ) :
    ∑ p ∈ range (rp31Slots ctx.σ).length,
        (if h : p < (rp31Slots ctx.σ).length then G (slotFamily ctx.σ (rp31Slots ctx.σ)[p]) else 0) =
      ∑ f ∈ roundFams31 ctx, G f := by
  refine Finset.sum_bij (fun p hp ↦ slotFamily ctx.σ ((rp31Slots ctx.σ)[p]'(mem_range.mp hp)))
    (fun p hp ↦ (rp31_mem_roundFams ctx _).mpr ⟨p, mem_range.mp hp, rfl⟩) ?_ ?_ ?_
  · intro a ha b hb e
    have := congrArg Fin.val (slotFamily_injective ctx.σ e)
    rwa [rp31Slots_getElem, rp31Slots_getElem] at this
  · intro f hf
    obtain ⟨p, hp, e⟩ := (rp31_mem_roundFams ctx f).mp hf
    exact ⟨p, mem_range.mpr hp, e⟩
  · intro p hp
    rw [dite_eq_left (mem_range.mp hp)]

public theorem rp31LoopCost_le (T : ℕ → ℕ) {cg : ℕ} (hcg : 367 ≤ cg) (ctx : Section74Context n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (slots : List (Fin (2 * ctx.σ + 1))) (p : ℕ) (hp : p < slots.length) :
    rp31LoopCost T ctx raw j slots p + 4 ≤
      repCharge31 T cg n (famZ31 ctx raw j (slotFamily ctx.σ slots[p]))
        (repQ31 ctx raw j (slotFamily ctx.σ slots[p])) := by
  unfold rp31LoopCost rp31Steps repCharge31
  rw [dite_eq_left hp]
  set Z := famZ31 ctx raw j (slotFamily ctx.σ slots[p])
  set q := repQ31 ctx raw j (slotFamily ctx.σ slots[p])
  have h1 : 367 ≤ cg * (lg31 n + 1) := le_trans hcg (Nat.le_mul_of_pos_right _ (by omega))
  calc Z * (T n + 188 * n + 203) + q * (2 * T n + 190 * n + 190) + 197 * n + 309 + 54 + 4
      ≤ 367 * ((Z + q + 1) * (T n + n + 1)) := by nlinarith
    _ ≤ cg * (lg31 n + 1) * ((Z + q + 1) * (T n + n + 1)) := Nat.mul_le_mul_right _ h1

public theorem rp31_famTable_tail (n : ℕ) :
    regionBase n .views + seg n ≤ repIdBase31 n 73 ∧
      repIdBase31 n 73 + 6 * 73 < 2 ^ wordWidth 96 n := by
  obtain ⟨-, -, i3, -, -, fit, vb⟩ := rp31_layout n (fi := 0) (by norm_num)
  obtain ⟨hI, -⟩ := rp31_bases n 73
  have s30 : segBase n 30 + seg n = segBase n 31 := by simp only [segBase]; ring
  omega

public theorem rp31Round_spec {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsCore74 bfs T)
    {ctx : Section74Context n} {L : StaticData74 n} {m : Mem (wordWidth 96 n)} {cg : ℕ}
    (hcg : 367 ≤ cg) (hn : 0 < n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (j : Fin ctx.rounds) (FT : ℕ)
    (ftLo : regionBase n .views + seg n ≤ FT)
    (ftFit : FT + 6 * (2 * ctx.σ) < 2 ^ wordWidth 96 n)
    (ftFree : ∀ a, FT ≤ a → a < FT + 6 * (2 * ctx.σ) → a < segBase n 30 ∨ repIdBase31 n 73 ≤ a)
    (hk : ctx.E - 4 * ctx.Δ + j < 2 ^ wordWidth 96 n)
    (st : Static74 m ctx L) (ready : BfsReady74 ctx.point m) (bits : View74TableBits ctx raw m)
    (tab : Rp31FamTable ctx j (rp31Slots ctx.σ) FT m) (c167 : Holds m 167 (2 * ctx.σ))
    (c168 : Holds m 168 FT) (c152 : Holds m 152 (ctx.E - 4 * ctx.Δ + j)) :
    MemSpec (rp31Loop bfs) m fun k m' ↦
      RepReady31 ctx raw j m' ∧ Static74 m' ctx L ∧ BfsReady74 ctx.point m' ∧
      View74TableBits ctx raw m' ∧ FrameOn (views31Writes n) m m' ∧
      k ≤ (∑ f ∈ roundFams31 ctx, repCharge31 T cg n (famZ31 ctx raw j f) (repQ31 ctx raw j f)) + 3 := by
  have sig := st.sigma_eq
  have hlen := rp31Slots_length ctx.σ
  refine MemSpec.mono (rp31Loop_spec hbfs hn raw j (rp31Slots ctx.σ) FT
    (rp31Slots_famIdx_lt (by omega)) (rp31Slots_nodup ctx.σ) ftLo (by rw [hlen]; exact ftFit)
    (by rw [hlen]; exact ftFree) hk st ready bits tab (by rw [hlen]; exact c167) c168 c152) ?_
  rintro k m' ⟨reps, st', ready', bits', -, fr, cost⟩
  refine ⟨rp31Loop_repReady (fun leg hs ↦ rp31Slots_cover ctx leg hs) reps, st', ready', bits',
    fr.mono (rp31LoopW_views n), ?_⟩
  rw [← rp31_sum_roundFams ctx (fun f ↦ repCharge31 T cg n (famZ31 ctx raw j f) (repQ31 ctx raw j f))]
  refine cost.trans (Nat.add_le_add_right (Finset.sum_le_sum fun p hp ↦ ?_) 3)
  rw [dite_eq_left (mem_range.mp hp)]
  exact rp31LoopCost_le T hcg ctx raw j _ p (mem_range.mp hp)

end RoundFams

end ImproveAudit

#print axioms ImproveAudit.rp31Reps_succ
#print axioms ImproveAudit.rp31_mem_reps
#print axioms ImproveAudit.rp31_mem_labs
#print axioms ImproveAudit.rp31_new_iff
#print axioms ImproveAudit.rp31Labs_succ_new
#print axioms ImproveAudit.rp31Labs_succ_old
#print axioms ImproveAudit.rp31Reps_length
#print axioms ImproveAudit.rp31Reps_length_le
#print axioms ImproveAudit.rp31M_succ_new
#print axioms ImproveAudit.rp31M_succ_old
#print axioms ImproveAudit.rp31_idx_succ_new
#print axioms ImproveAudit.rp31_idx_succ_old
#print axioms ImproveAudit.rp31M_le
#print axioms ImproveAudit.rp31M_pos_iff
#print axioms ImproveAudit.rp31_reps_inj
#print axioms ImproveAudit.rp31Reps_prefix
#print axioms ImproveAudit.rp31_idxOf_map
#print axioms ImproveAudit.rp31LabN_fin
#print axioms ImproveAudit.rp31Cls_lab
#print axioms ImproveAudit.rp31Cls_min
#print axioms ImproveAudit.rp31Cls_le
#print axioms ImproveAudit.rp31_new_cls
#print axioms ImproveAudit.rp31_cls_of_new
#print axioms ImproveAudit.rp31_mem_image_iff
#print axioms ImproveAudit.rp31_sort_eq
#print axioms ImproveAudit.rp31_idx_eq
#print axioms ImproveAudit.rp31_famRep_eq
#print axioms ImproveAudit.rp31_lab_iff
#print axioms ImproveAudit.rp31_rep_eq
#print axioms ImproveAudit.rp31_famZ
#print axioms ImproveAudit.rp31_repList_eq
#print axioms ImproveAudit.rp31_repQ_eq
#print axioms ImproveAudit.rp31_repId_eq
#print axioms ImproveAudit.rp31_idx_eq_M
#print axioms ImproveAudit.rp31Branch_spec
#print axioms ImproveAudit.rp31ScanBody_spec
#print axioms ImproveAudit.rp31Scan_spec
#print axioms ImproveAudit.rp31RowsSetup_spec
#print axioms ImproveAudit.rp31DescSetup_spec
#print axioms ImproveAudit.rp31FillSetup_spec
#print axioms ImproveAudit.rp31ScanSetup_spec
#print axioms ImproveAudit.rp31TableSetup_spec
#print axioms ImproveAudit.rp31_colBit
#print axioms ImproveAudit.Rp31Caller.frame
#print axioms ImproveAudit.rp31Program_spec
#print axioms ImproveAudit.rp31_bases
#print axioms ImproveAudit.rp31_layout
#print axioms ImproveAudit.rp31W_views
#print axioms ImproveAudit.rp31Steps_le
#print axioms ImproveAudit.rp31Family_spec
#print axioms ImproveAudit.rp31_repWords_frame
#print axioms ImproveAudit.rp31_blocks_not_W
#print axioms ImproveAudit.rp31LoopW_views
#print axioms ImproveAudit.rp31LoopBody_spec
#print axioms ImproveAudit.rp31Loop_spec
#print axioms ImproveAudit.rp31Loop_repReady
#print axioms ImproveAudit.rp31Slots_length
#print axioms ImproveAudit.rp31Slots_getElem
#print axioms ImproveAudit.rp31_famIdx_slot
#print axioms ImproveAudit.rp31Slots_famIdx_lt
#print axioms ImproveAudit.rp31Slots_nodup
#print axioms ImproveAudit.rp31Slots_cover
#print axioms ImproveAudit.rp31_mem_roundFams
#print axioms ImproveAudit.rp31_sum_roundFams
#print axioms ImproveAudit.rp31LoopCost_le
#print axioms ImproveAudit.rp31_famTable_tail
#print axioms ImproveAudit.rp31Round_spec
