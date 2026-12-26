module

public import BeyondImp037SmallPatternAudit
public import BeyondImp037PairRankAudit
public import Small74CrossAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp037SmallEval

open BaselineAudit UDG.Ram Finset BeyondImp037SmallPattern BeyondImp037PairRank
  BeyondImp037ConvMath

section Dict

@[expose] public def IsDict37 {α : Type*} (top q : ℕ) (key : ℕ → α) (lab : ℕ → ℕ) : Prop :=
  (∀ t t', t < top → t' < top → (lab t = lab t' ↔ key t = key t')) ∧
  (∀ t, t < top → lab t < q) ∧
  (∀ j, j < q → ∃ t, t < top ∧ lab t = j)

public theorem isDict37_of_pairs {α : Type*} {top : ℕ} {a b : ℕ → ℕ} {key : ℕ → α}
    (h : ∀ t t', t < top → t' < top → ((a t, b t) = (a t', b t') ↔ key t = key t')) :
    IsDict37 top (pairs37 a b top).card key (fun t ↦ rnk (pairs37 a b top) (a t, b t)) := by
  refine ⟨fun t t' ht ht' ↦ (pairRank37_inj ht ht').trans (h t t' ht ht'),
    fun t ht ↦ pairRank37_lt_q ht, fun j hj ↦ ?_⟩
  obtain ⟨p, hp, hpj⟩ := rnk_surj hj
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hp
  exact ⟨t, mem_range.mp ht, hpj⟩

private theorem card_image_congr_iff {ι α β : Type*} [DecidableEq ι] [DecidableEq α]
    [DecidableEq β] (s : Finset ι) (f : ι → α) (g : ι → β)
    (h : ∀ x ∈ s, ∀ y ∈ s, f x = f y ↔ g x = g y) : (s.image f).card = (s.image g).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ih' := ih fun x hx y hy ↦ h x (mem_insert_of_mem hx) y (mem_insert_of_mem hy)
    rw [image_insert, image_insert]
    have mem : f a ∈ s.image f ↔ g a ∈ s.image g := by
      simp only [mem_image]
      constructor
      · rintro ⟨x, hx, e⟩
        exact ⟨x, hx, (h x (mem_insert_of_mem hx) a (mem_insert_self a s)).mp e⟩
      · rintro ⟨x, hx, e⟩
        exact ⟨x, hx, (h x (mem_insert_of_mem hx) a (mem_insert_self a s)).mpr e⟩
    by_cases hf : f a ∈ s.image f
    · rw [insert_eq_of_mem hf, insert_eq_of_mem (mem.mp hf), ih']
    · rw [card_insert_of_notMem hf, card_insert_of_notMem (fun hg ↦ hf (mem.mpr hg)), ih']

public theorem IsDict37.card_eq {α : Type*} [DecidableEq α] {top q : ℕ} {key : ℕ → α}
    {lab : ℕ → ℕ} (d : IsDict37 top q key lab) : q = ((range top).image key).card := by
  obtain ⟨hiff, hlt, hsurj⟩ := d
  have e : (range top).image lab = range q := by
    ext j
    simp only [mem_image, mem_range]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact hlt t ht
    · intro hj
      obtain ⟨t, ht, e⟩ := hsurj j hj
      exact ⟨t, ht, e⟩
  rw [← card_range q, ← e]
  exact card_image_congr_iff _ _ _ fun x hx y hy ↦ hiff x y (mem_range.mp hx) (mem_range.mp hy)

end Dict

section Classes

variable {n : ℕ} (L : StaticData74 n) (G : SimpleGraph (Fin n)) (Δ : ℕ) (i0 : Fin L.B)

public theorem projKey_singleton_eq_iff (i : Fin L.B) (x y : Fin n) :
    projKey L G Δ i0 {i} x = projKey L G Δ i0 {i} y ↔
      L.classKey G Δ i0 i x = L.classKey G Δ i0 i y := by
  constructor
  · intro h
    have := congrFun h i
    simpa [projKey] using this
  · intro h
    funext j
    by_cases hj : j = i
    · subst hj; simp [projKey, h]
    · simp [projKey, hj]

public theorem isDict37_leaf {top : ℕ} (i : Fin L.B) (rep : ℕ → Fin n) :
    IsDict37 top (pairs37 (fun t ↦ L.classKey G Δ i0 i (rep t)) (fun _ ↦ 0) top).card
      (fun t ↦ projKey L G Δ i0 {i} (rep t))
      (fun t ↦ rnk (pairs37 (fun t ↦ L.classKey G Δ i0 i (rep t)) (fun _ ↦ 0) top)
        (L.classKey G Δ i0 i (rep t), 0)) :=
  isDict37_of_pairs fun t t' _ _ ↦ by
    rw [projKey_singleton_eq_iff]
    simp

public theorem isDict37_join {top q₁ q₂ : ℕ} {A₁ A₂ : Finset (Fin L.B)} {rep : ℕ → Fin n}
    {lab₁ lab₂ : ℕ → ℕ} (d₁ : IsDict37 top q₁ (fun t ↦ projKey L G Δ i0 A₁ (rep t)) lab₁)
    (d₂ : IsDict37 top q₂ (fun t ↦ projKey L G Δ i0 A₂ (rep t)) lab₂) :
    IsDict37 top (pairs37 lab₁ lab₂ top).card (fun t ↦ projKey L G Δ i0 (A₁ ∪ A₂) (rep t))
      (fun t ↦ rnk (pairs37 lab₁ lab₂ top) (lab₁ t, lab₂ t)) :=
  isDict37_of_pairs fun t t' ht ht' ↦ by
    rw [projKey_union_eq_iff, Prod.mk.injEq, d₁.1 t t' ht ht', d₂.1 t t' ht ht']

@[expose] public noncomputable def classTarget37 (s : Fin n) (top : ℕ) (rep : ℕ → Fin n)
    (A : Finset (Fin L.B)) (lab : ℕ → ℕ) (j : ℕ) : ℕ :=
  open Classical in
  if h : ∃ t, t < top ∧ lab t = j then bdMinKey L G Δ i0 s A (rep (Classical.choose h)) else 0

public theorem classTarget37_lab {s : Fin n} {top q : ℕ} {rep : ℕ → Fin n}
    {A : Finset (Fin L.B)} {lab : ℕ → ℕ} (d : IsDict37 top q (fun t ↦ projKey L G Δ i0 A (rep t)) lab)
    {t : ℕ} (ht : t < top) :
    classTarget37 L G Δ i0 s top rep A lab (lab t) = bdMinKey L G Δ i0 s A (rep t) := by
  have h : ∃ t', t' < top ∧ lab t' = lab t := ⟨t, ht, rfl⟩
  unfold classTarget37
  rw [dite_eq_left_of_eq_true (eq_true h)]
  obtain ⟨h1, h2⟩ := Classical.choose_spec h
  exact bdMinKey_congr L G Δ i0 s A ((d.1 _ t h1 ht).mp h2)

public theorem classTarget37_leaf {s : Fin n} {top q : ℕ} {rep : ℕ → Fin n} {i : Fin L.B}
    {lab zv : ℕ → ℕ} (d : IsDict37 top q (fun t ↦ projKey L G Δ i0 {i} (rep t)) lab)
    (hz : ∀ t, t < top → zv (lab t) = L.classKey G Δ i0 i (rep t)) {j : ℕ} (hj : j < q) :
    classTarget37 L G Δ i0 s top rep {i} lab j = G.dist (L.bdAt i) s + zv j := by
  obtain ⟨t, ht, rfl⟩ := d.2.2 j hj
  rw [classTarget37_lab L G Δ i0 d ht, hz t ht, bdMinKey_eq_classMin, classMin_singleton]
  simp [projKey]

public theorem classTarget37_join {s : Fin n} {top q q₁ q₂ : ℕ} {rep : ℕ → Fin n}
    {A₁ A₂ : Finset (Fin L.B)} (h₁ : A₁.Nonempty) (h₂ : A₂.Nonempty)
    {lab lab₁ lab₂ lf rg : ℕ → ℕ}
    (d : IsDict37 top q (fun t ↦ projKey L G Δ i0 (A₁ ∪ A₂) (rep t)) lab)
    (d₁ : IsDict37 top q₁ (fun t ↦ projKey L G Δ i0 A₁ (rep t)) lab₁)
    (d₂ : IsDict37 top q₂ (fun t ↦ projKey L G Δ i0 A₂ (rep t)) lab₂)
    (hl : ∀ t, t < top → lf (lab t) = lab₁ t) (hr : ∀ t, t < top → rg (lab t) = lab₂ t)
    {j : ℕ} (hj : j < q) :
    classTarget37 L G Δ i0 s top rep (A₁ ∪ A₂) lab j =
      min (classTarget37 L G Δ i0 s top rep A₁ lab₁ (lf j))
        (classTarget37 L G Δ i0 s top rep A₂ lab₂ (rg j)) := by
  obtain ⟨t, ht, rfl⟩ := d.2.2 j hj
  rw [classTarget37_lab L G Δ i0 d ht, hl t ht, hr t ht, classTarget37_lab L G Δ i0 d₁ ht,
    classTarget37_lab L G Δ i0 d₂ ht, bdMinKey_union L G Δ i0 s h₁ h₂]

end Classes

@[expose] public def leafFillBody37 (E : ℕ) : Stmt :=
  .seq (derefWordCell (E + 1) 0 (E + 8))
  (.seq (bumpCell (E + 9) (E + 4) (E + 8) 1)
  (.seq (derefWordCell (E + 9) 0 (E + 9))
  (.seq (bumpCell (E + 10) (E + 5) (E + 8) 1)
  (.seq (derefWordCell (E + 10) 0 (E + 10))
  (.seq (bumpCell (E + 9) (E + 9) (E + 6) 1)
  (.seq (subCells (E + 9) (E + 9) (E + 10))
  (.seq (storeWordDeref (E + 9) (E + 2) 0)
  (.seq (storeWordDeref (E + 7) (E + 3) 0)
  (.seq (addConstCell (E + 1) (E + 1) 1)
  (.seq (addConstCell (E + 2) (E + 2) 1)
  (.seq (addConstCell (E + 3) (E + 3) 1) (subConstCell E E 1))))))))))))

@[expose] public def leafFill37 (E : ℕ) : Stmt := whileCell E (leafFillBody37 E)

public theorem leafFill37_spec {w E top RP RI R0 A B D2 nr : ℕ} {rp ri r0 : ℕ → ℕ} {m : Mem w}
    (ctrlRP : E + 11 ≤ RP) (hRP : RP + top ≤ A) (ctrlRI : E + 11 ≤ RI) (hRI : RI + nr ≤ A)
    (ctrlR0 : E + 11 ≤ R0) (hR0 : R0 + nr ≤ A) (hAB : A + top ≤ B) (fits : B + top < 2 ^ w)
    (rpLt : ∀ t, t < top → rp t < nr)
    (zle : ∀ t, t < top → r0 (rp t) ≤ ri (rp t) + D2)
    (r0Lt : ∀ t, t < top → r0 (rp t) < 2 ^ w)
    (cnt : Holds m E top) (c1 : Holds m (E + 1) RP) (c2 : Holds m (E + 2) A)
    (c3 : Holds m (E + 3) B) (c4 : Holds m (E + 4) RI) (c5 : Holds m (E + 5) R0)
    (c6 : Holds m (E + 6) D2) (c7 : Holds m (E + 7) 0)
    (rpC : ∀ t, t < top → Holds m (RP + t) (rp t))
    (riC : ∀ x, x < nr → Holds m (RI + x) (ri x))
    (r0C : ∀ x, x < nr → Holds m (R0 + x) (r0 x)) :
    MemSpec (leafFill37 E) m fun c m' ↦
      (∀ t, t < top → Holds m' (A + t) (ri (rp t) + D2 - r0 (rp t)) ∧ Holds m' (B + t) 0) ∧
      FrameOn (fun x ↦ (E ≤ x ∧ x < E + 11) ∨ (A ≤ x ∧ x < A + top) ∨ (B ≤ x ∧ x < B + top))
        m m' ∧
      c ≤ 94 * top + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 90)
    (fun i m' ↦ i ≤ top ∧ Holds m' E i ∧ Holds m' (E + 1) (RP + (top - i)) ∧
      Holds m' (E + 2) (A + (top - i)) ∧ Holds m' (E + 3) (B + (top - i)) ∧
      Holds m' (E + 4) RI ∧ Holds m' (E + 5) R0 ∧ Holds m' (E + 6) D2 ∧ Holds m' (E + 7) 0 ∧
      (∀ t, t < top - i →
        Holds m' (A + t) (ri (rp t) + D2 - r0 (rp t)) ∧ Holds m' (B + t) 0) ∧
      FrameOn (fun x ↦ (E ≤ x ∧ x < E + 11) ∨ (A ≤ x ∧ x < A + top) ∨ (B ≤ x ∧ x < B + top))
        m m')
    (by omega) ?_ ?_ (N := top) ?_) ?_
  · rintro i m' ⟨hle, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hle, hcnt, h1, h2, h3, h4, h5, h6, h7, done, f⟩
    have hd : top - (i + 1) < top := by omega
    have xlt := rpLt _ hd
    have zl := zle _ hd
    have vl := r0Lt _ hd
    have rP : Holds m₁ (RP + (top - (i + 1)) + 0) (rp (top - (i + 1))) := by
      rw [Nat.add_zero, Holds, f.read (by omega) (by omega)]; exact rpC _ hd
    have rI : Holds m₁ (RI + rp (top - (i + 1))) (ri (rp (top - (i + 1)))) := by
      rw [Holds, f.read (by omega) (by omega)]; exact riC _ xlt
    have rO : Holds m₁ (R0 + rp (top - (i + 1))) (r0 (rp (top - (i + 1)))) := by
      rw [Holds, f.read (by omega) (by omega)]; exact r0C _ xlt
    unfold leafFillBody37
    mstep derefWordCell_spec (p := RP + (top - (i + 1))) h1 rP
    mstep bumpCell_spec (mult := 1) (a := RI) (b := rp (top - (i + 1))) (by vr_read h4)
      (by cell_read)
    mstep derefWordCell_spec (p := RI + 1 * rp (top - (i + 1))) (by cell_read) (by vr_read rI)
    mstep bumpCell_spec (mult := 1) (a := R0) (b := rp (top - (i + 1))) (by vr_read h5)
      (by cell_read)
    mstep derefWordCell_spec (p := R0 + 1 * rp (top - (i + 1))) (by cell_read) (by vr_read rO)
    mstep bumpCell_spec (mult := 1) (a := ri (rp (top - (i + 1)))) (b := D2) (by cell_read)
      (by vr_read h6)
    mstep subCells_spec (a := ri (rp (top - (i + 1))) + 1 * D2) (b := r0 (rp (top - (i + 1))))
      (by cell_read) (by cell_read)
    mstep storeWordDeref_spec (p := A + (top - (i + 1))) (by cell_read) (by vr_read h2)
    mstep storeWordDeref_spec (p := B + (top - (i + 1))) (by vr_read h7) (by vr_read h3)
    mstep addConstCell_spec (by vr_read h1)
    mstep addConstCell_spec (by vr_read h2)
    mstep addConstCell_spec (by vr_read h3)
    mlast subConstCell_spec (by vr_read hcnt)
    refine ⟨⟨by omega, by vr_val, by vr_val, by vr_val, by vr_val, by vr_read h4, by vr_read h5,
      by vr_read h6, by vr_read h7, fun t ht ↦ ?_, f.trans (by vr_frame)⟩, by omega⟩
    by_cases htd : t = top - (i + 1)
    · subst htd
      exact ⟨by vr_val, by vr_val⟩
    · obtain ⟨d1, d2⟩ := done t (by omega)
      exact ⟨by vr_read d1, by vr_read d2⟩
  · exact ⟨le_rfl, cnt, by simpa using c1, by simpa using c2, by simpa using c3, c4, c5, c6, c7,
      fun t ht ↦ by omega, FrameOn.refl _ _⟩
  · rintro c m' ⟨⟨-, -, -, -, -, -, -, -, -, done, f⟩, hc⟩
    exact ⟨fun t ht ↦ done t (by omega), f, by omega⟩

@[expose] public def joinFillBody37 (E : ℕ) : Stmt :=
  .seq (derefWordCell (E + 1) 0 (E + 8))
  (.seq (storeWordDeref (E + 8) (E + 3) 0)
  (.seq (derefWordCell (E + 2) 0 (E + 8))
  (.seq (storeWordDeref (E + 8) (E + 4) 0)
  (.seq (addConstCell (E + 1) (E + 1) 1)
  (.seq (addConstCell (E + 2) (E + 2) 1)
  (.seq (addConstCell (E + 3) (E + 3) 1)
  (.seq (addConstCell (E + 4) (E + 4) 1) (subConstCell E E 1))))))))

@[expose] public def joinFill37 (E : ℕ) : Stmt := whileCell E (joinFillBody37 E)

public theorem joinFill37_spec {w E top J1 J2 A B : ℕ} {l1 l2 : ℕ → ℕ} {m : Mem w}
    (ctrl1 : E + 9 ≤ J1) (h1 : J1 + top ≤ A) (ctrl2 : E + 9 ≤ J2) (h2 : J2 + top ≤ A)
    (hAB : A + top ≤ B) (fits : B + top < 2 ^ w)
    (cnt : Holds m E top) (c1 : Holds m (E + 1) J1) (c2 : Holds m (E + 2) J2)
    (c3 : Holds m (E + 3) A) (c4 : Holds m (E + 4) B)
    (l1C : ∀ t, t < top → Holds m (J1 + t) (l1 t)) (l2C : ∀ t, t < top → Holds m (J2 + t) (l2 t)) :
    MemSpec (joinFill37 E) m fun c m' ↦
      (∀ t, t < top → Holds m' (A + t) (l1 t) ∧ Holds m' (B + t) (l2 t)) ∧
      FrameOn (fun x ↦ (E ≤ x ∧ x < E + 9) ∨ (A ≤ x ∧ x < A + top) ∨ (B ≤ x ∧ x < B + top))
        m m' ∧
      c ≤ 62 * top + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 58)
    (fun i m' ↦ i ≤ top ∧ Holds m' E i ∧ Holds m' (E + 1) (J1 + (top - i)) ∧
      Holds m' (E + 2) (J2 + (top - i)) ∧ Holds m' (E + 3) (A + (top - i)) ∧
      Holds m' (E + 4) (B + (top - i)) ∧
      (∀ t, t < top - i → Holds m' (A + t) (l1 t) ∧ Holds m' (B + t) (l2 t)) ∧
      FrameOn (fun x ↦ (E ≤ x ∧ x < E + 9) ∨ (A ≤ x ∧ x < A + top) ∨ (B ≤ x ∧ x < B + top))
        m m')
    (by omega) ?_ ?_ (N := top) ?_) ?_
  · rintro i m' ⟨hle, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hle, hcnt, k1, k2, k3, k4, done, f⟩
    have hd : top - (i + 1) < top := by omega
    have r1 : Holds m₁ (J1 + (top - (i + 1)) + 0) (l1 (top - (i + 1))) := by
      rw [Nat.add_zero, Holds, f.read (by omega) (by omega)]; exact l1C _ hd
    have r2 : Holds m₁ (J2 + (top - (i + 1))) (l2 (top - (i + 1))) := by
      rw [Holds, f.read (by omega) (by omega)]; exact l2C _ hd
    unfold joinFillBody37
    mstep derefWordCell_spec (p := J1 + (top - (i + 1))) k1 r1
    mstep storeWordDeref_spec (p := A + (top - (i + 1))) (by cell_read) (by vr_read k3)
    mstep derefWordCell_spec (p := J2 + (top - (i + 1))) (by vr_read k2) (by vr_read r2)
    mstep storeWordDeref_spec (p := B + (top - (i + 1))) (by cell_read) (by vr_read k4)
    mstep addConstCell_spec (by vr_read k1)
    mstep addConstCell_spec (by vr_read k2)
    mstep addConstCell_spec (by vr_read k3)
    mstep addConstCell_spec (by vr_read k4)
    mlast subConstCell_spec (by vr_read hcnt)
    refine ⟨⟨by omega, by vr_val, by vr_val, by vr_val, by vr_val, by vr_val, fun t ht ↦ ?_,
      f.trans (by vr_frame)⟩, by omega⟩
    by_cases htd : t = top - (i + 1)
    · subst htd
      exact ⟨by vr_val, by vr_val⟩
    · obtain ⟨d1, d2⟩ := done t (by omega)
      exact ⟨by vr_read d1, by vr_read d2⟩
  · exact ⟨le_rfl, cnt, by simpa using c1, by simpa using c2, by simpa using c3, by simpa using c4,
      fun t ht ↦ by omega, FrameOn.refl _ _⟩
  · rintro c m' ⟨⟨-, -, -, -, -, -, done, f⟩, hc⟩
    exact ⟨fun t ht ↦ done t (by omega), f, by omega⟩

public structure PrBlock37 {w : ℕ} (m : Mem w) (C k U R A B ra rb Jb out Lb Rb : ℕ) : Prop where
  kCell : Holds m C k
  UCell : Holds m (C + 1) U
  ACell : Holds m (C + 2) A
  BCell : Holds m (C + 3) B
  RCell : Holds m (C + 4) R
  raCell : Holds m (C + 5) ra
  rbCell : Holds m (C + 6) rb
  outCell : Holds m (C + 7) out
  JbCell : Holds m (C + 14) Jb
  LbCell : Holds m (C + 15) Lb
  RbCell : Holds m (C + 16) Rb

public structure PrLay37 (w C k U R A B ra rb Jb out Lb Rb : ℕ) : Prop where
  kPos : 0 < k
  ctrl : C + 36 ≤ A
  hAB : A + k ≤ B
  hBr : B + k + 1 ≤ ra
  bufs : ra + k + 3 ≤ rb
  hrJ : rb + k + 2 ≤ Jb
  hJo : Jb + k ≤ out
  hoL : out + 3 * k ≤ Lb
  hLR : Lb + k ≤ Rb
  fits : Rb + k < 2 ^ w
  digits : R ≤ w
  room : U * U * k ≤ 2 ^ R

public theorem PrBlock37.of_frame {w C k U R A B ra rb Jb out Lb Rb : ℕ} {m m' : Mem w}
    {W : ℕ → Prop} (blk : PrBlock37 m C k U R A B ra rb Jb out Lb Rb)
    (lay : PrLay37 w C k U R A B ra rb Jb out Lb Rb) (f : FrameOn W m m')
    (hW : ∀ x, C ≤ x → x < C + 17 → ¬ W x) : PrBlock37 m' C k U R A B ra rb Jb out Lb Rb := by
  have := lay.fits; have := lay.ctrl; have := lay.hAB; have := lay.hBr; have := lay.bufs
  have := lay.hrJ; have := lay.hJo; have := lay.hoL; have := lay.hLR
  have rd : ∀ x, C ≤ x → x < C + 17 → m' (BitVec.ofNat w x) = m (BitVec.ofNat w x) :=
    fun x h1 h2 ↦ f.read (by omega) (hW x h1 h2)
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c14, c15, c16⟩ := blk
  exact ⟨by rw [Holds, rd _ (by omega) (by omega)]; exact c0,
    by rw [Holds, rd _ (by omega) (by omega)]; exact c1,
    by rw [Holds, rd _ (by omega) (by omega)]; exact c2,
    by rw [Holds, rd _ (by omega) (by omega)]; exact c3,
    by rw [Holds, rd _ (by omega) (by omega)]; exact c4,
    by rw [Holds, rd _ (by omega) (by omega)]; exact c5,
    by rw [Holds, rd _ (by omega) (by omega)]; exact c6,
    by rw [Holds, rd _ (by omega) (by omega)]; exact c7,
    by rw [Holds, rd _ (by omega) (by omega)]; exact c14,
    by rw [Holds, rd _ (by omega) (by omega)]; exact c15,
    by rw [Holds, rd _ (by omega) (by omega)]; exact c16⟩

public theorem frame_fill_rank37 {w E e C k ra A B Rb : ℕ} {m m₁ m₂ : Mem w}
    (hra : A ≤ ra - 1) (hAB : A + k ≤ B) (hBR : B + k ≤ Rb + k)
    (f₁ : FrameOn (fun x ↦ (E ≤ x ∧ x < E + e) ∨ (A ≤ x ∧ x < A + k) ∨ (B ≤ x ∧ x < B + k))
      m m₁)
    (s₁ : Same 0 (C + 8) m₁ m₂) (k₂ : Keeps (C + 36) (ra - 1) (Rb + k) m₁ m₂) :
    FrameOn (fun x ↦ (E ≤ x ∧ x < E + e) ∨ (C + 8 ≤ x ∧ x < C + 36) ∨ (A ≤ x ∧ x < Rb + k))
      m m₂ := by
  intro x hx hW
  have e₂ : m₂ (BitVec.ofNat w x) = m₁ (BitVec.ofNat w x) := by
    by_cases h : x < C + 8
    · exact s₁.read hx (by omega) h
    · exact k₂.read hx (by omega) (by omega)
  rw [e₂]
  exact f₁.read hx (by omega)

public theorem dense_inverse37 {α : Type*} {w top q Lb : ℕ} {key : ℕ → α} {lab g : ℕ → ℕ}
    {m : Mem w} (d : IsDict37 top q key lab)
    (hg : ∀ t t', t < top → t' < top → lab t = lab t' → g t = g t')
    (hC : ∀ t, t < top → Holds m (Lb + lab t) (g t)) :
    ∃ lf : ℕ → ℕ, (∀ j, j < q → Holds m (Lb + j) (lf j)) ∧ ∀ t, t < top → lf (lab t) = g t := by
  classical
  refine ⟨fun j ↦ if h : ∃ t, t < top ∧ lab t = j then g (Classical.choose h) else 0,
    fun j hj ↦ ?_, fun t ht ↦ ?_⟩
  · have h : ∃ t, t < top ∧ lab t = j := d.2.2 j hj
    obtain ⟨h1, h2⟩ := Classical.choose_spec h
    simp only [dite_eq_left_of_eq_true (eq_true h)]
    have := hC _ h1
    rw [h2] at this
    exact this
  · have h : ∃ t', t' < top ∧ lab t' = lab t := ⟨t, ht, rfl⟩
    obtain ⟨h1, h2⟩ := Classical.choose_spec h
    simp only [dite_eq_left_of_eq_true (eq_true h)]
    exact hg _ _ h1 ht h2

@[expose] public def project37_leaf (E C : ℕ) : Stmt := .seq (leafFill37 E) (pairRank37 C)

@[expose] public def project37_join (E C : ℕ) : Stmt := .seq (joinFill37 E) (pairRank37 C)

@[expose] public def rowFn37 {n : ℕ} (f : Fin n → ℕ) (x : ℕ) : ℕ :=
  if h : x < n then f ⟨x, h⟩ else 0

public theorem rowFn37_fin {n : ℕ} (f : Fin n → ℕ) (x : Fin n) : rowFn37 f x = f x := by
  simp [rowFn37]

public theorem project37_leaf_spec {n : ℕ} (L : StaticData74 n) (G : SimpleGraph (Fin n))
    (Δ : ℕ) (i0 i : Fin L.B) {rep : ℕ → Fin n}
    {w E C top U R A B ra rb Jb out Lb Rb RP RI R0 : ℕ} {m : Mem w}
    (blk : PrBlock37 m C top U R A B ra rb Jb out Lb Rb)
    (lay : PrLay37 w C top U R A B ra rb Jb out Lb Rb) (hEC : E + 11 ≤ C)
    (ctrlRP : E + 11 ≤ RP) (hRP : RP + top ≤ A) (ctrlRI : E + 11 ≤ RI) (hRI : RI + n ≤ A)
    (ctrlR0 : E + 11 ≤ R0) (hR0 : R0 + n ≤ A)
    (zle : ∀ t, t < top → G.dist (L.bdAt i0) (rep t) ≤ G.dist (L.bdAt i) (rep t) + 2 * Δ)
    (r0Lt : ∀ t, t < top → G.dist (L.bdAt i0) (rep t) < 2 ^ w)
    (zU : ∀ t, t < top → L.classKey G Δ i0 i (rep t) < U)
    (cnt : Holds m E top) (c1 : Holds m (E + 1) RP) (c2 : Holds m (E + 2) A)
    (c3 : Holds m (E + 3) B) (c4 : Holds m (E + 4) RI) (c5 : Holds m (E + 5) R0)
    (c6 : Holds m (E + 6) (2 * Δ)) (c7 : Holds m (E + 7) 0)
    (rpC : ∀ t, t < top → Holds m (RP + t) (rep t : ℕ))
    (riC : ∀ x : Fin n, Holds m (RI + x) (G.dist (L.bdAt i) x))
    (r0C : ∀ x : Fin n, Holds m (R0 + x) (G.dist (L.bdAt i0) x)) :
    MemSpec (project37_leaf E C) m fun c m' ↦
      ∃ q : ℕ, ∃ lab : ℕ → ℕ,
        IsDict37 top q (fun t ↦ projKey L G Δ i0 {i} (rep t)) lab ∧
        (∀ t, t < top → Holds m' (Jb + t) (lab t)) ∧ Holds m' (C + 17) q ∧
        (∀ t, t < top → Holds m' (Lb + lab t) (L.classKey G Δ i0 i (rep t)) ∧
          Holds m' (Rb + lab t) 0) ∧
        FrameOn (fun x ↦ (E ≤ x ∧ x < E + 11) ∨ (C + 8 ≤ x ∧ x < C + 36) ∨
          (A ≤ x ∧ x < Rb + top)) m m' ∧
        c ≤ (20 * top + 23) * R + 434 * top + 151 := by
  have := lay.kPos; have := lay.ctrl; have := lay.hAB; have := lay.hBr; have := lay.bufs
  have := lay.hrJ; have := lay.hJo; have := lay.hoL; have := lay.hLR; have := lay.fits
  unfold project37_leaf
  refine MemSpec.bind (leafFill37_spec (rp := fun t ↦ (rep t : ℕ))
    (ri := rowFn37 fun x ↦ G.dist (L.bdAt i) x) (r0 := rowFn37 fun x ↦ G.dist (L.bdAt i0) x)
    (nr := n) ctrlRP hRP ctrlRI hRI ctrlR0 hR0 lay.hAB (by omega) (fun t _ ↦ (rep t).2)
    (fun t ht ↦ by simp only [rowFn37_fin]; exact zle t ht)
    (fun t ht ↦ by simp only [rowFn37_fin]; exact r0Lt t ht) cnt c1 c2 c3 c4 c5 c6 c7 rpC
    (fun x hx ↦ by
      have e : rowFn37 (fun x ↦ G.dist (L.bdAt i) x) x = G.dist (L.bdAt i) ⟨x, hx⟩ := by
        simp [rowFn37, hx]
      rw [e]; exact riC ⟨x, hx⟩)
    (fun x hx ↦ by
      have e : rowFn37 (fun x ↦ G.dist (L.bdAt i0) x) x = G.dist (L.bdAt i0) ⟨x, hx⟩ := by
        simp [rowFn37, hx]
      rw [e]; exact r0C ⟨x, hx⟩)) ?_
  rintro c₁ m₁ ⟨fill, f₁, hc₁⟩
  have blk₁ := blk.of_frame lay f₁ (fun x h1 h2 ↦ by omega)
  refine MemSpec.mono (pairRank37_spec (a := fun t ↦ L.classKey G Δ i0 i (rep t))
    (b := fun _ ↦ 0) lay.kPos lay.ctrl lay.hAB lay.hBr lay.bufs lay.hrJ lay.hJo lay.hoL lay.hLR
    lay.fits lay.digits zU (fun t ht ↦ lt_of_le_of_lt (Nat.zero_le _) (zU t ht)) lay.room
    blk₁.kCell blk₁.UCell blk₁.ACell blk₁.BCell blk₁.RCell blk₁.raCell blk₁.rbCell blk₁.outCell
    blk₁.JbCell blk₁.LbCell blk₁.RbCell
    (fun t ht ↦ by
      have h := (fill t ht).1
      rw [rowFn37_fin, rowFn37_fin] at h
      exact h)
    (fun t ht ↦ (fill t ht).2)) ?_
  rintro c₂ m₂ ⟨hJ, hq, hinv, s₁, -, k₂, hc₂⟩
  refine ⟨_, _, isDict37_leaf L G Δ i0 i rep, hJ, hq, fun t ht ↦ hinv t ht,
    frame_fill_rank37 (by omega) lay.hAB (by omega) f₁ s₁ k₂, ?_⟩
  clear * - hc₁ hc₂
  generalize (20 * top + 23) * R = X at hc₂ ⊢
  omega

public theorem project37_join_spec {n : ℕ} (L : StaticData74 n) (G : SimpleGraph (Fin n))
    (Δ : ℕ) (i0 : Fin L.B) {A₁ A₂ : Finset (Fin L.B)} {rep : ℕ → Fin n} {q₁ q₂ : ℕ}
    {lab₁ lab₂ : ℕ → ℕ} {w E C top U R A B ra rb Jb out Lb Rb J1 J2 : ℕ} {m : Mem w}
    (d₁ : IsDict37 top q₁ (fun t ↦ projKey L G Δ i0 A₁ (rep t)) lab₁)
    (d₂ : IsDict37 top q₂ (fun t ↦ projKey L G Δ i0 A₂ (rep t)) lab₂)
    (hq₁ : q₁ ≤ U) (hq₂ : q₂ ≤ U)
    (blk : PrBlock37 m C top U R A B ra rb Jb out Lb Rb)
    (lay : PrLay37 w C top U R A B ra rb Jb out Lb Rb) (hEC : E + 9 ≤ C)
    (ctrl1 : E + 9 ≤ J1) (h1 : J1 + top ≤ A) (ctrl2 : E + 9 ≤ J2) (h2 : J2 + top ≤ A)
    (cnt : Holds m E top) (c1 : Holds m (E + 1) J1) (c2 : Holds m (E + 2) J2)
    (c3 : Holds m (E + 3) A) (c4 : Holds m (E + 4) B)
    (l1C : ∀ t, t < top → Holds m (J1 + t) (lab₁ t))
    (l2C : ∀ t, t < top → Holds m (J2 + t) (lab₂ t)) :
    MemSpec (project37_join E C) m fun c m' ↦
      ∃ q : ℕ, ∃ lab : ℕ → ℕ,
        IsDict37 top q (fun t ↦ projKey L G Δ i0 (A₁ ∪ A₂) (rep t)) lab ∧
        (∀ t, t < top → Holds m' (Jb + t) (lab t)) ∧ Holds m' (C + 17) q ∧
        (∀ t, t < top → Holds m' (Lb + lab t) (lab₁ t) ∧ Holds m' (Rb + lab t) (lab₂ t)) ∧
        FrameOn (fun x ↦ (E ≤ x ∧ x < E + 9) ∨ (C + 8 ≤ x ∧ x < C + 36) ∨
          (A ≤ x ∧ x < Rb + top)) m m' ∧
        c ≤ (20 * top + 23) * R + 402 * top + 151 := by
  have := lay.kPos; have := lay.ctrl; have := lay.hAB; have := lay.hBr; have := lay.bufs
  have := lay.hrJ; have := lay.hJo; have := lay.hoL; have := lay.hLR; have := lay.fits
  unfold project37_join
  refine MemSpec.bind (joinFill37_spec ctrl1 h1 ctrl2 h2 lay.hAB (by omega) cnt c1 c2 c3 c4 l1C
    l2C) ?_
  rintro c₁ m₁ ⟨fill, f₁, hc₁⟩
  have blk₁ := blk.of_frame lay f₁ (fun x h1 h2 ↦ by omega)
  refine MemSpec.mono (pairRank37_spec (a := lab₁) (b := lab₂) lay.kPos lay.ctrl lay.hAB lay.hBr
    lay.bufs lay.hrJ lay.hJo lay.hoL lay.hLR lay.fits lay.digits
    (fun t ht ↦ lt_of_lt_of_le (d₁.2.1 t ht) hq₁) (fun t ht ↦ lt_of_lt_of_le (d₂.2.1 t ht) hq₂)
    lay.room blk₁.kCell blk₁.UCell blk₁.ACell blk₁.BCell blk₁.RCell blk₁.raCell blk₁.rbCell
    blk₁.outCell blk₁.JbCell blk₁.LbCell blk₁.RbCell (fun t ht ↦ (fill t ht).1)
    (fun t ht ↦ (fill t ht).2)) ?_
  rintro c₂ m₂ ⟨hJ, hq, hinv, s₁, -, k₂, hc₂⟩
  refine ⟨_, _, isDict37_join L G Δ i0 d₁ d₂, hJ, hq, fun t ht ↦ hinv t ht,
    frame_fill_rank37 (by omega) lay.hAB (by omega) f₁ s₁ k₂, ?_⟩
  clear * - hc₁ hc₂
  generalize (20 * top + 23) * R = X at hc₂ ⊢
  omega

public theorem project37_leaf_dense {n : ℕ} (L : StaticData74 n) (G : SimpleGraph (Fin n))
    (Δ : ℕ) (i0 i : Fin L.B) {rep : ℕ → Fin n} {w top q Lb : ℕ} {lab : ℕ → ℕ} {m : Mem w}
    (d : IsDict37 top q (fun t ↦ projKey L G Δ i0 {i} (rep t)) lab)
    (hinv : ∀ t, t < top → Holds m (Lb + lab t) (L.classKey G Δ i0 i (rep t))) :
    ∃ zv : ℕ → ℕ, (∀ j, j < q → Holds m (Lb + j) (zv j)) ∧
      ∀ t, t < top → zv (lab t) = L.classKey G Δ i0 i (rep t) :=
  dense_inverse37 d (fun t t' ht ht' e ↦
    (projKey_singleton_eq_iff L G Δ i0 i _ _).mp ((d.1 t t' ht ht').mp e)) hinv

public theorem project37_join_dense {n : ℕ} (L : StaticData74 n) (G : SimpleGraph (Fin n))
    (Δ : ℕ) (i0 : Fin L.B) {A₁ A₂ : Finset (Fin L.B)} {rep : ℕ → Fin n} {q₁ q₂ : ℕ}
    {lab₁ lab₂ : ℕ → ℕ} {w top q Lb Rb : ℕ} {lab : ℕ → ℕ} {m : Mem w}
    (d₁ : IsDict37 top q₁ (fun t ↦ projKey L G Δ i0 A₁ (rep t)) lab₁)
    (d₂ : IsDict37 top q₂ (fun t ↦ projKey L G Δ i0 A₂ (rep t)) lab₂)
    (d : IsDict37 top q (fun t ↦ projKey L G Δ i0 (A₁ ∪ A₂) (rep t)) lab)
    (hinv : ∀ t, t < top → Holds m (Lb + lab t) (lab₁ t) ∧ Holds m (Rb + lab t) (lab₂ t)) :
    ∃ lf rg : ℕ → ℕ, (∀ j, j < q → Holds m (Lb + j) (lf j) ∧ Holds m (Rb + j) (rg j)) ∧
      ∀ t, t < top → lf (lab t) = lab₁ t ∧ rg (lab t) = lab₂ t := by
  have split : ∀ t t', t < top → t' < top → lab t = lab t' →
      lab₁ t = lab₁ t' ∧ lab₂ t = lab₂ t' := fun t t' ht ht' e ↦ by
    have := (projKey_union_eq_iff L G Δ i0 A₁ A₂ _ _).mp ((d.1 t t' ht ht').mp e)
    exact ⟨(d₁.1 t t' ht ht').mpr this.1, (d₂.1 t t' ht ht').mpr this.2⟩
  obtain ⟨lf, hl, el⟩ := dense_inverse37 d (fun t t' ht ht' e ↦ (split t t' ht ht' e).1)
    fun t ht ↦ (hinv t ht).1
  obtain ⟨rg, hr, er⟩ := dense_inverse37 d (fun t t' ht ht' e ↦ (split t t' ht ht' e).2)
    fun t ht ↦ (hinv t ht).2
  exact ⟨lf, rg, fun j hj ↦ ⟨hl j hj, hr j hj⟩, fun t ht ↦ ⟨el t ht, er t ht⟩⟩

@[expose] public def evLeafBody37 (E : ℕ) : Stmt :=
  .seq (derefWordCell (E + 6) 0 (E + 12))
  (.seq (bumpCell (E + 12) (E + 11) (E + 12) 1)
  (.seq (storeWordDeref (E + 12) (E + 5) 0)
  (.seq (addConstCell (E + 6) (E + 6) 1)
  (.seq (addConstCell (E + 5) (E + 5) 1) (subConstCell (E + 10) (E + 10) 1)))))

@[expose] public def evLeafLoop37 (E : ℕ) : Stmt := whileCell (E + 10) (evLeafBody37 E)

@[expose] public def evIntBody37 (E : ℕ) : Stmt :=
  .seq (derefWordCell (E + 6) 0 (E + 12))
  (.seq (bumpCell (E + 12) (E + 8) (E + 12) 1)
  (.seq (derefWordCell (E + 12) 0 (E + 12))
  (.seq (derefWordCell (E + 7) 0 (E + 13))
  (.seq (bumpCell (E + 13) (E + 9) (E + 13) 1)
  (.seq (derefWordCell (E + 13) 0 (E + 13))
  (.seq (wordOpCell .lt (E + 14) (E + 13) (E + 12))
  (.seq (ccSel (E + 14) (E + 13) (E + 12))
  (.seq (storeWordDeref (E + 12) (E + 5) 0)
  (.seq (addConstCell (E + 6) (E + 6) 1)
  (.seq (addConstCell (E + 7) (E + 7) 1)
  (.seq (addConstCell (E + 5) (E + 5) 1) (subConstCell (E + 10) (E + 10) 1))))))))))))

@[expose] public def evIntLoop37 (E : ℕ) : Stmt := whileCell (E + 10) (evIntBody37 E)

public theorem evLeafLoop37_spec {w E q za vb0 d : ℕ} {z : ℕ → ℕ} {m : Mem w}
    (ctrl : E + 16 ≤ za) (hz : za + q ≤ vb0) (fits : vb0 + q < 2 ^ w)
    (cnt : Holds m (E + 10) q) (pz : Holds m (E + 6) za) (pv : Holds m (E + 5) vb0)
    (dC : Holds m (E + 11) d) (zC : ∀ j, j < q → Holds m (za + j) (z j)) :
    MemSpec (evLeafLoop37 E) m fun c m' ↦
      (∀ j, j < q → Holds m' (vb0 + j) (d + z j)) ∧
      FrameOn (fun x ↦ (E + 5 ≤ x ∧ x < E + 7) ∨ x = E + 10 ∨ x = E + 12 ∨
        (vb0 ≤ x ∧ x < vb0 + q)) m m' ∧
      c ≤ 44 * q + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 40)
    (fun i m' ↦ i ≤ q ∧ Holds m' (E + 10) i ∧ Holds m' (E + 6) (za + (q - i)) ∧
      Holds m' (E + 5) (vb0 + (q - i)) ∧ Holds m' (E + 11) d ∧
      (∀ j, j < q - i → Holds m' (vb0 + j) (d + z j)) ∧
      FrameOn (fun x ↦ (E + 5 ≤ x ∧ x < E + 7) ∨ x = E + 10 ∨ x = E + 12 ∨
        (vb0 ≤ x ∧ x < vb0 + q)) m m')
    (by omega) ?_ ?_ (N := q) ?_) ?_
  · rintro i m' ⟨hle, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hle, hcnt, h6, h5, h11, done, f⟩
    have hj : q - (i + 1) < q := by omega
    have rz : Holds m₁ (za + (q - (i + 1)) + 0) (z (q - (i + 1))) := by
      rw [Nat.add_zero, Holds, f.read (by omega) (by omega)]; exact zC _ hj
    unfold evLeafBody37
    mstep derefWordCell_spec (p := za + (q - (i + 1))) h6 rz
    mstep bumpCell_spec (mult := 1) (a := d) (b := z (q - (i + 1))) (by vr_read h11)
      (by cell_read)
    mstep storeWordDeref_spec (p := vb0 + (q - (i + 1))) (by cell_read) (by vr_read h5)
    mstep addConstCell_spec (by vr_read h6)
    mstep addConstCell_spec (by vr_read h5)
    mlast subConstCell_spec (by vr_read hcnt)
    refine ⟨⟨by omega, by vr_val, by vr_val, by vr_val, by vr_read h11, fun j hj' ↦ ?_,
      f.trans (by vr_frame)⟩, by omega⟩
    by_cases hjd : j = q - (i + 1)
    · subst hjd
      vr_val
    · exact by vr_read (done j (by omega))
  · exact ⟨le_rfl, cnt, by simpa using pz, by simpa using pv, dC, fun j hj ↦ by omega,
      FrameOn.refl _ _⟩
  · rintro c m' ⟨⟨-, -, -, -, -, done, f⟩, hc⟩
    exact ⟨fun j hj ↦ done j (by omega), f, by omega⟩

public theorem evIntLoop37_spec {w E q la ra vb0 vb1 vb2 q1 q2 : ℕ} {lf rg e1 e2 : ℕ → ℕ}
    {m : Mem w}
    (ctrlL : E + 16 ≤ la) (hL : la + q ≤ vb0) (ctrlR : E + 16 ≤ ra) (hR : ra + q ≤ vb0)
    (ctrl1 : E + 16 ≤ vb1) (h1 : vb1 + q1 ≤ vb0) (ctrl2 : E + 16 ≤ vb2) (h2 : vb2 + q2 ≤ vb0)
    (fits : vb0 + q < 2 ^ w)
    (lfLt : ∀ j, j < q → lf j < q1) (rgLt : ∀ j, j < q → rg j < q2)
    (e1Lt : ∀ j, j < q1 → e1 j < 2 ^ w) (e2Lt : ∀ j, j < q2 → e2 j < 2 ^ w)
    (cnt : Holds m (E + 10) q) (pl : Holds m (E + 6) la) (pr : Holds m (E + 7) ra)
    (pv : Holds m (E + 5) vb0) (b1 : Holds m (E + 8) vb1) (b2 : Holds m (E + 9) vb2)
    (lC : ∀ j, j < q → Holds m (la + j) (lf j)) (rC : ∀ j, j < q → Holds m (ra + j) (rg j))
    (v1C : ∀ j, j < q1 → Holds m (vb1 + j) (e1 j))
    (v2C : ∀ j, j < q2 → Holds m (vb2 + j) (e2 j)) :
    MemSpec (evIntLoop37 E) m fun c m' ↦
      (∀ j, j < q → Holds m' (vb0 + j) (min (e1 (lf j)) (e2 (rg j)))) ∧
      FrameOn (fun x ↦ (E + 5 ≤ x ∧ x < E + 8) ∨ x = E + 10 ∨ (E + 12 ≤ x ∧ x < E + 15) ∨
        (vb0 ≤ x ∧ x < vb0 + q)) m m' ∧
      c ≤ 93 * q + 3 := by
  have oneFits : 1 < 2 ^ w := lt_of_le_of_lt (by omega) fits
  refine MemSpec.mono (MemSpec.countdown_const (c := 89)
    (fun i m' ↦ i ≤ q ∧ Holds m' (E + 10) i ∧ Holds m' (E + 6) (la + (q - i)) ∧
      Holds m' (E + 7) (ra + (q - i)) ∧ Holds m' (E + 5) (vb0 + (q - i)) ∧
      Holds m' (E + 8) vb1 ∧ Holds m' (E + 9) vb2 ∧
      (∀ j, j < q - i → Holds m' (vb0 + j) (min (e1 (lf j)) (e2 (rg j)))) ∧
      FrameOn (fun x ↦ (E + 5 ≤ x ∧ x < E + 8) ∨ x = E + 10 ∨ (E + 12 ≤ x ∧ x < E + 15) ∨
        (vb0 ≤ x ∧ x < vb0 + q)) m m')
    (by omega) ?_ ?_ (N := q) ?_) ?_
  · rintro i m' ⟨hle, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hle, hcnt, h6, h7, h5, h8, h9, done, f⟩
    have hj : q - (i + 1) < q := by omega
    have l1 := lfLt _ hj
    have r2 := rgLt _ hj
    have x1 := e1Lt _ l1
    have x2 := e2Lt _ r2
    have rl : Holds m₁ (la + (q - (i + 1)) + 0) (lf (q - (i + 1))) := by
      rw [Nat.add_zero, Holds, f.read (by omega) (by omega)]; exact lC _ hj
    have rr : Holds m₁ (ra + (q - (i + 1))) (rg (q - (i + 1))) := by
      rw [Holds, f.read (by omega) (by omega)]; exact rC _ hj
    have rv1 : Holds m₁ (vb1 + lf (q - (i + 1))) (e1 (lf (q - (i + 1)))) := by
      rw [Holds, f.read (by omega) (by omega)]; exact v1C _ l1
    have rv2 : Holds m₁ (vb2 + rg (q - (i + 1))) (e2 (rg (q - (i + 1)))) := by
      rw [Holds, f.read (by omega) (by omega)]; exact v2C _ r2
    have key : (if decide (e2 (rg (q - (i + 1))) < e1 (lf (q - (i + 1)))) = true
        then e2 (rg (q - (i + 1))) else e1 (lf (q - (i + 1)))) =
        min (e1 (lf (q - (i + 1)))) (e2 (rg (q - (i + 1)))) := by
      rw [cc_min_ite, min_comm]
    unfold evIntBody37
    mstep derefWordCell_spec (p := la + (q - (i + 1))) h6 rl
    mstep bumpCell_spec (mult := 1) (a := vb1) (b := lf (q - (i + 1))) (by vr_read h8)
      (by cell_read)
    mstep derefWordCell_spec (p := vb1 + 1 * lf (q - (i + 1))) (by cell_read) (by vr_read rv1)
    mstep derefWordCell_spec (p := ra + (q - (i + 1))) (by vr_read h7) (by vr_read rr)
    mstep bumpCell_spec (mult := 1) (a := vb2) (b := rg (q - (i + 1))) (by vr_read h9)
      (by cell_read)
    mstep derefWordCell_spec (p := vb2 + 1 * rg (q - (i + 1))) (by cell_read) (by vr_read rv2)
    mstep wordOpCell_spec (op := .lt) (by cell_read) (by cell_read)
      (evalWordBinary_lt_ofNat (w := w) (a := e2 (rg (q - (i + 1))))
        (b := e1 (lf (q - (i + 1)))) x2 x1)
    refine MemSpec.bind (ccSel_spec (a := e2 (rg (q - (i + 1)))) (c := e1 (lf (q - (i + 1))))
      (by cell_read) (by vr_read) (by vr_read)) ?_
    rintro k₈ _ ⟨rfl, hk₈⟩
    mstep storeWordDeref_spec (p := vb0 + (q - (i + 1))) (by cell_read) (by vr_read h5)
    mstep addConstCell_spec (by vr_read h6)
    mstep addConstCell_spec (by vr_read h7)
    mstep addConstCell_spec (by vr_read h5)
    mlast subConstCell_spec (by vr_read hcnt)
    refine ⟨⟨by omega, by vr_val, by vr_val, by vr_val, by vr_val, by vr_read h8, by vr_read h9,
      fun j hj' ↦ ?_, f.trans (by vr_frame)⟩, by omega⟩
    by_cases hjd : j = q - (i + 1)
    · subst hjd
      simp (disch := omega) only [Holds, cellUpdate_other, cellUpdate_same, Nat.add_zero]
      exact holds_word_congr key
    · exact by vr_read (done j (by omega))
  · exact ⟨le_rfl, cnt, by simpa using pl, by simpa using pr, by simpa using pv, b1, b2,
      fun j hj ↦ by omega, FrameOn.refl _ _⟩
  · rintro c m' ⟨⟨-, -, -, -, -, -, -, done, f⟩, hc⟩
    exact ⟨fun j hj ↦ done j (by omega), f, by omega⟩

@[expose] public def evLeafNode37 (E : ℕ) : Stmt :=
  .seq (bumpCell (E + 7) (E + 7) (E + 2) 1)
  (.seq (derefWordCell (E + 7) 0 (E + 11)) (evLeafLoop37 E))

@[expose] public def evBranch37 (E : ℕ) : Stmt := iteCell (E + 3) (evLeafNode37 E) (evIntLoop37 E)

public theorem evBranch37_spec {w E s q vb0 fa fb d vb1 vb2 q1 q2 : ℕ} {b : Bool}
    {z lf rg e1 e2 T : ℕ → ℕ} {m : Mem w}
    (ctrlA : E + 16 ≤ fa) (hA : fa + q ≤ vb0) (ctrlB : E + 16 ≤ fb) (fits : vb0 + q < 2 ^ w)
    (kindC : Holds m (E + 3) (if b then 0 else 1)) (sC : Holds m (E + 2) s)
    (vbC : Holds m (E + 5) vb0) (faC : Holds m (E + 6) fa) (fbC : Holds m (E + 7) fb)
    (b1C : Holds m (E + 8) vb1) (b2C : Holds m (E + 9) vb2) (qC : Holds m (E + 10) q)
    (leaf : b = true → fb + s < vb0 ∧ Holds m (fb + s) d ∧
      (∀ j, j < q → Holds m (fa + j) (z j)) ∧ ∀ j, j < q → T j = d + z j)
    (int : b = false → fb + q ≤ vb0 ∧ E + 16 ≤ vb1 ∧ vb1 + q1 ≤ vb0 ∧ E + 16 ≤ vb2 ∧
      vb2 + q2 ≤ vb0 ∧ (∀ j, j < q → lf j < q1) ∧ (∀ j, j < q → rg j < q2) ∧
      (∀ j, j < q1 → e1 j < 2 ^ w) ∧ (∀ j, j < q2 → e2 j < 2 ^ w) ∧
      (∀ j, j < q → Holds m (fa + j) (lf j)) ∧ (∀ j, j < q → Holds m (fb + j) (rg j)) ∧
      (∀ j, j < q1 → Holds m (vb1 + j) (e1 j)) ∧ (∀ j, j < q2 → Holds m (vb2 + j) (e2 j)) ∧
      ∀ j, j < q → T j = min (e1 (lf j)) (e2 (rg j))) :
    MemSpec (evBranch37 E) m fun c m' ↦
      (∀ j, j < q → Holds m' (vb0 + j) (T j)) ∧
      FrameOn (fun x ↦ (E + 3 ≤ x ∧ x < E + 16) ∨ (vb0 ≤ x ∧ x < vb0 + q)) m m' ∧
      c ≤ 93 * q + 22 := by
  have oneFits : 1 < 2 ^ w := lt_of_le_of_lt (by omega) fits
  unfold evBranch37
  cases b with
  | true =>
    obtain ⟨hrow, dC, zC, hT⟩ := leaf rfl
    refine MemSpec.iteCell_zero kindC ?_ (by omega)
    unfold evLeafNode37
    mstep bumpCell_spec (mult := 1) (a := fb) (b := s) fbC sC
    mstep derefWordCell_spec (p := fb + 1 * s) (by cell_read) (by vr_read dC)
    refine MemSpec.mono (evLeafLoop37_spec (d := d) (z := z) ctrlA hA fits (by vr_read qC)
      (by vr_read faC) (by vr_read vbC) (by vr_read) (fun j hj ↦ by vr_read (zC j hj))) ?_
    rintro c m' ⟨vals, f, hc⟩
    refine ⟨fun j hj ↦ by rw [hT j hj]; exact vals j hj, ?_, by omega⟩
    exact FrameOn.trans (W := fun x ↦ (E + 3 ≤ x ∧ x < E + 16) ∨ (vb0 ≤ x ∧ x < vb0 + q))
      (by vr_frame) (f.mono fun x hx ↦ by omega)
  | false =>
    obtain ⟨hB, c1, h1, c2, h2, lfLt, rgLt, e1Lt, e2Lt, lC, rC, v1C, v2C, hT⟩ := int rfl
    refine MemSpec.iteCell_nonzero kindC (ofNat_word_ne_zero (by norm_num) oneFits) ?_ (by omega)
    refine MemSpec.mono (evIntLoop37_spec ctrlA hA ctrlB hB c1 h1 c2 h2 fits lfLt rgLt e1Lt e2Lt
      qC faC fbC vbC b1C b2C lC rC v1C v2C) ?_
    rintro c m' ⟨vals, f, hc⟩
    exact ⟨fun j hj ↦ by rw [hT j hj]; exact vals j hj, f.mono fun x hx ↦ by omega, by omega⟩

@[expose] public def evNodeBody37 (E : ℕ) : Stmt :=
  .seq (derefWordCell (E + 1) 0 (E + 3))
  (.seq (derefWordCell (E + 1) 1 (E + 4))
  (.seq (derefWordCell (E + 1) 2 (E + 5))
  (.seq (derefWordCell (E + 1) 3 (E + 6))
  (.seq (derefWordCell (E + 1) 4 (E + 7))
  (.seq (derefWordCell (E + 1) 5 (E + 8))
  (.seq (derefWordCell (E + 1) 6 (E + 9))
  (.seq (copyWordCell (E + 4) (E + 10))
  (.seq (evBranch37 E)
  (.seq (addConstCell (E + 1) (E + 1) 8) (subConstCell E E 1))))))))))

@[expose] public def classEval37 (E : ℕ) : Stmt := whileCell E (evNodeBody37 E)

public structure EvNodes37 {w : ℕ} (m : Mem w) (N NR VB S s : ℕ) (isLf : ℕ → Bool)
    (q fa fb c1 c2 ds : ℕ → ℕ) (zv lf rg : ℕ → ℕ → ℕ) : Prop where
  kindC : ∀ v, v < N → Holds m (NR + 8 * v) (if isLf v then 0 else 1)
  qC : ∀ v, v < N → Holds m (NR + 8 * v + 1) (q v)
  vbC : ∀ v, v < N → Holds m (NR + 8 * v + 2) (VB + v * S)
  faC : ∀ v, v < N → Holds m (NR + 8 * v + 3) (fa v)
  fbC : ∀ v, v < N → Holds m (NR + 8 * v + 4) (fb v)
  c1C : ∀ v, v < N → Holds m (NR + 8 * v + 5) (VB + c1 v * S)
  c2C : ∀ v, v < N → Holds m (NR + 8 * v + 6) (VB + c2 v * S)
  dsC : ∀ v, v < N → isLf v = true → Holds m (fb v + s) (ds v)
  zC : ∀ v, v < N → isLf v = true → ∀ j, j < q v → Holds m (fa v + j) (zv v j)
  lC : ∀ v, v < N → isLf v = false → ∀ j, j < q v → Holds m (fa v + j) (lf v j)
  rC : ∀ v, v < N → isLf v = false → ∀ j, j < q v → Holds m (fb v + j) (rg v j)

public structure EvLay37 (w E N NR VB S s : ℕ) (isLf : ℕ → Bool) (q fa fb c1 c2 : ℕ → ℕ)
    (lf rg : ℕ → ℕ → ℕ) : Prop where
  ctrlNR : E + 16 ≤ NR
  hNR : NR + 8 * N ≤ VB
  fits : VB + N * S < 2 ^ w
  qS : ∀ v, v < N → q v ≤ S
  faLo : ∀ v, v < N → E + 16 ≤ fa v
  faHi : ∀ v, v < N → fa v + q v ≤ VB
  fbLo : ∀ v, v < N → E + 16 ≤ fb v
  fbHi : ∀ v, v < N → isLf v = false → fb v + q v ≤ VB
  rowHi : ∀ v, v < N → isLf v = true → fb v + s < VB
  c1Lt : ∀ v, v < N → isLf v = false → c1 v < v
  c2Lt : ∀ v, v < N → isLf v = false → c2 v < v
  lfLt : ∀ v, v < N → isLf v = false → ∀ j, j < q v → lf v j < q (c1 v)
  rgLt : ∀ v, v < N → isLf v = false → ∀ j, j < q v → rg v j < q (c2 v)

private theorem stride_lt {VB S v' v j : ℕ} (h : v' < v) (hj : j < S) :
    VB + v' * S + j < VB + v * S := by
  have := Nat.mul_le_mul_right S (show v' + 1 ≤ v by omega)
  rw [add_mul, one_mul] at this
  omega

private theorem stride_end {VB S v N j : ℕ} (h : v < N) (hj : j ≤ S) :
    VB + v * S + j ≤ VB + N * S := by
  have := Nat.mul_le_mul_right S (show v + 1 ≤ N by omega)
  rw [add_mul, one_mul] at this
  omega

private theorem sum_reflect37 (q : ℕ → ℕ) (N : ℕ) :
    ∑ i ∈ range N, q (N - (i + 1)) = ∑ v ∈ range N, q v := by
  rw [← Finset.sum_range_reflect q N]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [mem_range] at hi
    congr 1
    omega

public theorem classEval37_spec {w E N NR VB S s : ℕ} {isLf : ℕ → Bool}
    {q fa fb c1 c2 ds : ℕ → ℕ} {zv lf rg ev : ℕ → ℕ → ℕ} {m : Mem w}
    (env : EvNodes37 m N NR VB S s isLf q fa fb c1 c2 ds zv lf rg)
    (lay : EvLay37 w E N NR VB S s isLf q fa fb c1 c2 lf rg)
    (evLeaf : ∀ v, v < N → isLf v = true → ∀ j, j < q v → ev v j = ds v + zv v j)
    (evInt : ∀ v, v < N → isLf v = false → ∀ j, j < q v →
      ev v j = min (ev (c1 v) (lf v j)) (ev (c2 v) (rg v j)))
    (evLt : ∀ v, v < N → ∀ j, j < q v → ev v j < 2 ^ w)
    (cnt : Holds m E N) (cur : Holds m (E + 1) NR) (sC : Holds m (E + 2) s) :
    MemSpec (classEval37 E) m fun c m' ↦
      (∀ v, v < N → ∀ j, j < q v → Holds m' (VB + v * S + j) (ev v j)) ∧
      FrameOn (fun x ↦ (E ≤ x ∧ x < E + 16) ∨ (VB ≤ x ∧ x < VB + N * S)) m m' ∧
      c ≤ 93 * (∑ v ∈ range N, q v) + 91 * N + 3 := by
  obtain ⟨ctrlNR, hNR, fits, qS, faLo, faHi, fbLo, fbHi, rowHi, c1Lt, c2Lt, lfLt, rgLt⟩ := lay
  refine MemSpec.mono (MemSpec.countdown (cost := fun i ↦ 93 * q (N - (i + 1)) + 87)
    (fun i m' ↦ i ≤ N ∧ Holds m' E i ∧ Holds m' (E + 1) (NR + 8 * (N - i)) ∧
      Holds m' (E + 2) s ∧
      (∀ v, v < N - i → ∀ j, j < q v → Holds m' (VB + v * S + j) (ev v j)) ∧
      FrameOn (fun x ↦ (E ≤ x ∧ x < E + 16) ∨ (VB ≤ x ∧ x < VB + N * S)) m m')
    (by omega) ?_ ?_ (N := N) ?_) ?_
  · rintro i m' ⟨hle, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hle, hcnt, hcur, hs, done, f⟩
    have hv : N - (i + 1) < N := by omega
    have qv := qS _ hv
    have se := stride_end (VB := VB) (j := q (N - (i + 1))) hv qv
    have fa1 := faLo _ hv
    have fa2 := faHi _ hv
    have fb1 := fbLo _ hv
    have rd : ∀ x, E + 16 ≤ x → x < VB → m₁ (BitVec.ofNat w x) = m (BitVec.ofNat w x) :=
      fun x h1 h2 ↦ f.read (by omega) (by omega)
    have rk : Holds m₁ (NR + 8 * (N - (i + 1)) + 0) (if isLf (N - (i + 1)) then 0 else 1) := by
      rw [Holds, rd _ (by omega) (by omega), Nat.add_zero]; exact env.kindC _ hv
    have rq : Holds m₁ (NR + 8 * (N - (i + 1)) + 1) (q (N - (i + 1))) := by
      rw [Holds, rd _ (by omega) (by omega)]; exact env.qC _ hv
    have rvb : Holds m₁ (NR + 8 * (N - (i + 1)) + 2) (VB + (N - (i + 1)) * S) := by
      rw [Holds, rd _ (by omega) (by omega)]; exact env.vbC _ hv
    have rfa : Holds m₁ (NR + 8 * (N - (i + 1)) + 3) (fa (N - (i + 1))) := by
      rw [Holds, rd _ (by omega) (by omega)]; exact env.faC _ hv
    have rfb : Holds m₁ (NR + 8 * (N - (i + 1)) + 4) (fb (N - (i + 1))) := by
      rw [Holds, rd _ (by omega) (by omega)]; exact env.fbC _ hv
    have rc1 : Holds m₁ (NR + 8 * (N - (i + 1)) + 5) (VB + c1 (N - (i + 1)) * S) := by
      rw [Holds, rd _ (by omega) (by omega)]; exact env.c1C _ hv
    have rc2 : Holds m₁ (NR + 8 * (N - (i + 1)) + 6) (VB + c2 (N - (i + 1)) * S) := by
      rw [Holds, rd _ (by omega) (by omega)]; exact env.c2C _ hv
    unfold evNodeBody37
    mstep derefWordCell_spec (p := NR + 8 * (N - (i + 1))) (off := 0) hcur rk
    mstep derefWordCell_spec (p := NR + 8 * (N - (i + 1))) (off := 1) (by vr_read hcur)
      (by vr_read rq)
    mstep derefWordCell_spec (p := NR + 8 * (N - (i + 1))) (off := 2) (by vr_read hcur)
      (by vr_read rvb)
    mstep derefWordCell_spec (p := NR + 8 * (N - (i + 1))) (off := 3) (by vr_read hcur)
      (by vr_read rfa)
    mstep derefWordCell_spec (p := NR + 8 * (N - (i + 1))) (off := 4) (by vr_read hcur)
      (by vr_read rfb)
    mstep derefWordCell_spec (p := NR + 8 * (N - (i + 1))) (off := 5) (by vr_read hcur)
      (by vr_read rc1)
    mstep derefWordCell_spec (p := NR + 8 * (N - (i + 1))) (off := 6) (by vr_read hcur)
      (by vr_read rc2)
    mstep copyWordCell_spec (by cell_read)
    refine MemSpec.bind (evBranch37_spec (s := s) (q := q (N - (i + 1)))
      (vb0 := VB + (N - (i + 1)) * S) (fa := fa (N - (i + 1))) (fb := fb (N - (i + 1)))
      (d := ds (N - (i + 1))) (vb1 := VB + c1 (N - (i + 1)) * S)
      (vb2 := VB + c2 (N - (i + 1)) * S) (q1 := q (c1 (N - (i + 1))))
      (q2 := q (c2 (N - (i + 1)))) (b := isLf (N - (i + 1))) (z := zv (N - (i + 1)))
      (lf := lf (N - (i + 1))) (rg := rg (N - (i + 1))) (e1 := ev (c1 (N - (i + 1))))
      (e2 := ev (c2 (N - (i + 1)))) (T := ev (N - (i + 1)))
      fa1 (by omega) fb1 (by omega) (by vr_read) (by vr_read hs) (by vr_read)
      (by vr_read) (by vr_read) (by vr_read) (by vr_read) (by vr_read) ?_ ?_) ?_
    · intro hb
      have hr := rowHi _ hv hb
      have dC : Holds m₁ (fb (N - (i + 1)) + s) (ds (N - (i + 1))) := by
        rw [Holds, rd _ (by omega) (by omega)]; exact env.dsC _ hv hb
      refine ⟨by omega, by vr_read dC, fun j hj ↦ ?_, evLeaf _ hv hb⟩
      have zC : Holds m₁ (fa (N - (i + 1)) + j) (zv (N - (i + 1)) j) := by
        rw [Holds, rd _ (by omega) (by omega)]; exact env.zC _ hv hb j hj
      vr_read zC
    · intro hb
      have h1 := c1Lt _ hv hb
      have h2 := c2Lt _ hv hb
      have hB := fbHi _ hv hb
      have q1S := qS _ (show c1 (N - (i + 1)) < N by omega)
      have q2S := qS _ (show c2 (N - (i + 1)) < N by omega)
      have s1' : VB + c1 (N - (i + 1)) * S + q (c1 (N - (i + 1))) ≤ VB + (N - (i + 1)) * S := by
        have := Nat.mul_le_mul_right S (show c1 (N - (i + 1)) + 1 ≤ N - (i + 1) by omega)
        rw [add_mul, one_mul] at this
        omega
      have s2' : VB + c2 (N - (i + 1)) * S + q (c2 (N - (i + 1))) ≤ VB + (N - (i + 1)) * S := by
        have := Nat.mul_le_mul_right S (show c2 (N - (i + 1)) + 1 ≤ N - (i + 1) by omega)
        rw [add_mul, one_mul] at this
        omega
      refine ⟨by omega, by omega, s1', by omega, s2', lfLt _ hv hb, rgLt _ hv hb,
        fun j hj ↦ evLt _ (by omega) j hj, fun j hj ↦ evLt _ (by omega) j hj,
        fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_, evInt _ hv hb⟩
      · have lC : Holds m₁ (fa (N - (i + 1)) + j) (lf (N - (i + 1)) j) := by
          rw [Holds, rd _ (by omega) (by omega)]; exact env.lC _ hv hb j hj
        vr_read lC
      · have rC : Holds m₁ (fb (N - (i + 1)) + j) (rg (N - (i + 1)) j) := by
          rw [Holds, rd _ (by omega) (by omega)]; exact env.rC _ hv hb j hj
        vr_read rC
      · have := done (c1 (N - (i + 1))) (by omega) j hj
        vr_read this
      · have := done (c2 (N - (i + 1))) (by omega) j hj
        vr_read this
    · rintro c₂ m₂ ⟨vals, f₂, hc₂⟩
      have g : ∀ x, x < E + 3 → ∀ {mm : Mem w},
          FrameOn (fun x ↦ (E + 3 ≤ x ∧ x < E + 16) ∨
            (VB + (N - (i + 1)) * S ≤ x ∧ x < VB + (N - (i + 1)) * S + q (N - (i + 1)))) mm m₂ →
          m₂ (BitVec.ofNat w x) = mm (BitVec.ofNat w x) :=
        fun x hx mm ff ↦ ff.read (by omega) (by omega)
      have r1 : Holds m₂ (E + 1) (NR + 8 * (N - (i + 1))) := by
        rw [Holds, g _ (by omega) f₂]; vr_read hcur
      have r0 : Holds m₂ E (i + 1) := by
        rw [Holds, g _ (by omega) f₂]; vr_read hcnt
      have r2 : Holds m₂ (E + 2) s := by
        rw [Holds, g _ (by omega) f₂]; vr_read hs
      mstep addConstCell_spec (by vr_read r1)
      mlast subConstCell_spec (by vr_read r0)
      refine ⟨⟨by omega, by vr_val, by vr_val, by vr_read r2, fun v hv' j hj ↦ ?_,
        f.trans (FrameOn.trans (by vr_frame) (FrameOn.trans
          (f₂.mono fun x hx ↦ by omega) (by vr_frame)))⟩, by omega⟩
      have hjS := qS v (by omega)
      have hend := stride_end (VB := VB) (S := S) (j := j) (show v < N by omega) (by omega)
      by_cases hvv : v = N - (i + 1)
      · subst hvv
        have := vals j hj
        vr_read this
      · have hlt : v < N - (i + 1) := by omega
        have sl := stride_lt (VB := VB) (S := S) (j := j) hlt (by omega)
        have d1 := done v hlt j hj
        have d2 : Holds m₂ (VB + v * S + j) (ev v j) := by
          rw [Holds, f₂.read (by omega) (by omega)]; vr_read d1
        vr_read d2
  · exact ⟨le_rfl, cnt, by simpa using cur, sC, fun v hv ↦ by omega, FrameOn.refl _ _⟩
  · rintro c m' ⟨⟨-, -, -, -, done, f⟩, hc⟩
    refine ⟨fun v hv ↦ done v (by omega), f, ?_⟩
    have hs := sum_reflect37 q N
    have e : ∑ i ∈ range N, (93 * q (N - (i + 1)) + 87 + 4) =
        93 * ∑ i ∈ range N, q (N - (i + 1)) + 91 * N := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
      ring
    rw [e, hs] at hc
    exact hc

section TreeDict

variable {n : ℕ} (L : StaticData74 n) (G : SimpleGraph (Fin n)) (Δ : ℕ) (i0 : Fin L.B)

public structure TreeDict37 (top N : ℕ) (rep : ℕ → Fin n) (isLf : ℕ → Bool) (row : ℕ → Fin L.B)
    (blk : ℕ → Finset (Fin L.B)) (q c1 c2 : ℕ → ℕ) (lab zv lf rg : ℕ → ℕ → ℕ) : Prop where
  dict : ∀ v, v < N → IsDict37 top (q v) (fun t ↦ projKey L G Δ i0 (blk v) (rep t)) (lab v)
  leafBlk : ∀ v, v < N → isLf v = true → blk v = {row v}
  leafInv : ∀ v, v < N → isLf v = true → ∀ t, t < top →
    zv v (lab v t) = L.classKey G Δ i0 (row v) (rep t)
  intBlk : ∀ v, v < N → isLf v = false → blk v = blk (c1 v) ∪ blk (c2 v)
  intNe1 : ∀ v, v < N → isLf v = false → (blk (c1 v)).Nonempty
  intNe2 : ∀ v, v < N → isLf v = false → (blk (c2 v)).Nonempty
  c1Lt : ∀ v, v < N → isLf v = false → c1 v < v
  c2Lt : ∀ v, v < N → isLf v = false → c2 v < v
  lfInv : ∀ v, v < N → isLf v = false → ∀ t, t < top → lf v (lab v t) = lab (c1 v) t
  rgInv : ∀ v, v < N → isLf v = false → ∀ t, t < top → rg v (lab v t) = lab (c2 v) t

public theorem classEval37_bdMin {top N : ℕ} {rep : ℕ → Fin n} {isLf : ℕ → Bool}
    {row : ℕ → Fin L.B} {blk : ℕ → Finset (Fin L.B)} {q c1 c2 fa fb : ℕ → ℕ}
    {lab zv lf rg : ℕ → ℕ → ℕ} {s : Fin n} {w E NR VB S : ℕ} {m : Mem w}
    (td : TreeDict37 L G Δ i0 top N rep isLf row blk q c1 c2 lab zv lf rg)
    (env : EvNodes37 m N NR VB S s isLf q fa fb c1 c2
      (fun v ↦ G.dist (L.bdAt (row v)) s) zv lf rg)
    (lay : EvLay37 w E N NR VB S s isLf q fa fb c1 c2 lf rg)
    (valLt : ∀ v, v < N → ∀ t, t < top → bdMinKey L G Δ i0 s (blk v) (rep t) < 2 ^ w)
    (cnt : Holds m E N) (cur : Holds m (E + 1) NR) (sC : Holds m (E + 2) s) :
    MemSpec (classEval37 E) m fun c m' ↦
      (∀ v, v < N → ∀ t, t < top →
        Holds m' (VB + v * S + lab v t) (bdMinKey L G Δ i0 s (blk v) (rep t))) ∧
      (∀ v, v < N → ∀ j, j < q v →
        Holds m' (VB + v * S + j) (classTarget37 L G Δ i0 s top rep (blk v) (lab v) j)) ∧
      FrameOn (fun x ↦ (E ≤ x ∧ x < E + 16) ∨ (VB ≤ x ∧ x < VB + N * S)) m m' ∧
      c ≤ 93 * (∑ v ∈ range N, q v) + 91 * N + 3 := by
  refine MemSpec.mono (classEval37_spec
    (ev := fun v j ↦ classTarget37 L G Δ i0 s top rep (blk v) (lab v) j) env lay
    (fun v hv hb j hj ↦ ?_) (fun v hv hb j hj ↦ ?_) (fun v hv j hj ↦ ?_) cnt cur sC) ?_
  · have d := td.dict v hv
    rw [td.leafBlk v hv hb] at d ⊢
    exact classTarget37_leaf L G Δ i0 d (td.leafInv v hv hb) hj
  · have d := td.dict v hv
    have c1v := td.c1Lt v hv hb
    have c2v := td.c2Lt v hv hb
    rw [td.intBlk v hv hb] at d ⊢
    exact classTarget37_join L G Δ i0 (td.intNe1 v hv hb) (td.intNe2 v hv hb) d
      (td.dict _ (by omega)) (td.dict _ (by omega)) (td.lfInv v hv hb) (td.rgInv v hv hb) hj
  · obtain ⟨t, ht, rfl⟩ := (td.dict v hv).2.2 j hj
    rw [classTarget37_lab L G Δ i0 (td.dict v hv) ht]
    exact valLt v hv t ht
  · rintro c m' ⟨vals, f, hc⟩
    refine ⟨fun v hv t ht ↦ ?_, vals, f, hc⟩
    have h := vals v hv (lab v t) ((td.dict v hv).2.1 t ht)
    rwa [classTarget37_lab L G Δ i0 (td.dict v hv) ht] at h

public theorem sum_q_eq_classes {top N : ℕ} {rep : ℕ → Fin n} {blk : ℕ → Finset (Fin L.B)}
    {q : ℕ → ℕ} {lab : ℕ → ℕ → ℕ}
    (dict : ∀ v, v < N → IsDict37 top (q v) (fun t ↦ projKey L G Δ i0 (blk v) (rep t)) (lab v)) :
    ∑ v ∈ range N, q v =
      ∑ v ∈ range N, (((range top).image rep).image (projKey L G Δ i0 (blk v))).card := by
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [(dict v (mem_range.mp hv)).card_eq, Finset.image_image]
  rfl

private theorem sum_range_list {f : ℕ → ℕ} : ∀ N : ℕ,
    ∑ v ∈ range N, f v = ((List.range N).map f).sum
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ, sum_range_list N, List.range_succ, List.map_append,
      List.sum_append]
    simp

public theorem sum_q_eq_treeClassSum {top N lo hi : ℕ} {rep : ℕ → Fin n}
    {blk : ℕ → Finset (Fin L.B)} {q : ℕ → ℕ} {lab : ℕ → ℕ → ℕ}
    (dict : ∀ v, v < N → IsDict37 top (q v) (fun t ↦ projKey L G Δ i0 (blk v) (rep t)) (lab v))
    (hperm : ((List.range N).map blk).Perm ((treeNodes lo hi).map fun A ↦ ivl L.B A.1 A.2)) :
    ∑ v ∈ range N, q v = treeClassSum L G Δ i0 ((range top).image rep) lo hi := by
  rw [sum_q_eq_classes L G Δ i0 dict, sum_range_list, treeClassSum]
  have := (hperm.map fun A ↦ (((range top).image rep).image (projKey L G Δ i0 A)).card).sum_eq
  simp only [List.map_map] at this
  exact this

end TreeDict

@[expose] public def outBody37 (E : ℕ) : Stmt :=
  .seq (derefWordCell (E + 1) 0 (E + 8))
  (.seq (bumpCell (E + 8) (E + 4) (E + 8) 1)
  (.seq (derefWordCell (E + 8) 0 (E + 8))
  (.seq (derefWordCell (E + 2) 0 (E + 9))
  (.seq (bumpCell (E + 9) (E + 5) (E + 9) 1)
  (.seq (derefWordCell (E + 9) 0 (E + 9))
  (.seq (bumpCell (E + 8) (E + 8) (E + 9) 1)
  (.seq (subCells (E + 8) (E + 8) (E + 6))
  (.seq (wordOpCell .lt (E + 10) (E + 7) (E + 8))
  (.seq (ccSel (E + 10) (E + 7) (E + 8))
  (.seq (wordOpCell .lt (E + 10) (E + 3) (E + 8))
  (.seq (ccSel (E + 10) (E + 8) (E + 3))
  (.seq (addConstCell (E + 1) (E + 1) 1)
  (.seq (addConstCell (E + 2) (E + 2) 1) (subConstCell E E 1))))))))))))))

@[expose] public def outside37 (E : ℕ) : Stmt := whileCell E (outBody37 E)

public theorem outside37_spec {w E top RP JR VR R0 D2 cap nr qr o : ℕ} {rp lr r0 F : ℕ → ℕ}
    {m : Mem w}
    (ctrlRP : E + 11 ≤ RP) (fRP : RP + top < 2 ^ w) (ctrlJR : E + 11 ≤ JR)
    (fJR : JR + top < 2 ^ w) (ctrlR0 : E + 11 ≤ R0) (fR0 : R0 + nr < 2 ^ w)
    (ctrlVR : E + 11 ≤ VR) (fVR : VR + qr < 2 ^ w)
    (rpLt : ∀ t, t < top → rp t < nr) (lrLt : ∀ t, t < top → lr t < qr)
    (subLe : ∀ t, t < top → D2 ≤ r0 (rp t) + F (lr t))
    (sumLt : ∀ t, t < top → r0 (rp t) + F (lr t) < 2 ^ w)
    (D2Lt : D2 < 2 ^ w) (capLt : cap < 2 ^ w) (oLe : o ≤ cap)
    (cnt : Holds m E top) (c1 : Holds m (E + 1) RP) (c2 : Holds m (E + 2) JR)
    (c3 : Holds m (E + 3) o) (c4 : Holds m (E + 4) R0) (c5 : Holds m (E + 5) VR)
    (c6 : Holds m (E + 6) D2) (c7 : Holds m (E + 7) cap)
    (rpC : ∀ t, t < top → Holds m (RP + t) (rp t))
    (lrC : ∀ t, t < top → Holds m (JR + t) (lr t))
    (r0C : ∀ x, x < nr → Holds m (R0 + x) (r0 x))
    (FC : ∀ j, j < qr → Holds m (VR + j) (F j)) :
    MemSpec (outside37 E) m fun c m' ↦
      Holds m' (E + 3) (ccMax o (fun t ↦ min cap (r0 (rp t) + F (lr t) - D2)) top) ∧
      FrameOn (fun x ↦ E ≤ x ∧ x < E + 11) m m' ∧ c ≤ 109 * top + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 105)
    (fun i m' ↦ i ≤ top ∧ Holds m' E i ∧ Holds m' (E + 1) (RP + (top - i)) ∧
      Holds m' (E + 2) (JR + (top - i)) ∧
      Holds m' (E + 3) (ccMax o (fun t ↦ min cap (r0 (rp t) + F (lr t) - D2)) (top - i)) ∧
      Holds m' (E + 4) R0 ∧ Holds m' (E + 5) VR ∧ Holds m' (E + 6) D2 ∧ Holds m' (E + 7) cap ∧
      FrameOn (fun x ↦ E ≤ x ∧ x < E + 11) m m')
    (by omega) ?_ ?_ (N := top) ?_) ?_
  · rintro i m' ⟨hle, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hle, hcnt, h1, h2, h3, h4, h5, h6, h7, f⟩
    have hd : top - (i + 1) < top := by omega
    have xlt := rpLt _ hd
    have llt := lrLt _ hd
    have sl := subLe _ hd
    have sm := sumLt _ hd
    have rP : Holds m₁ (RP + (top - (i + 1)) + 0) (rp (top - (i + 1))) := by
      rw [Nat.add_zero, Holds, f.read (by omega) (by omega)]; exact rpC _ hd
    have rL : Holds m₁ (JR + (top - (i + 1))) (lr (top - (i + 1))) := by
      rw [Holds, f.read (by omega) (by omega)]; exact lrC _ hd
    have rO : Holds m₁ (R0 + rp (top - (i + 1))) (r0 (rp (top - (i + 1)))) := by
      rw [Holds, f.read (by omega) (by omega)]; exact r0C _ xlt
    have rF : Holds m₁ (VR + lr (top - (i + 1))) (F (lr (top - (i + 1)))) := by
      rw [Holds, f.read (by omega) (by omega)]; exact FC _ llt
    have accLe : ccMax o (fun t ↦ min cap (r0 (rp t) + F (lr t) - D2)) (top - (i + 1)) ≤ cap :=
      ccMax_le.mpr ⟨oLe, fun j _ ↦ min_le_left _ _⟩
    have key1 : (if decide (cap < r0 (rp (top - (i + 1))) + 1 * F (lr (top - (i + 1))) - D2) = true
        then cap else r0 (rp (top - (i + 1))) + 1 * F (lr (top - (i + 1))) - D2) =
        min cap (r0 (rp (top - (i + 1))) + F (lr (top - (i + 1))) - D2) := by
      rw [cc_min_ite, one_mul]
    have key2 : (if decide (ccMax o (fun t ↦ min cap (r0 (rp t) + F (lr t) - D2)) (top - (i + 1)) <
          min cap (r0 (rp (top - (i + 1))) + F (lr (top - (i + 1))) - D2)) = true
        then min cap (r0 (rp (top - (i + 1))) + F (lr (top - (i + 1))) - D2)
        else ccMax o (fun t ↦ min cap (r0 (rp t) + F (lr t) - D2)) (top - (i + 1))) =
        ccMax o (fun t ↦ min cap (r0 (rp t) + F (lr t) - D2)) (top - i) := by
      rw [show top - i = top - (i + 1) + 1 by omega]
      exact ccMax_succ_ite _ _ _ _ rfl
    unfold outBody37
    mstep derefWordCell_spec (p := RP + (top - (i + 1))) h1 rP
    mstep bumpCell_spec (mult := 1) (a := R0) (b := rp (top - (i + 1))) (by vr_read h4)
      (by cell_read)
    mstep derefWordCell_spec (p := R0 + 1 * rp (top - (i + 1))) (by cell_read) (by vr_read rO)
    mstep derefWordCell_spec (p := JR + (top - (i + 1))) (by vr_read h2) (by vr_read rL)
    mstep bumpCell_spec (mult := 1) (a := VR) (b := lr (top - (i + 1))) (by vr_read h5)
      (by cell_read)
    mstep derefWordCell_spec (p := VR + 1 * lr (top - (i + 1))) (by cell_read) (by vr_read rF)
    mstep bumpCell_spec (mult := 1) (a := r0 (rp (top - (i + 1))))
      (b := F (lr (top - (i + 1)))) (by cell_read) (by cell_read)
    mstep subCells_spec (a := r0 (rp (top - (i + 1))) + 1 * F (lr (top - (i + 1)))) (b := D2)
      (by cell_read) (by vr_read h6)
    mstep wordOpCell_spec (op := .lt) (by vr_read h7) (by cell_read)
      (evalWordBinary_lt_ofNat (w := w) (a := cap)
        (b := r0 (rp (top - (i + 1))) + 1 * F (lr (top - (i + 1))) - D2) capLt (by omega))
    refine MemSpec.bind (ccSel_spec (a := cap)
      (c := r0 (rp (top - (i + 1))) + 1 * F (lr (top - (i + 1))) - D2)
      (b := decide (cap < r0 (rp (top - (i + 1))) + 1 * F (lr (top - (i + 1))) - D2))
      (by cell_read) (by vr_read h7) (by vr_read)) ?_
    rintro k₁₀ _ ⟨rfl, hk₁₀⟩
    rw [key1]
    mstep wordOpCell_spec (op := .lt) (by vr_read h3) (by cell_read)
      (evalWordBinary_lt_ofNat (w := w)
        (a := ccMax o (fun t ↦ min cap (r0 (rp t) + F (lr t) - D2)) (top - (i + 1)))
        (b := min cap (r0 (rp (top - (i + 1))) + F (lr (top - (i + 1))) - D2))
        (by omega) (by omega))
    refine MemSpec.bind (ccSel_spec
      (a := min cap (r0 (rp (top - (i + 1))) + F (lr (top - (i + 1))) - D2))
      (c := ccMax o (fun t ↦ min cap (r0 (rp t) + F (lr t) - D2)) (top - (i + 1)))
      (b := decide (ccMax o (fun t ↦ min cap (r0 (rp t) + F (lr t) - D2)) (top - (i + 1)) <
          min cap (r0 (rp (top - (i + 1))) + F (lr (top - (i + 1))) - D2)))
      (by cell_read) (by vr_read) (by vr_read h3)) ?_
    rintro k₁₂ _ ⟨rfl, hk₁₂⟩
    rw [key2]
    mstep addConstCell_spec (by vr_read h1)
    mstep addConstCell_spec (by vr_read h2)
    mlast subConstCell_spec (by vr_read hcnt)
    refine ⟨⟨by omega, by vr_val, by vr_val, by vr_val, by vr_val, by vr_read h4, by vr_read h5,
      by vr_read h6, by vr_read h7, f.trans (by vr_frame)⟩, by omega⟩
  · exact ⟨le_rfl, cnt, by simpa using c1, by simpa using c2, by simpa [ccMax] using c3, c4, c5, c6,
      c7, FrameOn.refl _ _⟩
  · rintro c m' ⟨⟨-, -, -, -, hacc, -, -, -, -, f⟩, hc⟩
    exact ⟨by simpa using hacc, f, by omega⟩

section Outside

public theorem ccMax_congr {o k : ℕ} {f g : ℕ → ℕ} (h : ∀ t, t < k → f t = g t) :
    ccMax o f k = ccMax o g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ccMax, ccMax, ih fun t ht ↦ h t (by omega), h k (by omega)]

public theorem ccMax_zero_eq_sup (f : ℕ → ℕ) : ∀ k : ℕ, ccMax 0 f k = (range k).sup f
  | 0 => rfl
  | k + 1 => by
    rw [ccMax, ccMax_zero_eq_sup f k, Finset.range_add_one, Finset.sup_insert, max_comm]

variable {n : ℕ} (L : StaticData74 n) {G : SimpleGraph (Fin n)} {Δ : ℕ}

public theorem twoDelta_le_shared (hc : G.Connected)
    (hclose : ∀ s, G.dist (L.rep (L.pieceOf s)) s ≤ Δ) {p : Fin L.count} {i0 : Fin L.B}
    (hi0 : i0 ∈ L.pieceBd p) (s t : Fin n) :
    2 * Δ ≤ G.dist (L.bdAt i0) t + bdMinKey L G Δ i0 s (L.pieceBd p) t := by
  have ne : (L.pieceBd p).Nonempty := ⟨i0, hi0⟩
  unfold bdMinKey
  rw [dite_eq_left_of_eq_true (eq_true ne)]
  obtain ⟨i, hi, hie⟩ := Finset.exists_mem_eq_inf' ne
    (fun i ↦ G.dist (L.bdAt i) s + L.classKey G Δ i0 i t)
  rw [hie]
  have := L.classKey_add hc hclose hi0 hi t
  omega

public theorem outside37_value_eq (hc : G.Connected)
    (hclose : ∀ s, G.dist (L.rep (L.pieceOf s)) s ≤ Δ) {p : Fin L.count} {i0 : Fin L.B}
    (hi0 : i0 ∈ L.pieceBd p) (c : ℕ) (s : Fin n) {top : ℕ} {rep : ℕ → Fin n} {lab F : ℕ → ℕ}
    (hF : ∀ t, t < top → F (lab t) = bdMinKey L G Δ i0 s (L.pieceBd p) (rep t)) :
    ccMax 0 (fun t ↦ min c (G.dist (L.bdAt i0) (rep t) + F (lab t) - 2 * Δ)) top =
      ((range top).image rep).sup fun r ↦ L.viaBd G p c s r := by
  rw [← sup_shared_eq L hc hclose hi0, Finset.sup_image, ← ccMax_zero_eq_sup]
  refine ccMax_congr fun t ht ↦ ?_
  simp only [Function.comp, sharedVal, hF t ht]

public theorem outside37_viaBd_spec (hc : G.Connected)
    (hclose : ∀ s, G.dist (L.rep (L.pieceOf s)) s ≤ Δ) {p : Fin L.count} {i0 : Fin L.B}
    (hi0 : i0 ∈ L.pieceBd p) (cap : ℕ) (s : Fin n) {top : ℕ} {rep : ℕ → Fin n}
    {lab F : ℕ → ℕ} {w E RP JR VR R0 qr : ℕ} {m : Mem w}
    (hF : ∀ t, t < top → F (lab t) = bdMinKey L G Δ i0 s (L.pieceBd p) (rep t))
    (labLt : ∀ t, t < top → lab t < qr)
    (ctrlRP : E + 11 ≤ RP) (fRP : RP + top < 2 ^ w) (ctrlJR : E + 11 ≤ JR)
    (fJR : JR + top < 2 ^ w) (ctrlR0 : E + 11 ≤ R0) (fR0 : R0 + n < 2 ^ w)
    (ctrlVR : E + 11 ≤ VR) (fVR : VR + qr < 2 ^ w)
    (sumLt : ∀ t, t < top → G.dist (L.bdAt i0) (rep t) + F (lab t) < 2 ^ w)
    (D2Lt : 2 * Δ < 2 ^ w) (capLt : cap < 2 ^ w)
    (cnt : Holds m E top) (c1 : Holds m (E + 1) RP) (c2 : Holds m (E + 2) JR)
    (c3 : Holds m (E + 3) 0) (c4 : Holds m (E + 4) R0) (c5 : Holds m (E + 5) VR)
    (c6 : Holds m (E + 6) (2 * Δ)) (c7 : Holds m (E + 7) cap)
    (rpC : ∀ t, t < top → Holds m (RP + t) (rep t : ℕ))
    (lrC : ∀ t, t < top → Holds m (JR + t) (lab t))
    (r0C : ∀ x : Fin n, Holds m (R0 + x) (G.dist (L.bdAt i0) x))
    (FC : ∀ j, j < qr → Holds m (VR + j) (F j)) :
    MemSpec (outside37 E) m fun c m' ↦
      Holds m' (E + 3) (((range top).image rep).sup fun r ↦ L.viaBd G p cap s r) ∧
      FrameOn (fun x ↦ E ≤ x ∧ x < E + 11) m m' ∧ c ≤ 109 * top + 3 := by
  refine MemSpec.mono (outside37_spec (rp := fun t ↦ (rep t : ℕ)) (lr := lab)
    (r0 := rowFn37 fun x ↦ G.dist (L.bdAt i0) x) (F := F) (nr := n) (o := 0)
    ctrlRP fRP ctrlJR fJR ctrlR0 fR0 ctrlVR fVR (fun t _ ↦ (rep t).2) labLt
    (fun t ht ↦ by
      simp only [rowFn37_fin]
      rw [hF t ht]
      exact twoDelta_le_shared L hc hclose hi0 s (rep t))
    (fun t ht ↦ by simp only [rowFn37_fin]; exact sumLt t ht) D2Lt capLt (Nat.zero_le _)
    cnt c1 c2 c3 c4 c5 c6 c7 rpC lrC
    (fun x hx ↦ by
      have e : rowFn37 (fun x ↦ G.dist (L.bdAt i0) x) x = G.dist (L.bdAt i0) ⟨x, hx⟩ := by
        simp [rowFn37, hx]
      rw [e]; exact r0C ⟨x, hx⟩) FC) ?_
  rintro c m' ⟨h, f, hc'⟩
  refine ⟨?_, f, hc'⟩
  rw [← outside37_value_eq L hc hclose hi0 cap s hF]
  have e : ccMax 0 (fun t ↦ min cap (rowFn37 (fun x ↦ G.dist (L.bdAt i0) x) (rep t : ℕ) +
      F (lab t) - 2 * Δ)) top =
      ccMax 0 (fun t ↦ min cap (G.dist (L.bdAt i0) (rep t) + F (lab t) - 2 * Δ)) top :=
    ccMax_congr fun t _ ↦ by simp only [rowFn37_fin]
  rw [← e]
  exact h

end Outside

section Controls

public theorem project37_cost_le {top R c : ℕ} (h : c ≤ (20 * top + 23) * R + 434 * top + 151) :
    c ≤ 440 * (top + 1) * (R + 1) := by
  nlinarith

public theorem bn1_empty {n : ℕ} (L : StaticData74 n) (G : SimpleGraph (Fin n)) (p : Fin L.count)
    (c : ℕ) (s : Fin n) (rep : ℕ → Fin n) (o : ℕ) (f : ℕ → ℕ) :
    ccMax o f 0 = o ∧ ((range 0).image rep).sup (fun r ↦ L.viaBd G p c s r) = 0 := by
  simp [ccMax]

public theorem bn2_single_row {n : ℕ} (L : StaticData74 n) (G : SimpleGraph (Fin n)) (Δ : ℕ)
    (i0 i : Fin L.B) (s t : Fin n) :
    bdMinKey L G Δ i0 s {i} t = G.dist (L.bdAt i) s + L.classKey G Δ i0 i t := by
  rw [bdMinKey_eq_classMin, classMin_singleton]
  simp [projKey]

public theorem bn3_three : treeNodes 0 3 = [(0, 3), (0, 1), (1, 3), (1, 2), (2, 3)] := by
  simp [treeNodes_of_lt, treeNodes_of_le]

public theorem bn3_five : treeNodes 0 5 =
    [(0, 5), (0, 2), (0, 1), (1, 2), (2, 5), (2, 3), (3, 5), (3, 4), (4, 5)] := by
  simp [treeNodes_of_lt, treeNodes_of_le]

public theorem bn4_shared_child {n : ℕ} (L : StaticData74 n) (G : SimpleGraph (Fin n)) (Δ : ℕ)
    (i0 : Fin L.B) {A₁ : Finset (Fin L.B)} {rep : ℕ → Fin n} {top q₁ : ℕ} {lab₁ : ℕ → ℕ}
    (d₁ : IsDict37 top q₁ (fun t ↦ projKey L G Δ i0 A₁ (rep t)) lab₁) {t t' : ℕ}
    (ht : t < top) (ht' : t' < top)
    (h : projKey L G Δ i0 A₁ (rep t) = projKey L G Δ i0 A₁ (rep t')) : lab₁ t = lab₁ t' :=
  (d₁.1 t t' ht ht').mpr h

public theorem bn4_example :
    restrictKey ({0} : Finset (Fin 2)) ![0, 1] = restrictKey {0} ![0, 2] ∧
      (![0, 1] : Fin 2 → ℕ) ≠ ![0, 2] := by
  decide

public theorem bn7_sub_first_wrong : ¬ ∀ a b D : ℕ, a - b + D = a + D - b := by
  intro h
  have := h 0 1 2
  norm_num at this

public theorem bn8_cost_const_keys {α : Type*} [DecidableEq α] {top N : ℕ} {q : ℕ → ℕ}
    {key : ℕ → ℕ → α} {lab : ℕ → ℕ → ℕ} (htop : 0 < top)
    (dict : ∀ v, v < N → IsDict37 top (q v) (key v) (lab v))
    (hconst : ∀ v, v < N → ∀ t, t < top → key v t = key v 0) :
    93 * (∑ v ∈ range N, q v) + 91 * N + 3 = 184 * N + 3 := by
  have hq : ∀ v ∈ range N, q v = 1 := fun v hv ↦ by
    have hv' := mem_range.mp hv
    rw [(dict v hv').card_eq]
    have : (range top).image (key v) = {key v 0} := by
      ext x
      simp only [mem_image, mem_range, mem_singleton]
      constructor
      · rintro ⟨t, ht, rfl⟩; exact hconst v hv' t ht
      · rintro rfl; exact ⟨0, htop, rfl⟩
    rw [this, card_singleton]
  rw [Finset.sum_congr rfl hq]
  simp only [Finset.sum_const, card_range, smul_eq_mul, mul_one]
  ring

end Controls

@[expose] public def outsideShared37 (E E' : ℕ) : Stmt := .seq (classEval37 E) (outside37 E')

public theorem outsideShared37_spec {n : ℕ} (L : StaticData74 n) {G : SimpleGraph (Fin n)}
    {Δ : ℕ} (hc : G.Connected) (hclose : ∀ s, G.dist (L.rep (L.pieceOf s)) s ≤ Δ)
    {p : Fin L.count} {i0 : Fin L.B} (hi0 : i0 ∈ L.pieceBd p) (cap : ℕ) (s : Fin n)
    {top N root : ℕ} {rep : ℕ → Fin n} {isLf : ℕ → Bool} {row : ℕ → Fin L.B}
    {blk : ℕ → Finset (Fin L.B)} {q c1 c2 fa fb : ℕ → ℕ} {lab zv lf rg : ℕ → ℕ → ℕ}
    {w E E' NR VB S RP JR R0 : ℕ} {m : Mem w}
    (td : TreeDict37 L G Δ i0 top N rep isLf row blk q c1 c2 lab zv lf rg)
    (env : EvNodes37 m N NR VB S s isLf q fa fb c1 c2
      (fun v ↦ G.dist (L.bdAt (row v)) s) zv lf rg)
    (lay : EvLay37 w E N NR VB S s isLf q fa fb c1 c2 lf rg)
    (valLt : ∀ v, v < N → ∀ t, t < top → bdMinKey L G Δ i0 s (blk v) (rep t) < 2 ^ w)
    (hroot : root < N) (hblk : blk root = L.pieceBd p)
    (hEE : E' + 11 ≤ E) (ctrlRP : E + 16 ≤ RP) (hRP : RP + top ≤ VB)
    (ctrlJR : E + 16 ≤ JR) (hJR : JR + top ≤ VB) (ctrlR0 : E + 16 ≤ R0) (hR0 : R0 + n ≤ VB)
    (sumLt : ∀ t, t < top →
      G.dist (L.bdAt i0) (rep t) + bdMinKey L G Δ i0 s (L.pieceBd p) (rep t) < 2 ^ w)
    (D2Lt : 2 * Δ < 2 ^ w) (capLt : cap < 2 ^ w)
    (cnt : Holds m E N) (cur : Holds m (E + 1) NR) (sC : Holds m (E + 2) s)
    (o0 : Holds m E' top) (o1 : Holds m (E' + 1) RP) (o2 : Holds m (E' + 2) JR)
    (o3 : Holds m (E' + 3) 0) (o4 : Holds m (E' + 4) R0) (o5 : Holds m (E' + 5) (VB + root * S))
    (o6 : Holds m (E' + 6) (2 * Δ)) (o7 : Holds m (E' + 7) cap)
    (rpC : ∀ t, t < top → Holds m (RP + t) (rep t : ℕ))
    (lrC : ∀ t, t < top → Holds m (JR + t) (lab root t))
    (r0C : ∀ x : Fin n, Holds m (R0 + x) (G.dist (L.bdAt i0) x)) :
    MemSpec (outsideShared37 E E') m fun c m' ↦
      Holds m' (E' + 3) (((range top).image rep).sup fun r ↦ L.viaBd G p cap s r) ∧
      FrameOn (fun x ↦ (E' ≤ x ∧ x < E' + 11) ∨ (E ≤ x ∧ x < E + 16) ∨
        (VB ≤ x ∧ x < VB + N * S)) m m' ∧
      c ≤ 93 * (∑ v ∈ range N, q v) + 91 * N + 109 * top + 6 := by
  have lay' := lay
  obtain ⟨ctrlNR, hNR, fits, qS, -, -, -, -, -, -, -, -, -⟩ := lay'
  have qr := qS root hroot
  have se : VB + root * S + q root ≤ VB + N * S := by
    have := Nat.mul_le_mul_right S (show root + 1 ≤ N by omega)
    rw [add_mul, one_mul] at this
    omega
  unfold outsideShared37
  refine MemSpec.bind (classEval37_bdMin L G Δ i0 td env lay valLt cnt cur sC) ?_
  rintro c₁ m₁ ⟨-, vals, f₁, hc₁⟩
  have rd : ∀ x, (x < E ∨ (E + 16 ≤ x ∧ x < VB)) → m₁ (BitVec.ofNat w x) = m (BitVec.ofNat w x) :=
    fun x hx ↦ f₁.read (by omega) (by omega)
  have hF : ∀ t, t < top →
      classTarget37 L G Δ i0 s top rep (blk root) (lab root) (lab root t) =
        bdMinKey L G Δ i0 s (L.pieceBd p) (rep t) := fun t ht ↦ by
    rw [classTarget37_lab L G Δ i0 (td.dict root hroot) ht, hblk]
  refine MemSpec.mono (outside37_viaBd_spec L hc hclose hi0 cap s (top := top) (rep := rep)
    (lab := lab root) (F := classTarget37 L G Δ i0 s top rep (blk root) (lab root))
    (E := E') (RP := RP) (JR := JR) (VR := VB + root * S) (R0 := R0) (qr := q root)
    hF (fun t ht ↦ (td.dict root hroot).2.1 t ht) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (fun t ht ↦ by rw [hF t ht]; exact sumLt t ht) D2Lt capLt
    (by rw [Holds, rd _ (by omega)]; exact o0) (by rw [Holds, rd _ (by omega)]; exact o1)
    (by rw [Holds, rd _ (by omega)]; exact o2) (by rw [Holds, rd _ (by omega)]; exact o3)
    (by rw [Holds, rd _ (by omega)]; exact o4) (by rw [Holds, rd _ (by omega)]; exact o5)
    (by rw [Holds, rd _ (by omega)]; exact o6) (by rw [Holds, rd _ (by omega)]; exact o7)
    (fun t ht ↦ by rw [Holds, rd _ (by omega)]; exact rpC t ht)
    (fun t ht ↦ by rw [Holds, rd _ (by omega)]; exact lrC t ht)
    (fun x ↦ by have := x.2; rw [Holds, rd _ (by omega)]; exact r0C x)
    (fun j hj ↦ vals root hroot j hj)) ?_
  rintro c₂ m₂ ⟨h, f₂, hc₂⟩
  refine ⟨h, ?_, by omega⟩
  intro x hx hW
  rw [f₂.read hx (by omega), f₁.read hx (by omega)]

public theorem project37_leaf_realFree (E C : ℕ) : (project37_leaf E C).RealFree = true := rfl

public theorem project37_join_realFree (E C : ℕ) : (project37_join E C).RealFree = true := rfl

public theorem classEval37_realFree (E : ℕ) : (classEval37 E).RealFree = true := rfl

public theorem outside37_realFree (E : ℕ) : (outside37 E).RealFree = true := rfl

public theorem outsideShared37_realFree (E E' : ℕ) : (outsideShared37 E E').RealFree = true := rfl

public theorem outsideShared37_safe {w E E' : ℕ} {Cat : Catalogue w} {m : Mem w}
    {Q : ℕ → Mem w → Prop} (hs : MemSpec (outsideShared37 E E') m Q) :
    SafeAtG Cat (outsideShared37 E E') m :=
  SafeAtG.of_realFree_memSpec (outsideShared37_realFree E E') hs

end BeyondImp037SmallEval

#print axioms BeyondImp037SmallEval.isDict37_of_pairs
#print axioms BeyondImp037SmallEval.IsDict37.card_eq
#print axioms BeyondImp037SmallEval.projKey_singleton_eq_iff
#print axioms BeyondImp037SmallEval.isDict37_leaf
#print axioms BeyondImp037SmallEval.isDict37_join
#print axioms BeyondImp037SmallEval.classTarget37_lab
#print axioms BeyondImp037SmallEval.classTarget37_leaf
#print axioms BeyondImp037SmallEval.classTarget37_join
#print axioms BeyondImp037SmallEval.leafFill37_spec
#print axioms BeyondImp037SmallEval.joinFill37_spec
#print axioms BeyondImp037SmallEval.PrBlock37.of_frame
#print axioms BeyondImp037SmallEval.frame_fill_rank37
#print axioms BeyondImp037SmallEval.dense_inverse37
#print axioms BeyondImp037SmallEval.rowFn37_fin
#print axioms BeyondImp037SmallEval.project37_leaf_spec
#print axioms BeyondImp037SmallEval.project37_join_spec
#print axioms BeyondImp037SmallEval.project37_leaf_dense
#print axioms BeyondImp037SmallEval.project37_join_dense
#print axioms BeyondImp037SmallEval.evLeafLoop37_spec
#print axioms BeyondImp037SmallEval.evIntLoop37_spec
#print axioms BeyondImp037SmallEval.evBranch37_spec
#print axioms BeyondImp037SmallEval.classEval37_spec
#print axioms BeyondImp037SmallEval.classEval37_bdMin
#print axioms BeyondImp037SmallEval.sum_q_eq_classes
#print axioms BeyondImp037SmallEval.sum_q_eq_treeClassSum
#print axioms BeyondImp037SmallEval.outside37_spec
#print axioms BeyondImp037SmallEval.ccMax_congr
#print axioms BeyondImp037SmallEval.ccMax_zero_eq_sup
#print axioms BeyondImp037SmallEval.twoDelta_le_shared
#print axioms BeyondImp037SmallEval.outside37_value_eq
#print axioms BeyondImp037SmallEval.outside37_viaBd_spec
#print axioms BeyondImp037SmallEval.project37_cost_le
#print axioms BeyondImp037SmallEval.bn1_empty
#print axioms BeyondImp037SmallEval.bn2_single_row
#print axioms BeyondImp037SmallEval.bn3_three
#print axioms BeyondImp037SmallEval.bn3_five
#print axioms BeyondImp037SmallEval.bn4_shared_child
#print axioms BeyondImp037SmallEval.bn4_example
#print axioms BeyondImp037SmallEval.bn7_sub_first_wrong
#print axioms BeyondImp037SmallEval.bn8_cost_const_keys
#print axioms BeyondImp037SmallEval.outsideShared37_spec
#print axioms BeyondImp037SmallEval.project37_leaf_realFree
#print axioms BeyondImp037SmallEval.project37_join_realFree
#print axioms BeyondImp037SmallEval.classEval37_realFree
#print axioms BeyondImp037SmallEval.outside37_realFree
#print axioms BeyondImp037SmallEval.outsideShared37_realFree
#print axioms BeyondImp037SmallEval.outsideShared37_safe
