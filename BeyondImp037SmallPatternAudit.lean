module

public import BeyondImp035SmallCostAudit
public import VcPatternAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp037SmallPattern

open BaselineAudit UDG.Ram BeyondImp035Partition BeyondImp035SmallCost

section Defs

variable {n : ℕ}

@[expose] public def ivl (B lo hi : ℕ) : Finset (Fin B) :=
  Finset.univ.filter fun i : Fin B ↦ lo ≤ (i : ℕ) ∧ (i : ℕ) < hi

@[expose] public noncomputable def projKey (L : StaticData74 n) (G : SimpleGraph (Fin n))
    (Δ : ℕ) (i0 : Fin L.B) (A : Finset (Fin L.B)) (t : Fin n) : Fin L.B → ℕ :=
  fun i ↦ if i ∈ A then L.classKey G Δ i0 i t else 0

@[expose] public def restrictKey {B : ℕ} (A : Finset (Fin B)) (c : Fin B → ℕ) : Fin B → ℕ :=
  fun i ↦ if i ∈ A then c i else 0

@[expose] public def joinKey {B : ℕ} (A₁ : Finset (Fin B)) (c₁ c₂ : Fin B → ℕ) : Fin B → ℕ :=
  fun i ↦ if i ∈ A₁ then c₁ i else c₂ i

@[expose] public noncomputable def classMin (L : StaticData74 n) (G : SimpleGraph (Fin n))
    (s : Fin n) (A : Finset (Fin L.B)) (c : Fin L.B → ℕ) : ℕ :=
  if h : A.Nonempty then A.inf' h (fun i ↦ G.dist (L.bdAt i) s + c i) else 0

@[expose] public noncomputable def bdMinKey (L : StaticData74 n) (G : SimpleGraph (Fin n))
    (Δ : ℕ) (i0 : Fin L.B) (s : Fin n) (A : Finset (Fin L.B)) (t : Fin n) : ℕ :=
  if h : A.Nonempty then A.inf' h (fun i ↦ G.dist (L.bdAt i) s + L.classKey G Δ i0 i t) else 0

@[expose] public def treeNodes (lo hi : ℕ) : List (ℕ × ℕ) :=
  if _h : lo + 1 < hi then
    (lo, hi) :: (treeNodes lo ((lo + hi) / 2) ++ treeNodes ((lo + hi) / 2) hi)
  else [(lo, hi)]
termination_by hi - lo
decreasing_by all_goals omega

@[expose] public noncomputable def treeMin (L : StaticData74 n) (G : SimpleGraph (Fin n))
    (s : Fin n) (lo hi : ℕ) (c : Fin L.B → ℕ) : ℕ :=
  if _h : lo + 1 < hi then
    min (treeMin L G s lo ((lo + hi) / 2) (restrictKey (ivl L.B lo ((lo + hi) / 2)) c))
      (treeMin L G s ((lo + hi) / 2) hi (restrictKey (ivl L.B ((lo + hi) / 2) hi) c))
  else classMin L G s (ivl L.B lo hi) c
termination_by hi - lo
decreasing_by all_goals omega

@[expose] public noncomputable def treeClassSum (L : StaticData74 n) (G : SimpleGraph (Fin n))
    (Δ : ℕ) (i0 : Fin L.B) (T : Finset (Fin n)) (lo hi : ℕ) : ℕ :=
  ((treeNodes lo hi).map fun A ↦ (T.image (projKey L G Δ i0 (ivl L.B A.1 A.2))).card).sum

@[expose] public noncomputable def sharedVal (L : StaticData74 n) (G : SimpleGraph (Fin n))
    (Δ : ℕ) (p : Fin L.count) (c : ℕ) (i0 : Fin L.B) (s r : Fin n) : ℕ :=
  min c (G.dist (L.bdAt i0) r + bdMinKey L G Δ i0 s (L.pieceBd p) r - 2 * Δ)

@[expose] public noncomputable def smallEccShared (L : StaticData74 n) (G : SimpleGraph (Fin n))
    (Δ : ℕ) (p : Fin L.count) (c : ℕ) (i0 : Fin L.B) (R : Finset (Fin n)) (s : Fin n) : ℕ :=
  max (R.sup fun r ↦ sharedVal L G Δ p c i0 s r)
    ((L.piece p).sup fun t ↦ min (L.inDist G p s t) (L.viaBd G p c s t))

end Defs

@[expose] public def smallPieceCost37 (c k b N ℓ π S : ℕ) : ℕ :=
  c * k ^ 3 + c * b * N * ℓ + c * k * b * k + c * k * (S + π)

private theorem list_sum_map_le {α : Type*} (l : List α) (f g : α → ℕ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a (by simp)
    have h2 := ih fun x hx ↦ h x (by simp [hx])
    omega

private theorem fold_min_eq {ι : Type*} (S : Finset ι) (h : S.Nonempty) (c : ℕ) (f : ι → ℕ) :
    S.fold min c f = min c (S.inf' h f) := by
  apply eq_of_forall_le_iff
  intro d
  rw [Finset.le_fold_min, le_min_iff, Finset.le_inf'_iff]

private theorem pow4_add_le (a b : ℕ) : a ^ 4 + b ^ 4 ≤ (a + b) ^ 4 := by
  have : (a + b) ^ 4 = a ^ 4 + b ^ 4 + (4 * a ^ 3 * b + 6 * a ^ 2 * b ^ 2 + 4 * a * b ^ 3) := by
    ring
  omega

public theorem mem_ivl {B lo hi : ℕ} {i : Fin B} : i ∈ ivl B lo hi ↔ lo ≤ (i : ℕ) ∧ (i : ℕ) < hi := by
  simp [ivl]

public theorem ivl_union {B lo mid hi : ℕ} (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    ivl B lo mid ∪ ivl B mid hi = ivl B lo hi := by
  ext i
  simp only [Finset.mem_union, mem_ivl]
  omega

public theorem ivl_subset {B lo hi lo' hi' : ℕ} (h1 : lo ≤ lo') (h2 : hi' ≤ hi) :
    ivl B lo' hi' ⊆ ivl B lo hi := fun i hi ↦ by
  rw [mem_ivl] at hi ⊢
  omega

public theorem ivl_nonempty {B lo hi : ℕ} (h : lo < hi) (hB : lo < B) : (ivl B lo hi).Nonempty :=
  ⟨⟨lo, hB⟩, mem_ivl.mpr ⟨le_rfl, h⟩⟩

public theorem card_ivl_le (B lo hi : ℕ) : (ivl B lo hi).card ≤ hi - lo := by
  have := Finset.card_le_card_of_injOn (fun i : Fin B ↦ (i : ℕ)) (s := ivl B lo hi)
    (t := Finset.Ico lo hi)
    (fun i hi' ↦ by
      have := (mem_ivl (B := B) (lo := lo) (hi := hi)).mp (Finset.mem_coe.mp hi')
      exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr this))
    (fun _ _ _ _ h ↦ Fin.ext h)
  simpa using this

public theorem treeNodes_of_lt {lo hi : ℕ} (h : lo + 1 < hi) :
    treeNodes lo hi =
      (lo, hi) :: (treeNodes lo ((lo + hi) / 2) ++ treeNodes ((lo + hi) / 2) hi) := by
  rw [treeNodes, dite_eq_left_of_eq_true (eq_true h)]

public theorem treeNodes_of_le {lo hi : ℕ} (h : ¬ lo + 1 < hi) : treeNodes lo hi = [(lo, hi)] := by
  rw [treeNodes, dite_eq_right_of_eq_false (eq_false h)]

public theorem mem_treeNodes {lo hi : ℕ} (h : lo < hi) {A : ℕ × ℕ} (hA : A ∈ treeNodes lo hi) :
    lo ≤ A.1 ∧ A.1 < A.2 ∧ A.2 ≤ hi := by
  by_cases hs : lo + 1 < hi
  · rw [treeNodes_of_lt hs] at hA
    simp only [List.mem_cons, List.mem_append] at hA
    rcases hA with rfl | hA | hA
    · exact ⟨le_rfl, h, le_rfl⟩
    · have := mem_treeNodes (lo := lo) (hi := (lo + hi) / 2) (by omega) hA
      omega
    · have := mem_treeNodes (lo := (lo + hi) / 2) (hi := hi) (by omega) hA
      omega
  · rw [treeNodes_of_le hs, List.mem_singleton] at hA
    subst hA
    exact ⟨le_rfl, h, le_rfl⟩
termination_by hi - lo
decreasing_by all_goals omega

public theorem treePow4_le {lo hi : ℕ} (h : lo < hi) :
    ((treeNodes lo hi).map fun A ↦ (A.2 - A.1) ^ 4).sum ≤
      (Nat.clog 2 (hi - lo) + 1) * (hi - lo) ^ 4 := by
  by_cases hs : lo + 1 < hi
  · rw [treeNodes_of_lt hs]
    simp only [List.map_cons, List.map_append, List.sum_cons, List.sum_append]
    have ih1 := treePow4_le (lo := lo) (hi := (lo + hi) / 2) (by omega)
    have ih2 := treePow4_le (lo := (lo + hi) / 2) (hi := hi) (by omega)
    have hcl : Nat.clog 2 (hi - lo) = Nat.clog 2 (hi - (lo + hi) / 2) + 1 := by
      rw [Nat.clog_of_two_le (by norm_num) (by omega)]
      congr 2
      omega
    have mono : Nat.clog 2 ((lo + hi) / 2 - lo) ≤ Nat.clog 2 (hi - (lo + hi) / 2) :=
      Nat.clog_mono_right _ (by omega)
    have sum4 := pow4_add_le ((lo + hi) / 2 - lo) (hi - (lo + hi) / 2)
    have e : (lo + hi) / 2 - lo + (hi - (lo + hi) / 2) = hi - lo := by omega
    rw [e] at sum4
    rw [hcl]
    generalize ((treeNodes lo ((lo + hi) / 2)).map fun A ↦ (A.2 - A.1) ^ 4).sum = S1 at ih1 ⊢
    generalize ((treeNodes ((lo + hi) / 2) hi).map fun A ↦ (A.2 - A.1) ^ 4).sum = S2 at ih2 ⊢
    generalize Nat.clog 2 ((lo + hi) / 2 - lo) = X1 at ih1 mono
    generalize Nat.clog 2 (hi - (lo + hi) / 2) = X at ih2 mono ⊢
    generalize (lo + hi) / 2 - lo = a at ih1 sum4
    generalize hi - (lo + hi) / 2 = b at ih2 sum4
    generalize hi - lo = B at sum4 ⊢
    have t1 : S1 ≤ (X + 1) * a ^ 4 := ih1.trans (Nat.mul_le_mul_right _ (by omega))
    have t3 : (X + 1) * (a ^ 4 + b ^ 4) ≤ (X + 1) * B ^ 4 := Nat.mul_le_mul_left _ sum4
    nlinarith
  · have e : hi = lo + 1 := by omega
    subst e
    rw [treeNodes_of_le hs]
    simp
termination_by hi - lo
decreasing_by all_goals omega

private theorem clog_le_log_add_one (b : ℕ) : Nat.clog 2 b ≤ Nat.log 2 b + 1 :=
  Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by norm_num) b).le

public theorem treeWeight_pattern_le {Δ b : ℕ} (lo : ℕ) (hb : 1 ≤ b) (hΔ : 1 ≤ Δ) :
    ((treeNodes lo (lo + b)).map fun A ↦ ((A.2 - A.1) * (4 * Δ + 1) + 1) ^ 4).sum ≤
      2592 * (Nat.log 2 b + 1) * Δ ^ 4 * b ^ 4 := by
  have step : ((treeNodes lo (lo + b)).map fun A ↦ ((A.2 - A.1) * (4 * Δ + 1) + 1) ^ 4).sum ≤
      ((treeNodes lo (lo + b)).map fun A ↦ 1296 * Δ ^ 4 * (A.2 - A.1) ^ 4).sum := by
    refine list_sum_map_le _ _ _ fun A hA ↦ ?_
    have hm := mem_treeNodes (by omega) hA
    have base : (A.2 - A.1) * (4 * Δ + 1) + 1 ≤ 6 * Δ * (A.2 - A.1) := by
      have hx : 1 ≤ A.2 - A.1 := by omega
      generalize A.2 - A.1 = x at hx ⊢
      nlinarith
    calc ((A.2 - A.1) * (4 * Δ + 1) + 1) ^ 4 ≤ (6 * Δ * (A.2 - A.1)) ^ 4 :=
          Nat.pow_le_pow_left base 4
      _ = 1296 * Δ ^ 4 * (A.2 - A.1) ^ 4 := by ring
  rw [List.sum_map_mul_left] at step
  have tp := treePow4_le (lo := lo) (hi := lo + b) (by omega)
  have e : lo + b - lo = b := by omega
  rw [e] at tp
  have cl := clog_le_log_add_one b
  have hl : Nat.clog 2 b + 1 ≤ 2 * (Nat.log 2 b + 1) := by omega
  calc _ ≤ 1296 * Δ ^ 4 * ((treeNodes lo (lo + b)).map fun A ↦ (A.2 - A.1) ^ 4).sum := step
    _ ≤ 1296 * Δ ^ 4 * ((Nat.clog 2 b + 1) * b ^ 4) := Nat.mul_le_mul_left _ tp
    _ ≤ 1296 * Δ ^ 4 * ((2 * (Nat.log 2 b + 1)) * b ^ 4) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hl)
    _ = 2592 * (Nat.log 2 b + 1) * Δ ^ 4 * b ^ 4 := by ring

section Classes

variable {n : ℕ} (L : StaticData74 n) {G : SimpleGraph (Fin n)} {Δ : ℕ}

public theorem projClass_card_le (point : Fin n → ℝ × ℝ) (hG : G = thresholdGraph point 1)
    (hc : G.Connected) (hclose : ∀ s, G.dist (L.rep (L.pieceOf s)) s ≤ Δ) {p : Fin L.count}
    {i0 : Fin L.B} (hi0 : i0 ∈ L.pieceBd p) {A : Finset (Fin L.B)} (hA : A ⊆ L.pieceBd p)
    (T : Finset (Fin n)) :
    (T.image (projKey L G Δ i0 A)).card ≤ (A.card * (4 * Δ + 1) + 1) ^ 4 := by
  classical
  subst hG
  have vc := unitThreshold_boundaryPattern_card_le point
    (fun j ↦ L.bdAt (A.equivFin.symm j)) (L.bdAt i0) Δ T
    (fun t _ i ↦ hc.preconnected _ _)
    (fun t _ i ↦ by
      have a1 := L.bd_dist_le hc hclose hi0 (hA (A.equivFin.symm i).2) t
      have a2 := L.bd_dist_le hc hclose (hA (A.equivFin.symm i).2) hi0 t
      show |(((thresholdGraph point 1).dist (L.bdAt (A.equivFin.symm i)) t : ℕ) : ℤ) -
        (((thresholdGraph point 1).dist (L.bdAt i0) t : ℕ) : ℤ)| ≤ 2 * (Δ : ℤ)
      rw [abs_le]
      constructor <;> omega)
  refine (Finset.card_le_card ?_).trans ((Finset.card_image_le
    (f := fun (P : Fin A.card → ℤ) (i : Fin L.B) ↦
      if h : i ∈ A then (P (A.equivFin ⟨i, h⟩) + 2 * (Δ : ℤ)).toNat else 0)).trans vc)
  intro y hy
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
  refine Finset.mem_image.mpr ⟨_, Finset.mem_image_of_mem _ ht, ?_⟩
  funext i
  by_cases hiA : i ∈ A
  · have a := L.classKey_add hc hclose hi0 (hA hiA) t
    have key : (((thresholdGraph point 1).dist (L.bdAt i) t : ℕ) : ℤ) -
        (((thresholdGraph point 1).dist (L.bdAt i0) t : ℕ) : ℤ) + 2 * (Δ : ℤ) =
        ((L.classKey (thresholdGraph point 1) Δ i0 i t : ℕ) : ℤ) := by
      omega
    simp only [projKey, hiA, ↓reduceDIte, ↓reduceIte, Equiv.symm_apply_apply]
    rw [key]
    simp
  · simp [projKey, hiA]

public theorem projClass_out_card_le (point : Fin n → ℝ × ℝ) (hG : G = thresholdGraph point 1)
    (hc : G.Connected) (hclose : ∀ s, G.dist (L.rep (L.pieceOf s)) s ≤ Δ) {p : Fin L.count}
    {i0 : Fin L.B} (hi0 : i0 ∈ L.pieceBd p) {A : Finset (Fin L.B)} (hA : A ⊆ L.pieceBd p) :
    ((Finset.univ.filter fun t ↦ L.pieceOf t ≠ p).image (projKey L G Δ i0 A)).card ≤
      (A.card * (4 * Δ + 1) + 1) ^ 4 :=
  projClass_card_le L point hG hc hclose hi0 hA _

variable (G Δ)

public theorem restrictKey_projKey {i0 : Fin L.B} {A A₁ : Finset (Fin L.B)} (h : A₁ ⊆ A)
    (t : Fin n) : restrictKey A₁ (projKey L G Δ i0 A t) = projKey L G Δ i0 A₁ t := by
  funext i
  by_cases h1 : i ∈ A₁
  · simp [restrictKey, projKey, h1, h h1]
  · simp [restrictKey, projKey, h1]

public theorem joinKey_projKey (i0 : Fin L.B) (A₁ A₂ : Finset (Fin L.B)) (t : Fin n) :
    joinKey A₁ (projKey L G Δ i0 A₁ t) (projKey L G Δ i0 A₂ t) =
      projKey L G Δ i0 (A₁ ∪ A₂) t := by
  funext i
  by_cases h1 : i ∈ A₁
  · simp [joinKey, projKey, h1]
  · by_cases h2 : i ∈ A₂ <;> simp [joinKey, projKey, h1, h2]

public theorem projKey_union_eq_iff (i0 : Fin L.B) (A₁ A₂ : Finset (Fin L.B)) (t t' : Fin n) :
    projKey L G Δ i0 (A₁ ∪ A₂) t = projKey L G Δ i0 (A₁ ∪ A₂) t' ↔
      projKey L G Δ i0 A₁ t = projKey L G Δ i0 A₁ t' ∧
        projKey L G Δ i0 A₂ t = projKey L G Δ i0 A₂ t' := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← restrictKey_projKey L G Δ Finset.subset_union_left t, h,
        restrictKey_projKey L G Δ Finset.subset_union_left t']
    · rw [← restrictKey_projKey L G Δ Finset.subset_union_right t, h,
        restrictKey_projKey L G Δ Finset.subset_union_right t']
  · rintro ⟨h1, h2⟩
    rw [← joinKey_projKey L, ← joinKey_projKey L, h1, h2]

public theorem image_restrictKey {i0 : Fin L.B} {A A₁ : Finset (Fin L.B)} (h : A₁ ⊆ A)
    (T : Finset (Fin n)) :
    (T.image (projKey L G Δ i0 A)).image (restrictKey A₁) = T.image (projKey L G Δ i0 A₁) := by
  rw [Finset.image_image]
  exact Finset.image_congr fun t _ ↦ restrictKey_projKey L G Δ h t

public theorem joinKey_restrictKey {i0 : Fin L.B} {A₁ A₂ : Finset (Fin L.B)}
    {T : Finset (Fin n)} {c : Fin L.B → ℕ} (hc : c ∈ T.image (projKey L G Δ i0 (A₁ ∪ A₂))) :
    joinKey A₁ (restrictKey A₁ c) (restrictKey A₂ c) = c := by
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hc
  rw [restrictKey_projKey L G Δ Finset.subset_union_left,
    restrictKey_projKey L G Δ Finset.subset_union_right, joinKey_projKey L]

public theorem childPair_injOn (i0 : Fin L.B) (A₁ A₂ : Finset (Fin L.B)) (T : Finset (Fin n)) :
    Set.InjOn (fun c ↦ (restrictKey A₁ c, restrictKey A₂ c))
      (T.image (projKey L G Δ i0 (A₁ ∪ A₂)) : Set (Fin L.B → ℕ)) := by
  intro c hc c' hc' h
  simp only [Prod.mk.injEq] at h
  rw [← joinKey_restrictKey L G Δ (Finset.mem_coe.mp hc),
    ← joinKey_restrictKey L G Δ (Finset.mem_coe.mp hc'), h.1, h.2]

end Classes

section Minimum

variable {n : ℕ} (L : StaticData74 n) (G : SimpleGraph (Fin n)) (Δ : ℕ)

public theorem classMin_congr (s : Fin n) (A : Finset (Fin L.B)) {c c' : Fin L.B → ℕ}
    (h : ∀ i ∈ A, c i = c' i) : classMin L G s A c = classMin L G s A c' := by
  unfold classMin
  split_ifs with hA
  · exact Finset.inf'_congr hA rfl fun i hi ↦ by rw [h i hi]
  · rfl

public theorem classMin_restrict (s : Fin n) (A : Finset (Fin L.B)) (c : Fin L.B → ℕ) :
    classMin L G s A (restrictKey A c) = classMin L G s A c :=
  classMin_congr L G s A fun i hi ↦ by simp [restrictKey, hi]

public theorem classMin_singleton (s : Fin n) (i : Fin L.B) (c : Fin L.B → ℕ) :
    classMin L G s {i} c = G.dist (L.bdAt i) s + c i := by
  simp [classMin]

public theorem classMin_union (s : Fin n) {A₁ A₂ : Finset (Fin L.B)} (h₁ : A₁.Nonempty)
    (h₂ : A₂.Nonempty) (c : Fin L.B → ℕ) :
    classMin L G s (A₁ ∪ A₂) c = min (classMin L G s A₁ c) (classMin L G s A₂ c) := by
  unfold classMin
  rw [dite_eq_left_of_eq_true (eq_true (h₁.mono Finset.subset_union_left)),
    dite_eq_left_of_eq_true (eq_true h₁), dite_eq_left_of_eq_true (eq_true h₂)]
  apply eq_of_forall_le_iff
  intro d
  simp only [Finset.le_inf'_iff, le_min_iff, Finset.mem_union]
  constructor
  · intro h
    exact ⟨fun i hi ↦ h i (Or.inl hi), fun i hi ↦ h i (Or.inr hi)⟩
  · rintro ⟨h1, h2⟩ i (hi | hi)
    · exact h1 i hi
    · exact h2 i hi

public theorem classMin_union_restrict (s : Fin n) {A₁ A₂ : Finset (Fin L.B)}
    (h₁ : A₁.Nonempty) (h₂ : A₂.Nonempty) (c : Fin L.B → ℕ) :
    classMin L G s (A₁ ∪ A₂) c =
      min (classMin L G s A₁ (restrictKey A₁ c)) (classMin L G s A₂ (restrictKey A₂ c)) := by
  rw [classMin_restrict L, classMin_restrict L, classMin_union L G s h₁ h₂]

public theorem bdMinKey_eq_classMin (i0 : Fin L.B) (s : Fin n) (A : Finset (Fin L.B))
    (t : Fin n) : bdMinKey L G Δ i0 s A t = classMin L G s A (projKey L G Δ i0 A t) := by
  unfold bdMinKey classMin
  split_ifs with hA
  · exact Finset.inf'_congr hA rfl fun i hi ↦ by simp [projKey, hi]
  · rfl

public theorem bdMinKey_congr (i0 : Fin L.B) (s : Fin n) (A : Finset (Fin L.B)) {t t' : Fin n}
    (h : projKey L G Δ i0 A t = projKey L G Δ i0 A t') :
    bdMinKey L G Δ i0 s A t = bdMinKey L G Δ i0 s A t' := by
  rw [bdMinKey_eq_classMin L, bdMinKey_eq_classMin L, h]

public theorem bdMinKey_union (i0 : Fin L.B) (s : Fin n) {A₁ A₂ : Finset (Fin L.B)}
    (h₁ : A₁.Nonempty) (h₂ : A₂.Nonempty) (t : Fin n) :
    bdMinKey L G Δ i0 s (A₁ ∪ A₂) t =
      min (bdMinKey L G Δ i0 s A₁ t) (bdMinKey L G Δ i0 s A₂ t) := by
  rw [bdMinKey_eq_classMin L, bdMinKey_eq_classMin L, bdMinKey_eq_classMin L,
    classMin_union_restrict L G s h₁ h₂, restrictKey_projKey L G Δ Finset.subset_union_left,
    restrictKey_projKey L G Δ Finset.subset_union_right]

public theorem treeMin_eq (s : Fin n) {lo hi : ℕ} (hB : hi ≤ L.B)
    (c : Fin L.B → ℕ) : treeMin L G s lo hi c = classMin L G s (ivl L.B lo hi) c := by
  by_cases hs : lo + 1 < hi
  · rw [treeMin, dite_eq_left_of_eq_true (eq_true hs)]
    rw [treeMin_eq s (lo := lo) (hi := (lo + hi) / 2) (by omega),
      treeMin_eq s (lo := (lo + hi) / 2) (hi := hi) hB]
    rw [← classMin_union_restrict L G s (ivl_nonempty (by omega) (by omega))
      (ivl_nonempty (by omega) (by omega)), ivl_union (by omega) (by omega)]
  · rw [treeMin, dite_eq_right_of_eq_false (eq_false hs)]
termination_by hi - lo
decreasing_by all_goals omega

variable {G Δ}

public theorem viaBd_eq_shared (hc : G.Connected)
    (hclose : ∀ s, G.dist (L.rep (L.pieceOf s)) s ≤ Δ) {p : Fin L.count} {i0 : Fin L.B}
    (hi0 : i0 ∈ L.pieceBd p) (c : ℕ) (s t : Fin n) :
    L.viaBd G p c s t =
      min c (G.dist (L.bdAt i0) t + bdMinKey L G Δ i0 s (L.pieceBd p) t - 2 * Δ) := by
  have ne : (L.pieceBd p).Nonempty := ⟨i0, hi0⟩
  set f1 : Fin L.B → ℕ := fun i ↦ G.dist (L.bdAt i) s + L.classKey G Δ i0 i t with hf1
  set f2 : Fin L.B → ℕ := fun i ↦ G.dist (L.bdAt i) s + G.dist (L.bdAt i) t with hf2
  have key : G.dist (L.bdAt i0) t + bdMinKey L G Δ i0 s (L.pieceBd p) t - 2 * Δ =
      (L.pieceBd p).inf' ne f2 := by
    have e1 : bdMinKey L G Δ i0 s (L.pieceBd p) t = (L.pieceBd p).inf' ne f1 := by
      unfold bdMinKey
      rw [dite_eq_left_of_eq_true (eq_true ne)]
    rw [e1]
    obtain ⟨i, hi, hie⟩ := Finset.exists_mem_eq_inf' ne f1
    obtain ⟨j, hj, hje⟩ := Finset.exists_mem_eq_inf' ne f2
    have l1 : (L.pieceBd p).inf' ne f1 ≤ f1 j := Finset.inf'_le f1 hj
    have l2 : (L.pieceBd p).inf' ne f2 ≤ f2 i := Finset.inf'_le f2 hi
    rw [hie] at l1 ⊢
    rw [hje] at l2 ⊢
    have ai := L.classKey_add hc hclose hi0 hi t
    have aj := L.classKey_add hc hclose hi0 hj t
    simp only [hf1, hf2] at l1 l2 ⊢
    omega
  unfold StaticData74.viaBd
  rw [key, fold_min_eq _ ne]

public theorem pieceBd_eq_ivl (hs : Monotone (L.pieceOf ∘ L.bdAt)) (p : Fin L.count) :
    L.pieceBd p = ivl L.B (L.pieceBdStart p) (L.pieceBdStart p + L.pieceBdCount p) := by
  ext i
  rw [L.mem_pieceBd_iff hs, mem_ivl]

public theorem viaBd_eq_tree (hc : G.Connected)
    (hclose : ∀ s, G.dist (L.rep (L.pieceOf s)) s ≤ Δ) (hs : Monotone (L.pieceOf ∘ L.bdAt))
    {p : Fin L.count} {i0 : Fin L.B} (hi0 : i0 ∈ L.pieceBd p) (c : ℕ) (s t : Fin n) :
    L.viaBd G p c s t =
      min c (G.dist (L.bdAt i0) t + treeMin L G s (L.pieceBdStart p)
        (L.pieceBdStart p + L.pieceBdCount p) (projKey L G Δ i0 (L.pieceBd p) t) - 2 * Δ) := by
  rw [viaBd_eq_shared L hc hclose hi0, bdMinKey_eq_classMin L,
    treeMin_eq L G s (L.ccBdEnd_le p), ← pieceBd_eq_ivl L hs]

public theorem early_cap_wrong : ¬ ∀ N Δ X : ℕ, min N X - 2 * Δ = min N (X - 2 * Δ) := by
  intro h
  have := h 1 1 3
  norm_num at this

public theorem sup_shared_eq (hc : G.Connected)
    (hclose : ∀ s, G.dist (L.rep (L.pieceOf s)) s ≤ Δ) {p : Fin L.count} {i0 : Fin L.B}
    (hi0 : i0 ∈ L.pieceBd p) (c : ℕ) (s : Fin n) (R : Finset (Fin n)) :
    (R.sup fun r ↦ sharedVal L G Δ p c i0 s r) = R.sup fun r ↦ L.viaBd G p c s r :=
  Finset.sup_congr rfl fun r _ ↦ (viaBd_eq_shared L hc hclose hi0 c s r).symm

public theorem sup_shared_empty {p : Fin L.count} (c : ℕ) (i0 : Fin L.B) (s : Fin n) :
    ((∅ : Finset (Fin n)).sup fun r ↦ sharedVal L G Δ p c i0 s r) = 0 :=
  Finset.sup_empty

public theorem smallEccShared_eq (hc : G.Connected)
    (hclose : ∀ s, G.dist (L.rep (L.pieceOf s)) s ≤ Δ) {p : Fin L.count} {i0 : Fin L.B}
    (hi0 : i0 ∈ L.pieceBd p) (c : ℕ) (R : Finset (Fin n)) (s : Fin n) :
    smallEccShared L G Δ p c i0 R s = L.smallEcc G p c R s := by
  unfold smallEccShared StaticData74.smallEcc
  rw [sup_shared_eq L hc hclose hi0]

public theorem ecc_eq_smallEccShared (hc : G.Connected)
    (hcl : ∀ s, s ∉ L.bd → ∀ w, G.Adj s w → L.pieceOf w = L.pieceOf s)
    (hclose : ∀ s, G.dist (L.rep (L.pieceOf s)) s ≤ Δ) {p : Fin L.count} {c : ℕ}
    (hcn : n ≤ c) {i0 : Fin L.B} (hi0 : i0 ∈ L.pieceBd p) {R : Finset (Fin n)}
    (hR : L.RepCover G Δ p i0 R) {s : Fin n} (hs : L.pieceOf s = p) :
    StaticData74.ecc G s = smallEccShared L G Δ p c i0 R s := by
  rw [smallEccShared_eq L hc hclose hi0, L.ecc_eq_smallEcc hc hcl hclose hcn hi0 hR hs]

end Minimum

section ClassSum

variable {n : ℕ} (L : StaticData74 n) {G : SimpleGraph (Fin n)} {Δ : ℕ}

public theorem treeClassSum_le (point : Fin n → ℝ × ℝ) (hG : G = thresholdGraph point 1)
    (hc : G.Connected) (hclose : ∀ s, G.dist (L.rep (L.pieceOf s)) s ≤ Δ)
    (hs : Monotone (L.pieceOf ∘ L.bdAt)) (hΔ : 1 ≤ Δ) {p : Fin L.count} {i0 : Fin L.B}
    (hi0 : i0 ∈ L.pieceBd p) (T : Finset (Fin n)) :
    treeClassSum L G Δ i0 T (L.pieceBdStart p) (L.pieceBdStart p + L.pieceBdCount p) ≤
      2592 * (Nat.log 2 (L.pieceBdCount p) + 1) * Δ ^ 4 * L.pieceBdCount p ^ 4 := by
  have pos : 1 ≤ L.pieceBdCount p := Finset.card_pos.mpr ⟨i0, hi0⟩
  refine le_trans (list_sum_map_le _ _
    (fun A ↦ ((A.2 - A.1) * (4 * Δ + 1) + 1) ^ 4) fun A hA ↦ ?_)
    (treeWeight_pattern_le _ pos hΔ)
  have hm := mem_treeNodes (by omega) hA
  have sub : ivl L.B A.1 A.2 ⊆ L.pieceBd p := by
    rw [pieceBd_eq_ivl L hs]
    exact ivl_subset hm.1 hm.2.2
  refine (projClass_card_le L point hG hc hclose hi0 sub T).trans ?_
  have := card_ivl_le L.B A.1 A.2
  exact Nat.pow_le_pow_left (by nlinarith) 4

end ClassSum

public theorem smallPieceCost37_le {c k b N ℓ π S Δ : ℕ} (hb1 : 1 ≤ b) (hbk : b ≤ k)
    (hk : k < Δ ^ 2) (hbΔ : b < Δ) (hπ : π ≤ (b * (4 * Δ + 1) + 1) ^ 4)
    (hS : S ≤ 2592 * (Nat.log 2 b + 1) * Δ ^ 4 * b ^ 4) :
    smallPieceCost37 c k b N ℓ π S ≤
      c * (2 * Δ ^ 4 * k + b * N * ℓ + 3217 * (Nat.log 2 Δ + 1) * Δ ^ 8 * k) := by
  have hk2 : k ^ 2 ≤ Δ ^ 4 := by
    have := Nat.pow_le_pow_left hk.le 2
    rw [← pow_mul] at this
    simpa using this
  have h3 : k ^ 3 ≤ Δ ^ 4 * k := by
    calc k ^ 3 = k ^ 2 * k := by ring
      _ ≤ Δ ^ 4 * k := Nat.mul_le_mul_right k hk2
  have hkbk : k * b * k ≤ Δ ^ 4 * k :=
    calc k * b * k ≤ k * k * k := Nat.mul_le_mul_right k (Nat.mul_le_mul_left k hbk)
      _ = k ^ 3 := by ring
      _ ≤ Δ ^ 4 * k := h3
  have hlog : Nat.log 2 b ≤ Nat.log 2 Δ := Nat.log_mono_right hbΔ.le
  have hb4 : b ^ 4 ≤ Δ ^ 4 := Nat.pow_le_pow_left hbΔ.le 4
  have hS' : S ≤ 2592 * ((Nat.log 2 Δ + 1) * Δ ^ 8) :=
    calc S ≤ 2592 * (Nat.log 2 b + 1) * Δ ^ 4 * b ^ 4 := hS
      _ ≤ 2592 * (Nat.log 2 Δ + 1) * Δ ^ 4 * Δ ^ 4 :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))) hb4
      _ = 2592 * ((Nat.log 2 Δ + 1) * Δ ^ 8) := by ring
  have hπ' : π ≤ 625 * ((Nat.log 2 Δ + 1) * Δ ^ 8) :=
    calc π ≤ 625 * Δ ^ 8 := hπ.trans (pattern35_le hb1 hbΔ)
      _ ≤ 625 * ((Nat.log 2 Δ + 1) * Δ ^ 8) :=
          Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
  have hSπ : k * (S + π) ≤ 3217 * (Nat.log 2 Δ + 1) * Δ ^ 8 * k := by
    calc k * (S + π) ≤ k * (3217 * ((Nat.log 2 Δ + 1) * Δ ^ 8)) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 3217 * (Nat.log 2 Δ + 1) * Δ ^ 8 * k := by ring
  unfold smallPieceCost37
  calc c * k ^ 3 + c * b * N * ℓ + c * k * b * k + c * k * (S + π)
      = c * (k ^ 3 + b * N * ℓ + k * b * k + k * (S + π)) := by ring
    _ ≤ c * (Δ ^ 4 * k + b * N * ℓ + Δ ^ 4 * k + 3217 * (Nat.log 2 Δ + 1) * Δ ^ 8 * k) := by
        apply Nat.mul_le_mul_left
        omega
    _ = c * (2 * Δ ^ 4 * k + b * N * ℓ + 3217 * (Nat.log 2 Δ + 1) * Δ ^ 8 * k) := by ring

public theorem sum_smallPieceCost37_le {n : ℕ} (L : StaticData74 n)
    (inj : Function.Injective L.bdAt)
    (rep_bd : ∀ p, L.rep p ∈ L.bd) (rep_mem : ∀ p, L.pieceOf (L.rep p) = p) {c ℓ Δ : ℕ}
    (π S : Fin L.count → ℕ)
    (hπ : ∀ p, Small35 L Δ p → π p ≤ ((L.pieceBd p).card * (4 * Δ + 1) + 1) ^ 4)
    (hS : ∀ p, Small35 L Δ p →
      S p ≤ 2592 * (Nat.log 2 (L.pieceBd p).card + 1) * Δ ^ 4 * (L.pieceBd p).card ^ 4) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin L.count ↦ Small35 L Δ p),
        smallPieceCost37 c (L.piece p).card (L.pieceBd p).card n ℓ (π p) (S p) ≤
      c * (2 * Δ ^ 4 * n + L.B * n * ℓ + 3217 * (Nat.log 2 Δ + 1) * Δ ^ 8 * n) := by
  calc _ ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin L.count ↦ Small35 L Δ p),
          (c * (2 * Δ ^ 4 + 3217 * (Nat.log 2 Δ + 1) * Δ ^ 8) * (L.piece p).card +
            c * (n * ℓ) * (L.pieceBd p).card) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have small := (Finset.mem_filter.mp hp).2
        have pos : 1 ≤ (L.pieceBd p).card :=
          Finset.card_pos.mpr (L.pieceBd_nonempty rep_bd rep_mem p)
        obtain ⟨hk, hb⟩ := small
        rw [L.pieceBdCount_eq] at hb
        exact (smallPieceCost37_le pos (L.card_pieceBd_le inj p) hk hb
          (hπ p ⟨hk, hb⟩) (hS p ⟨hk, hb⟩)).trans (le_of_eq (by ring))
    _ ≤ ∑ p, (c * (2 * Δ ^ 4 + 3217 * (Nat.log 2 Δ + 1) * Δ ^ 8) * (L.piece p).card +
          c * (n * ℓ) * (L.pieceBd p).card) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = c * (2 * Δ ^ 4 + 3217 * (Nat.log 2 Δ + 1) * Δ ^ 8) * n + c * (n * ℓ) * L.B := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, L.sum_card_piece,
          L.sum_card_pieceBd]
    _ = c * (2 * Δ ^ 4 * n + L.B * n * ℓ + 3217 * (Nat.log 2 Δ + 1) * Δ ^ 8 * n) := by ring

public theorem sum_smallPieceCost37_le_static {w : ℕ} {m : Mem w} {n : ℕ}
    {ctx : Section74Context n} {L : StaticData74 n} (h : Static74 m ctx L) {c ℓ : ℕ}
    (i0 : Fin L.count → Fin L.B) (hi0 : ∀ p, i0 p ∈ L.pieceBd p)
    (T : Fin L.count → Finset (Fin n)) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin L.count ↦ Small35 L ctx.Δ p),
        smallPieceCost37 c (L.piece p).card (L.pieceBd p).card n ℓ
          ((T p).image (projKey L ctx.graph ctx.Δ (i0 p) (L.pieceBd p))).card
          (treeClassSum L ctx.graph ctx.Δ (i0 p) (T p) (L.pieceBdStart p)
            (L.pieceBdStart p + L.pieceBdCount p)) ≤
      c * (2 * ctx.Δ ^ 4 * n + L.B * n * ℓ + 3217 * (Nat.log 2 ctx.Δ + 1) * ctx.Δ ^ 8 * n) := by
  obtain ⟨hc, -, hclose⟩ := h.small_hyps
  have hv := h.valid
  refine sum_smallPieceCost37_le L hv.bd_inj hv.rep_bd hv.rep_mem _ _
    (fun p _ ↦ projClass_card_le L ctx.point rfl hc hclose (hi0 p) subset_rfl (T p))
    (fun p small ↦ ?_)
  have pos : 1 ≤ L.pieceBdCount p := Finset.card_pos.mpr ⟨i0 p, hi0 p⟩
  have hΔ : 1 ≤ ctx.Δ := by
    have := small.2
    omega
  rw [← L.pieceBdCount_eq]
  exact treeClassSum_le L ctx.point rfl hc hclose hv.bd_sorted hΔ (hi0 p) (T p)

end BeyondImp037SmallPattern

#print axioms BeyondImp037SmallPattern.mem_ivl
#print axioms BeyondImp037SmallPattern.ivl_union
#print axioms BeyondImp037SmallPattern.card_ivl_le
#print axioms BeyondImp037SmallPattern.mem_treeNodes
#print axioms BeyondImp037SmallPattern.treePow4_le
#print axioms BeyondImp037SmallPattern.treeWeight_pattern_le
#print axioms BeyondImp037SmallPattern.projClass_card_le
#print axioms BeyondImp037SmallPattern.projClass_out_card_le
#print axioms BeyondImp037SmallPattern.restrictKey_projKey
#print axioms BeyondImp037SmallPattern.joinKey_projKey
#print axioms BeyondImp037SmallPattern.projKey_union_eq_iff
#print axioms BeyondImp037SmallPattern.image_restrictKey
#print axioms BeyondImp037SmallPattern.joinKey_restrictKey
#print axioms BeyondImp037SmallPattern.childPair_injOn
#print axioms BeyondImp037SmallPattern.classMin_congr
#print axioms BeyondImp037SmallPattern.classMin_singleton
#print axioms BeyondImp037SmallPattern.classMin_union
#print axioms BeyondImp037SmallPattern.classMin_union_restrict
#print axioms BeyondImp037SmallPattern.bdMinKey_eq_classMin
#print axioms BeyondImp037SmallPattern.bdMinKey_congr
#print axioms BeyondImp037SmallPattern.bdMinKey_union
#print axioms BeyondImp037SmallPattern.treeMin_eq
#print axioms BeyondImp037SmallPattern.viaBd_eq_shared
#print axioms BeyondImp037SmallPattern.pieceBd_eq_ivl
#print axioms BeyondImp037SmallPattern.viaBd_eq_tree
#print axioms BeyondImp037SmallPattern.early_cap_wrong
#print axioms BeyondImp037SmallPattern.sup_shared_eq
#print axioms BeyondImp037SmallPattern.sup_shared_empty
#print axioms BeyondImp037SmallPattern.smallEccShared_eq
#print axioms BeyondImp037SmallPattern.ecc_eq_smallEccShared
#print axioms BeyondImp037SmallPattern.treeClassSum_le
#print axioms BeyondImp037SmallPattern.smallPieceCost37_le
#print axioms BeyondImp037SmallPattern.sum_smallPieceCost37_le
#print axioms BeyondImp037SmallPattern.sum_smallPieceCost37_le_static
