module

public import Ldd74LogicAudit

namespace BaselineAudit
open UDG.Ram

open Finset

private theorem mem_iff_lt_card_of_down {B : ℕ} {A : Finset (Fin B)}
    (down : ∀ i j : Fin B, j ≤ i → i ∈ A → j ∈ A) (i : Fin B) : i ∈ A ↔ (i : ℕ) < A.card := by
  constructor
  · intro hi
    have sub : Finset.Iic i ⊆ A := fun j hj ↦ down i j (Finset.mem_Iic.mp hj) hi
    have := Finset.card_le_card sub
    rw [Fin.card_Iic] at this
    omega
  · intro lt
    by_contra hi
    have sub : A ⊆ Finset.Iio i := fun j hj ↦
      Finset.mem_Iio.mpr (lt_of_not_ge fun hij ↦ hi (down j i hij hj))
    have := Finset.card_le_card sub
    rw [Fin.card_Iio] at this
    omega

namespace StaticData74

variable {n : ℕ} (L : StaticData74 n)

@[expose] public def pieceBd (p : Fin L.count) : Finset (Fin L.B) :=
  Finset.univ.filter fun i ↦ L.pieceOf (L.bdAt i) = p

@[expose] public noncomputable def viaBd (G : SimpleGraph (Fin n)) (p : Fin L.count) (c : ℕ)
    (s t : Fin n) : ℕ :=
  (L.pieceBd p).fold min c fun i ↦ G.dist (L.bdAt i) s + G.dist (L.bdAt i) t

@[expose] public noncomputable def inDist (G : SimpleGraph (Fin n)) (p : Fin L.count)
    (s t : Fin n) : ℕ :=
  seedDist (remGraph G (L.piece p)) {s} n t

@[expose] public noncomputable def classKey (G : SimpleGraph (Fin n)) (Δ : ℕ) (i0 i : Fin L.B)
    (t : Fin n) : ℕ :=
  G.dist (L.bdAt i) t + 2 * Δ - G.dist (L.bdAt i0) t

@[expose] public def RepCover (G : SimpleGraph (Fin n)) (Δ : ℕ) (p : Fin L.count) (i0 : Fin L.B)
    (R : Finset (Fin n)) : Prop :=
  (∀ r ∈ R, L.pieceOf r ≠ p) ∧
    ∀ t, L.pieceOf t ≠ p → ∃ r ∈ R,
      (∀ i ∈ L.pieceBd p, L.classKey G Δ i0 i r = L.classKey G Δ i0 i t) ∧
        G.dist (L.bdAt i0) t ≤ G.dist (L.bdAt i0) r

@[expose] public noncomputable def classCount (G : SimpleGraph (Fin n)) (Δ : ℕ)
    (p : Fin L.count) (i0 : Fin L.B) : ℕ :=
  open Classical in
  ((Finset.univ.filter fun t ↦ L.pieceOf t ≠ p).image
    fun t (i : L.pieceBd p) ↦ L.classKey G Δ i0 i t).card

@[expose] public noncomputable def smallEcc (G : SimpleGraph (Fin n)) (p : Fin L.count) (c : ℕ)
    (R : Finset (Fin n)) (s : Fin n) : ℕ :=
  max (R.sup fun r ↦ L.viaBd G p c s r)
    ((L.piece p).sup fun t ↦ min (L.inDist G p s t) (L.viaBd G p c s t))

@[expose] public noncomputable def pieceEccMax (G : SimpleGraph (Fin n)) (p : Fin L.count) : ℕ :=
  (L.piece p).sup (ecc G)

@[expose] public noncomputable def smallEccMax (G : SimpleGraph (Fin n)) (Δ : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Fin L.count ↦ ¬ Δ ^ 2 ≤ (L.piece p).card).sup (L.pieceEccMax G)

@[expose] public noncomputable def largeEccMax (G : SimpleGraph (Fin n)) (Δ : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Fin L.count ↦
    Δ ^ 2 ≤ (L.piece p).card ∧ L.E G < L.eP G p + Δ).sup (L.pieceEccMax G)

end StaticData74

@[expose] public def smallPieceCost (c P m N ℓ π : ℕ) : ℕ :=
  c * P ^ 3 + c * m * N * ℓ + c * P * m * (π + P)

namespace StaticData74

variable {n : ℕ} (L : StaticData74 n)

public theorem pieceBdCount_eq (p : Fin L.count) : L.pieceBdCount p = (L.pieceBd p).card := rfl

public theorem mem_pieceBd {p : Fin L.count} {i : Fin L.B} :
    i ∈ L.pieceBd p ↔ L.pieceOf (L.bdAt i) = p := by
  simp [pieceBd]

public theorem mem_pieceBd_iff (hs : Monotone (L.pieceOf ∘ L.bdAt)) {p : Fin L.count}
    {i : Fin L.B} :
    i ∈ L.pieceBd p ↔ L.pieceBdStart p ≤ i ∧ (i : ℕ) < L.pieceBdStart p + L.pieceBdCount p := by
  have dlt : ∀ a b : Fin L.B, b ≤ a →
      a ∈ Finset.univ.filter (fun j : Fin L.B ↦ L.pieceOf (L.bdAt j) < p) →
      b ∈ Finset.univ.filter (fun j : Fin L.B ↦ L.pieceOf (L.bdAt j) < p) := by
    intro a b hab ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact lt_of_le_of_lt (hs hab) ha
  have dle : ∀ a b : Fin L.B, b ≤ a →
      a ∈ Finset.univ.filter (fun j : Fin L.B ↦ L.pieceOf (L.bdAt j) ≤ p) →
      b ∈ Finset.univ.filter (fun j : Fin L.B ↦ L.pieceOf (L.bdAt j) ≤ p) := by
    intro a b hab ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact le_trans (hs hab) ha
  have split : Finset.univ.filter (fun j : Fin L.B ↦ L.pieceOf (L.bdAt j) ≤ p) =
      Finset.univ.filter (fun j : Fin L.B ↦ L.pieceOf (L.bdAt j) < p) ∪ L.pieceBd p := by
    ext j
    simp [pieceBd, le_iff_lt_or_eq]
  have disj : Disjoint (Finset.univ.filter (fun j : Fin L.B ↦ L.pieceOf (L.bdAt j) < p))
      (L.pieceBd p) :=
    Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ (ne_of_lt h1) h2
  have cle : (Finset.univ.filter (fun j : Fin L.B ↦ L.pieceOf (L.bdAt j) ≤ p)).card =
      L.pieceBdStart p + L.pieceBdCount p := by
    rw [split, Finset.card_union_of_disjoint disj]
    rfl
  have e1 := mem_iff_lt_card_of_down dlt i
  have e2 := mem_iff_lt_card_of_down dle i
  rw [cle] at e2
  change _ ↔ (i : ℕ) < L.pieceBdStart p at e1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at e1 e2
  rw [L.mem_pieceBd]
  constructor
  · intro h
    refine ⟨?_, e2.mp h.le⟩
    by_contra hc
    exact (ne_of_lt (e1.mpr (by omega))) h
  · rintro ⟨h1, h2⟩
    have a := e2.mpr h2
    have b : ¬ L.pieceOf (L.bdAt i) < p := fun hh ↦ by have := e1.mp hh; omega
    exact le_antisymm a (not_lt.mp b)

public theorem rep_mem_pieceBd (rep_bd : ∀ p, L.rep p ∈ L.bd)
    (rep_mem : ∀ p, L.pieceOf (L.rep p) = p) (p : Fin L.count) :
    ∃ i ∈ L.pieceBd p, L.bdAt i = L.rep p := by
  obtain ⟨i, hi⟩ := (L.mem_bd).mp (rep_bd p)
  exact ⟨i, (L.mem_pieceBd).mpr (by rw [hi, rep_mem]), hi⟩

public theorem pieceBd_nonempty (rep_bd : ∀ p, L.rep p ∈ L.bd)
    (rep_mem : ∀ p, L.pieceOf (L.rep p) = p) (p : Fin L.count) : (L.pieceBd p).Nonempty := by
  obtain ⟨i, hi, -⟩ := L.rep_mem_pieceBd rep_bd rep_mem p
  exact ⟨i, hi⟩

public theorem exists_first_pieceBd (hs : Monotone (L.pieceOf ∘ L.bdAt))
    (rep_bd : ∀ p, L.rep p ∈ L.bd) (rep_mem : ∀ p, L.pieceOf (L.rep p) = p)
    (p : Fin L.count) : ∃ i0 : Fin L.B, (i0 : ℕ) = L.pieceBdStart p ∧ i0 ∈ L.pieceBd p := by
  obtain ⟨i, hi⟩ := L.pieceBd_nonempty rep_bd rep_mem p
  have h := (L.mem_pieceBd_iff hs).mp hi
  have pos : 0 < L.pieceBdCount p := Finset.card_pos.mpr ⟨i, hi⟩
  refine ⟨⟨L.pieceBdStart p, by omega⟩, rfl, (L.mem_pieceBd_iff hs).mpr ⟨le_rfl, ?_⟩⟩
  simp only
  omega

public theorem card_pieceBd_le (inj : Function.Injective L.bdAt) (p : Fin L.count) :
    (L.pieceBd p).card ≤ (L.piece p).card :=
  Finset.card_le_card_of_injOn L.bdAt
    (fun i hi ↦ by
      simp only [Finset.mem_coe, pieceBd, piece, Finset.mem_filter, Finset.mem_univ,
        true_and] at hi ⊢
      exact hi)
    (fun _ _ _ _ h ↦ inj h)

public theorem sum_card_piece : ∑ p, (L.piece p).card = n := by
  have := Finset.card_eq_sum_card_fiberwise (f := L.pieceOf) (s := Finset.univ)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))
  simpa [piece] using this.symm

public theorem sum_card_pieceBd : ∑ p, (L.pieceBd p).card = L.B := by
  have := Finset.card_eq_sum_card_fiberwise (f := fun i ↦ L.pieceOf (L.bdAt i))
    (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))
  simpa [pieceBd] using this.symm

variable {G : SimpleGraph (Fin n)}

public theorem le_viaBd {p : Fin L.count} {c d : ℕ} {s t : Fin n} :
    d ≤ L.viaBd G p c s t ↔
      d ≤ c ∧ ∀ i ∈ L.pieceBd p, d ≤ G.dist (L.bdAt i) s + G.dist (L.bdAt i) t :=
  Finset.le_fold_min d

public theorem viaBd_le {p : Fin L.count} {c d : ℕ} {s t : Fin n} :
    L.viaBd G p c s t ≤ d ↔
      c ≤ d ∨ ∃ i ∈ L.pieceBd p, G.dist (L.bdAt i) s + G.dist (L.bdAt i) t ≤ d :=
  Finset.fold_min_le d

public theorem dist_lt_of_connected (hc : G.Connected) (u v : Fin n) : G.dist u v < n := by
  obtain ⟨w, path, len⟩ := hc.exists_path_of_dist u v
  have := path.length_lt
  simp only [Fintype.card_fin] at this
  omega

public theorem inDist_of_reachable {p : Fin L.count} {s t : Fin n}
    (hr : (remGraph G (L.piece p)).Reachable s t) :
    L.inDist G p s t = (remGraph G (L.piece p)).dist s t :=
  seedDist_singleton_eq_dist_of_le hr (by omega)

public theorem inDist_of_not_reachable {p : Fin L.count} {s t : Fin n}
    (hr : ¬ (remGraph G (L.piece p)).Reachable s t) : L.inDist G p s t = n := by
  unfold inDist
  apply seedDist_eq_of_not_reached
  rintro ⟨s', hs', le⟩
  rw [Set.mem_singleton_iff] at hs'
  subst hs'
  rw [SimpleGraph.edist_eq_top_of_not_reachable hr] at le
  exact absurd le (by simp)

public theorem dist_le_bd_sum (hc : G.Connected) (i : Fin L.B) (s t : Fin n) :
    G.dist s t ≤ G.dist (L.bdAt i) s + G.dist (L.bdAt i) t := by
  have := hc.dist_triangle (u := s) (v := L.bdAt i) (w := t)
  rwa [SimpleGraph.dist_comm (u := s) (v := L.bdAt i)] at this

public theorem walk_split (hc : G.Connected)
    (hcl : ∀ s, s ∉ L.bd → ∀ w, G.Adj s w → L.pieceOf w = L.pieceOf s) (p : Fin L.count)
    {s t : Fin n} (w : G.Walk s t) (hs : L.pieceOf s = p) :
    (∃ i ∈ L.pieceBd p, G.dist (L.bdAt i) s + G.dist (L.bdAt i) t ≤ w.length) ∨
      (L.pieceOf t = p ∧ ∃ w' : (remGraph G (L.piece p)).Walk s t, w'.length = w.length) := by
  revert hs
  induction w with
  | nil => exact fun hs ↦ Or.inr ⟨hs, .nil, rfl⟩
  | @cons a u b h w ih =>
    intro hs
    by_cases hb : a ∈ L.bd
    · obtain ⟨i, hi⟩ := (L.mem_bd).mp hb
      refine Or.inl ⟨i, (L.mem_pieceBd).mpr (by rw [hi, hs]), ?_⟩
      rw [hi, SimpleGraph.dist_self, zero_add]
      exact SimpleGraph.dist_le _
    · have hu : L.pieceOf u = p := (hcl a hb u h).trans hs
      rcases ih hu with ⟨i, hi, le⟩ | ⟨ht, w', len⟩
      · refine Or.inl ⟨i, hi, ?_⟩
        have tri : G.dist (L.bdAt i) a ≤ G.dist (L.bdAt i) u + G.dist u a := hc.dist_triangle
        have one : G.dist u a = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h.symm
        rw [SimpleGraph.Walk.length_cons]
        omega
      · refine Or.inr ⟨ht, .cons (remGraph_adj.mpr ⟨h, (L.mem_piece).mpr hs,
          (L.mem_piece).mpr hu⟩) w', ?_⟩
        simp [len]

public theorem exists_bd_le_of_out (hc : G.Connected)
    (hcl : ∀ s, s ∉ L.bd → ∀ w, G.Adj s w → L.pieceOf w = L.pieceOf s) {p : Fin L.count}
    {s t : Fin n} (hs : L.pieceOf s = p) (ht : L.pieceOf t ≠ p) :
    ∃ i ∈ L.pieceBd p, G.dist (L.bdAt i) s + G.dist (L.bdAt i) t ≤ G.dist s t := by
  obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist s t
  rcases L.walk_split hc hcl p w hs with ⟨i, hi, le⟩ | ⟨ht', -⟩
  · exact ⟨i, hi, hw ▸ le⟩
  · exact absurd ht' ht

public theorem dist_eq_viaBd (hc : G.Connected)
    (hcl : ∀ s, s ∉ L.bd → ∀ w, G.Adj s w → L.pieceOf w = L.pieceOf s) {p : Fin L.count}
    {c : ℕ} (hcn : n ≤ c) {s t : Fin n} (hs : L.pieceOf s = p) (ht : L.pieceOf t ≠ p) :
    G.dist s t = L.viaBd G p c s t := by
  apply le_antisymm
  · exact (L.le_viaBd).mpr ⟨((dist_lt_of_connected hc s t).le.trans hcn),
      fun i _ ↦ L.dist_le_bd_sum hc i s t⟩
  · obtain ⟨i, hi, le⟩ := L.exists_bd_le_of_out hc hcl hs ht
    exact (L.viaBd_le).mpr (Or.inr ⟨i, hi, le⟩)

public theorem dist_eq_min_inDist_viaBd (hc : G.Connected)
    (hcl : ∀ s, s ∉ L.bd → ∀ w, G.Adj s w → L.pieceOf w = L.pieceOf s) {p : Fin L.count}
    {c : ℕ} (hcn : n ≤ c) {s t : Fin n} (hs : L.pieceOf s = p) :
    G.dist s t = min (L.inDist G p s t) (L.viaBd G p c s t) := by
  obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist s t
  have dlt := dist_lt_of_connected hc s t
  have lower : G.dist s t ≤ L.viaBd G p c s t :=
    (L.le_viaBd).mpr ⟨dlt.le.trans hcn, fun i _ ↦ L.dist_le_bd_sum hc i s t⟩
  have inLower : G.dist s t ≤ L.inDist G p s t := by
    by_cases hr : (remGraph G (L.piece p)).Reachable s t
    · rw [L.inDist_of_reachable hr]
      exact hr.dist_anti (remGraph_le G _)
    · rw [L.inDist_of_not_reachable hr]
      exact dlt.le
  rcases L.walk_split hc hcl p w hs with ⟨i, hi, le⟩ | ⟨-, w', len⟩
  · have : L.viaBd G p c s t ≤ G.dist s t := (L.viaBd_le).mpr (Or.inr ⟨i, hi, hw ▸ le⟩)
    omega
  · have hr : (remGraph G (L.piece p)).Reachable s t := ⟨w'⟩
    have : L.inDist G p s t ≤ G.dist s t := by
      rw [L.inDist_of_reachable hr]
      exact (SimpleGraph.dist_le w').trans (len.trans hw).le
    omega

public theorem bd_dist_le {Δ : ℕ} (hc : G.Connected)
    (hclose : ∀ s, G.dist (L.rep (L.pieceOf s)) s ≤ Δ) {p : Fin L.count} {i j : Fin L.B}
    (hi : i ∈ L.pieceBd p) (hj : j ∈ L.pieceBd p) (t : Fin n) :
    G.dist (L.bdAt j) t ≤ G.dist (L.bdAt i) t + 2 * Δ := by
  have ci := hclose (L.bdAt i)
  rw [(L.mem_pieceBd).mp hi] at ci
  have cj := hclose (L.bdAt j)
  rw [(L.mem_pieceBd).mp hj] at cj
  have t1 := hc.dist_triangle (u := L.bdAt j) (v := L.bdAt i) (w := t)
  have t2 := hc.dist_triangle (u := L.bdAt j) (v := L.rep p) (w := L.bdAt i)
  rw [SimpleGraph.dist_comm (u := L.bdAt j) (v := L.rep p)] at t2
  omega

public theorem classKey_le {Δ : ℕ} (hc : G.Connected)
    (hclose : ∀ s, G.dist (L.rep (L.pieceOf s)) s ≤ Δ) {p : Fin L.count} {i0 i : Fin L.B}
    (hi0 : i0 ∈ L.pieceBd p) (hi : i ∈ L.pieceBd p) (t : Fin n) :
    L.classKey G Δ i0 i t ≤ 4 * Δ := by
  have := L.bd_dist_le hc hclose hi0 hi t
  unfold classKey
  omega

public theorem classKey_add {Δ : ℕ} (hc : G.Connected)
    (hclose : ∀ s, G.dist (L.rep (L.pieceOf s)) s ≤ Δ) {p : Fin L.count} {i0 i : Fin L.B}
    (hi0 : i0 ∈ L.pieceBd p) (hi : i ∈ L.pieceBd p) (t : Fin n) :
    L.classKey G Δ i0 i t + G.dist (L.bdAt i0) t = G.dist (L.bdAt i) t + 2 * Δ := by
  have := L.bd_dist_le hc hclose hi hi0 t
  unfold classKey
  omega

public theorem dist_le_of_classKey_eq {Δ : ℕ} (hc : G.Connected)
    (hcl : ∀ s, s ∉ L.bd → ∀ w, G.Adj s w → L.pieceOf w = L.pieceOf s)
    (hclose : ∀ s, G.dist (L.rep (L.pieceOf s)) s ≤ Δ) {p : Fin L.count} {i0 : Fin L.B}
    (hi0 : i0 ∈ L.pieceBd p) {s t t' : Fin n} (hs : L.pieceOf s = p) (ht' : L.pieceOf t' ≠ p)
    (key : ∀ i ∈ L.pieceBd p, L.classKey G Δ i0 i t = L.classKey G Δ i0 i t')
    (le0 : G.dist (L.bdAt i0) t ≤ G.dist (L.bdAt i0) t') : G.dist s t ≤ G.dist s t' := by
  obtain ⟨i, hi, hle⟩ := L.exists_bd_le_of_out hc hcl hs ht'
  have k := key i hi
  have a1 := L.classKey_add hc hclose hi0 hi t
  have a2 := L.classKey_add hc hclose hi0 hi t'
  have tri := L.dist_le_bd_sum hc i s t
  omega

public theorem sup_out_eq_sup_reps {Δ : ℕ} (hc : G.Connected)
    (hcl : ∀ s, s ∉ L.bd → ∀ w, G.Adj s w → L.pieceOf w = L.pieceOf s)
    (hclose : ∀ s, G.dist (L.rep (L.pieceOf s)) s ≤ Δ) {p : Fin L.count} {i0 : Fin L.B}
    (hi0 : i0 ∈ L.pieceBd p) {R : Finset (Fin n)} (hR : L.RepCover G Δ p i0 R) {s : Fin n}
    (hs : L.pieceOf s = p) :
    (Finset.univ.filter fun t ↦ L.pieceOf t ≠ p).sup (G.dist s) = R.sup (G.dist s) := by
  apply le_antisymm
  · refine Finset.sup_le fun t ht ↦ ?_
    have ht' : L.pieceOf t ≠ p := (Finset.mem_filter.mp ht).2
    obtain ⟨r, hr, key, le0⟩ := hR.2 t ht'
    exact (L.dist_le_of_classKey_eq hc hcl hclose hi0 hs (hR.1 r hr)
      (fun i hi ↦ (key i hi).symm) le0).trans (Finset.le_sup (f := G.dist s) hr)
  · exact Finset.sup_le fun r hr ↦
      Finset.le_sup (f := G.dist s) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR.1 r hr⟩)

public theorem card_le_classCount {Δ : ℕ} {p : Fin L.count} {i0 : Fin L.B}
    {R : Finset (Fin n)} (out : ∀ r ∈ R, L.pieceOf r ≠ p)
    (inj : ∀ r ∈ R, ∀ r' ∈ R,
      (∀ i ∈ L.pieceBd p, L.classKey G Δ i0 i r = L.classKey G Δ i0 i r') → r = r') :
    R.card ≤ L.classCount G Δ p i0 := by
  classical
  unfold classCount
  refine Finset.card_le_card_of_injOn (fun t (i : L.pieceBd p) ↦ L.classKey G Δ i0 i t)
    (fun r hr ↦ ?_) (fun r hr r' hr' h ↦ inj r hr r' hr' fun i hi ↦ congrFun h ⟨i, hi⟩)
  have hr' : r ∈ R := hr
  have hm : r ∈ Finset.univ.filter (fun t ↦ L.pieceOf t ≠ p) := by simpa using out r hr'
  exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hm)

public theorem ecc_eq_smallEcc {Δ : ℕ} (hc : G.Connected)
    (hcl : ∀ s, s ∉ L.bd → ∀ w, G.Adj s w → L.pieceOf w = L.pieceOf s)
    (hclose : ∀ s, G.dist (L.rep (L.pieceOf s)) s ≤ Δ) {p : Fin L.count} {c : ℕ}
    (hcn : n ≤ c) {i0 : Fin L.B} (hi0 : i0 ∈ L.pieceBd p) {R : Finset (Fin n)}
    (hR : L.RepCover G Δ p i0 R) {s : Fin n} (hs : L.pieceOf s = p) :
    ecc G s = L.smallEcc G p c R s := by
  have split : (Finset.univ : Finset (Fin n)) =
      Finset.univ.filter (fun t ↦ L.pieceOf t ≠ p) ∪ L.piece p := by
    ext t
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, L.mem_piece,
      true_iff]
    exact (em _).symm.imp_left id
  unfold ecc smallEcc
  rw [split, Finset.sup_union, L.sup_out_eq_sup_reps hc hcl hclose hi0 hR hs]
  have h1 : R.sup (G.dist s) = R.sup fun r ↦ L.viaBd G p c s r :=
    Finset.sup_congr rfl fun r hr ↦ L.dist_eq_viaBd hc hcl hcn hs (hR.1 r hr)
  have h2 : (L.piece p).sup (G.dist s) =
      (L.piece p).sup fun t ↦ min (L.inDist G p s t) (L.viaBd G p c s t) :=
    Finset.sup_congr rfl fun t _ ↦ L.dist_eq_min_inDist_viaBd hc hcl hcn hs
  rw [h1, h2]

public theorem pieceEccMax_eq {Δ : ℕ} (hc : G.Connected)
    (hcl : ∀ s, s ∉ L.bd → ∀ w, G.Adj s w → L.pieceOf w = L.pieceOf s)
    (hclose : ∀ s, G.dist (L.rep (L.pieceOf s)) s ≤ Δ) {p : Fin L.count} {c : ℕ}
    (hcn : n ≤ c) {i0 : Fin L.B} (hi0 : i0 ∈ L.pieceBd p) {R : Finset (Fin n)}
    (hR : L.RepCover G Δ p i0 R) :
    L.pieceEccMax G p = (L.piece p).sup (L.smallEcc G p c R) :=
  Finset.sup_congr rfl fun _ hs ↦
    L.ecc_eq_smallEcc hc hcl hclose hcn hi0 hR ((L.mem_piece).mp hs)

public theorem smallEccMax_eq {Δ : ℕ} (hc : G.Connected)
    (hcl : ∀ s, s ∉ L.bd → ∀ w, G.Adj s w → L.pieceOf w = L.pieceOf s)
    (hclose : ∀ s, G.dist (L.rep (L.pieceOf s)) s ≤ Δ) {c : ℕ} (hcn : n ≤ c)
    (i0 : Fin L.count → Fin L.B) (R : Fin L.count → Finset (Fin n))
    (hi0 : ∀ p, ¬ Δ ^ 2 ≤ (L.piece p).card → i0 p ∈ L.pieceBd p)
    (hR : ∀ p, ¬ Δ ^ 2 ≤ (L.piece p).card → L.RepCover G Δ p (i0 p) (R p)) :
    L.smallEccMax G Δ =
      (Finset.univ.filter fun p : Fin L.count ↦ ¬ Δ ^ 2 ≤ (L.piece p).card).sup
        fun p ↦ (L.piece p).sup (L.smallEcc G p c (R p)) := by
  unfold smallEccMax
  refine Finset.sup_congr rfl fun p hp ↦ ?_
  have small := (Finset.mem_filter.mp hp).2
  exact L.pieceEccMax_eq hc hcl hclose hcn (hi0 p small) (hR p small)

public theorem sup_ecc_eq {Δ : ℕ} (hc : G.Connected)
    (hclose : ∀ s, G.dist (L.rep (L.pieceOf s)) s ≤ Δ) :
    Finset.univ.sup (ecc G) = max (L.E G) (max (L.smallEccMax G Δ) (L.largeEccMax G Δ)) := by
  apply le_antisymm
  · refine Finset.sup_le fun v _ ↦ ?_
    have hv : v ∈ L.piece (L.pieceOf v) := (L.mem_piece).mpr rfl
    have h1 : ecc G v ≤ L.pieceEccMax G (L.pieceOf v) := Finset.le_sup (f := ecc G) hv
    by_cases hl : Δ ^ 2 ≤ (L.piece (L.pieceOf v)).card
    · by_cases hr : L.E G < L.eP G (L.pieceOf v) + Δ
      · have h2 : L.pieceEccMax G (L.pieceOf v) ≤ L.largeEccMax G Δ :=
          Finset.le_sup (f := L.pieceEccMax G) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl, hr⟩)
        omega
      · have : ecc G v ≤ L.eP G (L.pieceOf v) + Δ := by
          refine Finset.sup_le fun t _ ↦ ?_
          have tri := hc.dist_triangle (u := v) (v := L.rep (L.pieceOf v)) (w := t)
          rw [SimpleGraph.dist_comm (u := v) (v := L.rep (L.pieceOf v))] at tri
          have c1 := hclose v
          have c2 := dist_le_ecc G (L.rep (L.pieceOf v)) t
          unfold eP
          omega
        omega
    · have h2 : L.pieceEccMax G (L.pieceOf v) ≤ L.smallEccMax G Δ :=
        Finset.le_sup (f := L.pieceEccMax G) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)
      omega
  · refine max_le ?_ (max_le ?_ ?_)
    · exact Finset.sup_mono (Finset.subset_univ _)
    · exact Finset.sup_le fun p _ ↦ Finset.sup_mono (Finset.subset_univ _)
    · exact Finset.sup_le fun p _ ↦ Finset.sup_mono (Finset.subset_univ _)

public theorem ediam_eq_sup_ecc (hc : G.Connected) :
    G.ediam = ((Finset.univ.sup (ecc G) : ℕ) : ℕ∞) := by
  apply le_antisymm
  · refine SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_
    rw [← (hc u v).coe_dist_eq_edist]
    exact_mod_cast (dist_le_ecc G u v).trans (Finset.le_sup (f := ecc G) (Finset.mem_univ u))
  · rcases Nat.eq_zero_or_pos n with rfl | pos
    · simp
    · have ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, pos⟩, Finset.mem_univ _⟩
      obtain ⟨u, -, hu⟩ := Finset.exists_mem_eq_sup _ ne (ecc G)
      obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_sup _ ne (G.dist u)
      rw [hu]
      unfold ecc
      rw [hv, (hc u v).coe_dist_eq_edist]
      exact SimpleGraph.edist_le_ediam

end StaticData74

public theorem smallPieceCost_le {c P m N ℓ π Δ : ℕ} (hm1 : 1 ≤ m) (hmP : m ≤ P)
    (hP : P < Δ ^ 2) (hπ : π ≤ (m * (4 * Δ + 1) + 1) ^ 4) :
    smallPieceCost c P m N ℓ π ≤ c * (2 * Δ ^ 4 * P + m * N * ℓ + 625 * Δ ^ 14 * P) := by
  have hP2 : P ^ 2 ≤ Δ ^ 4 := by
    have := Nat.pow_le_pow_left hP.le 2
    rw [← pow_mul] at this
    simpa using this
  have h3 : P ^ 3 ≤ Δ ^ 4 * P := by
    have := Nat.mul_le_mul_right P hP2
    calc P ^ 3 = P ^ 2 * P := by ring
      _ ≤ Δ ^ 4 * P := this
  have hPmP : P * m * P ≤ Δ ^ 4 * P := by
    have : P * m * P ≤ P * P * P := Nat.mul_le_mul_right P (Nat.mul_le_mul_left P hmP)
    calc P * m * P ≤ P * P * P := this
      _ = P ^ 3 := by ring
      _ ≤ Δ ^ 4 * P := h3
  have base : m * (4 * Δ + 1) + 1 ≤ 5 * m * Δ := by nlinarith
  have hπ' : π ≤ 625 * m ^ 4 * Δ ^ 4 :=
    hπ.trans ((Nat.pow_le_pow_left base 4).trans (le_of_eq (by ring)))
  have hm5 : m ^ 5 ≤ Δ ^ 10 := by
    have := Nat.pow_le_pow_left (hmP.trans hP.le) 5
    rw [← pow_mul] at this
    simpa using this
  have hPmπ : P * m * π ≤ 625 * Δ ^ 14 * P := by
    calc P * m * π ≤ P * m * (625 * m ^ 4 * Δ ^ 4) := Nat.mul_le_mul_left _ hπ'
      _ = 625 * P * Δ ^ 4 * m ^ 5 := by ring
      _ ≤ 625 * P * Δ ^ 4 * Δ ^ 10 := Nat.mul_le_mul_left _ hm5
      _ = 625 * Δ ^ 14 * P := by ring
  unfold smallPieceCost
  calc c * P ^ 3 + c * m * N * ℓ + c * P * m * (π + P)
      = c * (P ^ 3 + m * N * ℓ + P * m * π + P * m * P) := by ring
    _ ≤ c * (Δ ^ 4 * P + m * N * ℓ + 625 * Δ ^ 14 * P + Δ ^ 4 * P) := by
        apply Nat.mul_le_mul_left
        omega
    _ = c * (2 * Δ ^ 4 * P + m * N * ℓ + 625 * Δ ^ 14 * P) := by ring

namespace StaticData74

variable {n : ℕ} (L : StaticData74 n)

public theorem sum_smallPieceCost_le (inj : Function.Injective L.bdAt)
    (rep_bd : ∀ p, L.rep p ∈ L.bd) (rep_mem : ∀ p, L.pieceOf (L.rep p) = p) {c ℓ Δ : ℕ}
    (π : Fin L.count → ℕ)
    (hπ : ∀ p, ¬ Δ ^ 2 ≤ (L.piece p).card →
      π p ≤ ((L.pieceBd p).card * (4 * Δ + 1) + 1) ^ 4) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin L.count ↦ ¬ Δ ^ 2 ≤ (L.piece p).card),
        smallPieceCost c (L.piece p).card (L.pieceBd p).card n ℓ (π p) ≤
      c * (2 * Δ ^ 4 * n + L.B * n * ℓ + 625 * Δ ^ 14 * n) := by
  calc _ ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin L.count ↦ ¬ Δ ^ 2 ≤ (L.piece p).card),
          (c * (2 * Δ ^ 4 + 625 * Δ ^ 14) * (L.piece p).card +
            c * n * ℓ * (L.pieceBd p).card) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have small := (Finset.mem_filter.mp hp).2
        have pos : 1 ≤ (L.pieceBd p).card :=
          Finset.card_pos.mpr (L.pieceBd_nonempty rep_bd rep_mem p)
        exact (smallPieceCost_le pos (L.card_pieceBd_le inj p) (lt_of_not_ge small)
          (hπ p small)).trans (le_of_eq (by ring))
    _ ≤ ∑ p, (c * (2 * Δ ^ 4 + 625 * Δ ^ 14) * (L.piece p).card +
          c * n * ℓ * (L.pieceBd p).card) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = c * (2 * Δ ^ 4 + 625 * Δ ^ 14) * n + c * n * ℓ * L.B := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, L.sum_card_piece,
          L.sum_card_pieceBd]
    _ = c * (2 * Δ ^ 4 * n + L.B * n * ℓ + 625 * Δ ^ 14 * n) := by ring

end StaticData74

namespace Static74

variable {w : ℕ} {m : Mem w} {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}

public theorem small_hyps (h : Static74 m ctx L) :
    ctx.graph.Connected ∧
      (∀ s, s ∉ L.bd → ∀ x, ctx.graph.Adj s x → L.pieceOf x = L.pieceOf s) ∧
      ∀ s, ctx.graph.dist (L.rep (L.pieceOf s)) s ≤ ctx.Δ :=
  ⟨h.valid.connected, h.valid.closed, h.valid.close⟩

public theorem small_iff (ctx' : Section74Context n) (p : Fin L.count) :
    L.pieceFlags ctx' p % 2 = 0 ↔ ¬ ctx'.Δ ^ 2 ≤ (L.piece p).card := by
  unfold StaticData74.pieceFlags
  by_cases a : ctx'.Δ ^ 2 ≤ (L.piece p).card <;>
    by_cases b : L.E ctx'.graph < L.eP ctx'.graph p + ctx'.Δ <;> simp [a, b]

public theorem ediam_eq (h : Static74 m ctx L) :
    ctx.graph.ediam = ((max ctx.E (max (L.smallEccMax ctx.graph ctx.Δ)
      (L.largeEccMax ctx.graph ctx.Δ)) : ℕ) : ℕ∞) := by
  obtain ⟨hc, -, hclose⟩ := h.small_hyps
  rw [StaticData74.ediam_eq_sup_ecc hc, L.sup_ecc_eq hc hclose, h.E_eq]

end Static74

#print axioms StaticData74.pieceBdCount_eq
#print axioms StaticData74.mem_pieceBd
#print axioms StaticData74.mem_pieceBd_iff
#print axioms StaticData74.rep_mem_pieceBd
#print axioms StaticData74.pieceBd_nonempty
#print axioms StaticData74.exists_first_pieceBd
#print axioms StaticData74.card_pieceBd_le
#print axioms StaticData74.sum_card_piece
#print axioms StaticData74.sum_card_pieceBd
#print axioms StaticData74.le_viaBd
#print axioms StaticData74.viaBd_le
#print axioms StaticData74.dist_lt_of_connected
#print axioms StaticData74.inDist_of_reachable
#print axioms StaticData74.inDist_of_not_reachable
#print axioms StaticData74.dist_le_bd_sum
#print axioms StaticData74.walk_split
#print axioms StaticData74.exists_bd_le_of_out
#print axioms StaticData74.dist_eq_viaBd
#print axioms StaticData74.dist_eq_min_inDist_viaBd
#print axioms StaticData74.bd_dist_le
#print axioms StaticData74.classKey_le
#print axioms StaticData74.classKey_add
#print axioms StaticData74.dist_le_of_classKey_eq
#print axioms StaticData74.sup_out_eq_sup_reps
#print axioms StaticData74.card_le_classCount
#print axioms StaticData74.ecc_eq_smallEcc
#print axioms StaticData74.pieceEccMax_eq
#print axioms StaticData74.smallEccMax_eq
#print axioms StaticData74.sup_ecc_eq
#print axioms StaticData74.ediam_eq_sup_ecc
#print axioms smallPieceCost_le
#print axioms StaticData74.sum_smallPieceCost_le
#print axioms Static74.small_hyps
#print axioms Static74.small_iff
#print axioms Static74.ediam_eq

end BaselineAudit
