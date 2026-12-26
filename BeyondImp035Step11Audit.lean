module

public import BeyondImp035RoundSpecAudit
public import Grow74Step11UnionAudit
import all Grow74Step11UnionAudit

namespace BeyondImp035Step11

open BaselineAudit UDG.Ram BeyondImp035Partition BeyondImp035RoundSpec
open scoped BigOperators

public theorem step11Union74Sel35_spec :
    Grow74Step11UnionSel35Spec step11Union74 1000 1000 := by
  intro n ctx L p ord a b X Y m _hp st listA listB hA hB c178 _c175
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have quad := quadratic_le_seg n
  have low := low_le_seg n
  have fit := segments_fit n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  have nn : n * (n + 1) = n * n + n := by ring
  have lbE : regionBase n .leg = 12 * seg n := rfl
  have saE : slotBase74 n 5 = 18 * seg n := rfl
  have sbE : slotBase74 n 6 = 19 * seg n := rfl
  have suE : slotBase74 n 7 = 20 * seg n := rfl
  obtain ⟨dn, -, -, -, db⟩ := st.dirs.dir
  have dn' : Holds m 193 n := dn
  have d227 : Holds m 227 (regionBase n .staticData) := db .staticData
  have d236 : Holds m 236 (regionBase n .leg) := db .leg
  have d242 : Holds m 242 (slotBase74 n 5) := db (.slot 5)
  have d243 : Holds m 243 (slotBase74 n 6) := db (.slot 6)
  have d244 : Holds m 244 (slotBase74 n 7) := db (.slot 7)
  have c178' : Holds m 178 p := c178
  obtain ⟨cN, bN, -⟩ := st.sizes
  have pLt : (p : ℕ) < n := p.isLt.trans_le cN
  have PS := L.pieceStart_add_card_le p
  have rps : Holds m (regionBase n .staticData + 7 * (n + 1) + p + 16) (L.pieceStart p) := by
    have := st.pStart p
    unfold stVec at this
    rwa [show regionBase n .staticData + (16 + 7 * (n + 1)) + (p : ℕ) =
      regionBase n .staticData + 7 * (n + 1) + p + 16 by ring] at this
  have rpz : Holds m (regionBase n .staticData + 7 * (n + 1) + p + (n + 1) + 16)
      (L.piece p).card := by
    have := st.pSize p
    unfold stVec at this
    rwa [show regionBase n .staticData + (16 + 8 * (n + 1)) + (p : ℕ) =
      regionBase n .staticData + 7 * (n + 1) + p + (n + 1) + 16 by ring] at this
  have cmem : ∀ i : Fin n, Holds m (regionBase n .staticData + 3 * (n + 1) + i + 16)
      (L.member i) := fun i ↦ by
    have := st.member i
    unfold stVec at this
    rwa [show regionBase n .staticData + (16 + 3 * (n + 1)) + (i : ℕ) =
      regionBase n .staticData + 3 * (n + 1) + i + 16 by ring] at this
  have cbd : ∀ v : Fin n, Holds m (regionBase n .staticData + 2 * (n + 1) + v + 16)
      (L.bdIndexSucc v) := fun v ↦ by
    have := st.bdIdx v
    unfold stVec at this
    rwa [show regionBase n .staticData + (16 + 2 * (n + 1)) + (v : ℕ) =
      regionBase n .staticData + 2 * (n + 1) + v + 16 by ring] at this
  have hR : (pieceGround74 ctx L p).card ≤ n := by
    simpa using Finset.card_le_univ (pieceGround74 ctx L p)
  have int : ∀ v ∈ L.piece p \ L.bd, (a v).length + (b v).length ≤ n + 1 := by
    intro v hv
    have h1 := canonicalRuns_length_le (hA v hv).1 (hA v hv).2.1
    have h2 := canonicalRuns_length_le (hB v hv).1 (hB v hv).2.1
    have h3 : 2 * (((pieceGround74 ctx L p).card + 1) / 2) ≤ (pieceGround74 ctx L p).card + 1 :=
      Nat.mul_div_le _ 2
    omega

  unfold step11Union74
  refine MemSpec.bind (s11SetupA_spec (S := regionBase n .staticData) (lb := regionBase n .leg)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dn' d227 c178' d242 d243 d244 d236 rps rpz) ?_
  rintro k₁ m₁ ⟨a160, a161, a162, a163, a164, a165, a166, a167, a168, a132, a133, f₁, cost₁⟩

  refine MemSpec.bind (rowListInit_spec (C := 128) (b := regionBase n .leg + 3 * (n + 1))
    (k := (L.piece p).card) (by omega) (by omega) a132 a133) ?_
  rintro k₂ m₂ ⟨init₂, -, -, -, keep₂, same₂, rfl⟩
  have f₂ := s11_frame_of (W := fun x ↦ (128 ≤ x ∧ x < 140) ∨
    (regionBase n .leg + 3 * (n + 1) ≤ x ∧ x < regionBase n .leg + 3 * (n + 1) + 1))
    keep₂ same₂ fun x h ↦ by omega
  have up2 : ∀ a x, Holds m₁ a x → 140 ≤ a → a < regionBase n .leg → Holds m₂ a x :=
    fun a x h l r ↦ s11_hold f₂ h (by omega) (by omega)
  have up12 : ∀ a x, Holds m a x → 176 ≤ a → a < regionBase n .leg → Holds m₂ a x :=
    fun a x h l r ↦ up2 a x (s11_hold f₁ h (by omega) (by omega)) (by omega) r

  refine MemSpec.bind (s11Rows_spec st.valid (S := regionBase n .staticData)
    (lb := regionBase n .leg) (SA := slotBase74 n 5) (SB := slotBase74 n 6)
    (D := regionBase n .leg + 3 * (n + 1))
    (Dhi := regionBase n .leg + 3 * (n + 1) + n + 1 + 3 * (n * (n + 1))) p a b int
    (by omega) (by omega) bN le_rfl le_rfl (by omega) (by omega) (by omega)
    (listA.of_same ((f₁.same fun x l r ↦ by omega).trans (f₂.same fun x l r ↦ by omega)))
    (listB.of_same ((f₁.same fun x l r ↦ by omega).trans (f₂.same fun x l r ↦ by omega)))
    (fun i ↦ have := i.isLt; up12 _ _ (cmem i) (by omega) (by omega))
    (fun v ↦ have := v.isLt; up12 _ _ (cbd v) (by omega) (by omega))
    (up2 _ _ a160 (by omega) (by omega)) (up2 _ _ a161 (by omega) (by omega))
    (up2 _ _ a162 (by omega) (by omega)) (up2 _ _ a163 (by omega) (by omega))
    (up2 _ _ a164 (by omega) (by omega)) (up2 _ _ a165 (by omega) (by omega))
    (up2 _ _ a167 (by omega) (by omega)) (up2 _ _ a168 (by omega) (by omega))
    (up12 _ _ dn' (by omega) (by omega)) (up12 _ _ d227 (by omega) (by omega)) init₂) ?_
  rintro k₃ m₃ ⟨rowsD, f₃, cost₃⟩
  have up23 : ∀ a x, Holds m₂ a x → 162 ≤ a → a < regionBase n .leg → Holds m₃ a x :=
    fun a x h l r ↦ s11_hold f₃ h (by omega) (by omega)

  refine MemSpec.bind (s11SetupB_spec (by omega)
    (up23 _ _ (up2 _ _ a166 (by omega) (by omega)) (by omega) (by omega))
    (up23 _ _ (up2 _ _ a163 (by omega) (by omega)) (by omega) (by omega))) ?_
  rintro k₄ m₄ ⟨b132, b133, f₄, rfl⟩
  refine MemSpec.bind (rowListInit_spec (C := 128) (b := slotBase74 n 7)
    (k := (L.piece p).card) (by omega) (by omega) b132 b133) ?_
  rintro k₅ m₅ ⟨init₅, -, -, -, keep₅, same₅, rfl⟩
  have f₅ := s11_frame_of (W := fun x ↦ (128 ≤ x ∧ x < 140) ∨
    (slotBase74 n 7 ≤ x ∧ x < slotBase74 n 7 + 1)) keep₅ same₅ fun x h ↦ by omega
  have up35 : ∀ a x, Holds m₃ a x → 140 ≤ a → a < regionBase n .leg → Holds m₅ a x :=
    fun a x h l r ↦ s11_hold f₅ (s11_hold f₄ h (by omega) (by omega)) (by omega) (by omega)

  refine MemSpec.bind (s11SetupC_spec (P := (L.piece p).card) (by omega) (by omega)
    (up35 _ _ (up23 _ _ (up2 _ _ a163 (by omega) (by omega)) (by omega) (by omega))
      (by omega) (by omega))) ?_
  rintro k₆ m₆ ⟨e160, e161, e163, f₆, rfl⟩
  have up36 : ∀ a x, Holds m₃ a x → 162 ≤ a → a < regionBase n .leg → Holds m₆ a x :=
    fun a x h l r ↦ s11_hold f₆ (up35 a x h (by omega) r) (by omega) (by omega)

  have ulen : ∀ r ∈ L.pieceRows74 p (step11Row74 L a b), r.length ≤ n + 1 := by
    intro r hr
    simp only [StaticData74.pieceRows74, List.mem_map, List.mem_range] at hr
    obtain ⟨t, ht, rfl⟩ := hr
    split_ifs with hh
    · exact s11_row_len int ((L.mem_piece).mpr ((st.valid.member_pieceOf_eq_iff p _).mpr
        ⟨by dsimp only; omega, by dsimp only; omega⟩))
    · simp
  have lenU : (L.pieceRows74 p (step11Row74 L a b)).length = (L.piece p).card :=
    L.pieceRows74_length p _
  have rbU : runsBefore (L.pieceRows74 p (step11Row74 L a b))
      (L.pieceRows74 p (step11Row74 L a b)).length ≤ n * (n + 1) := by
    rw [runsBefore_length]
    have := s11_sum_lengths_le (n + 1) _ ulen
    rw [lenU] at this
    exact this.trans (Nat.mul_le_mul_right _ (by omega))
  have cellsU : rowListCells (L.pieceRows74 p (step11Row74 L a b)) ≤
      n + 1 + 3 * (n * (n + 1)) := by
    unfold rowListCells
    omega
  have src : RowList74 m₆ (regionBase n .leg + 3 * (n + 1))
      (L.pieceRows74 p (step11Row74 L a b)) :=
    rowsD.of_same (((f₄.same fun x l r ↦ by omega).trans (f₅.same fun x l r ↦ by omega)).trans
      (f₆.same fun x l r ↦ by omega))
  refine MemSpec.mono (s11Copy_spec p (step11Row74 L a b) ulen (lb := regionBase n .leg)
    (D := regionBase n .leg + 3 * (n + 1)) (SU := slotBase74 n 7)
    (SUhi := slotBase74 n 7 + n + 1 + 3 * (n * (n + 1))) (by omega) le_rfl (by omega) le_rfl
    (by omega) src e160 e161 e163
    (up36 _ _ (up23 _ _ (up2 _ _ a166 (by omega) (by omega)) (by omega) (by omega))
      (by omega) (by omega))
    (up36 _ _ (up23 _ _ (up2 _ _ a167 (by omega) (by omega)) (by omega) (by omega))
      (by omega) (by omega))
    (up36 _ _ (up23 _ _ (up2 _ _ a168 (by omega) (by omega)) (by omega) (by omega))
      (by omega) (by omega))
    (init₅.of_same (f₆.same fun x l r ↦ by omega))) ?_
  rintro k₇ m₇ ⟨rowsU, f₇, cost₇⟩
  have fAll : FrameOn (fun x ↦ x < 176 ∨
      (regionBase n .leg ≤ x ∧ x < regionBase n .leg + seg n) ∨
      (slotBase74 n 7 ≤ x ∧ x < slotBase74 n 7 + seg n)) m m₇ :=
    (f₁.mono fun x h ↦ by omega).trans ((f₂.mono fun x h ↦ by omega).trans
      ((f₃.mono fun x h ↦ by omega).trans ((f₄.mono fun x h ↦ by omega).trans
      ((f₅.mono fun x h ↦ by omega).trans ((f₆.mono fun x h ↦ by omega).trans
      (f₇.mono fun x h ↦ by omega))))))
  refine ⟨fun v ↦ 1000 * ((a v).length + (b v).length + 1), step11Row74 L a b, ?_, ?_, rowsU,
    ?_, fAll, ?_⟩
  · intro v hv
    have hv' : v ∉ L.bd := (Finset.mem_sdiff.mp hv).2
    have e : step11Row74 L a b v = unionRuns (a v) (b v) := by simp [step11Row74, hv']
    obtain ⟨canA, endA, locA⟩ := hA v hv
    obtain ⟨canB, endB, locB⟩ := hB v hv
    obtain ⟨can, cover, -⟩ := unionRuns_canonical canA canB
    rw [e]
    exact ⟨le_rfl, can, step11_unionRuns_stop_le canA canB endA endB,
      step11_localRuns_union locA locB cover⟩
  · intro v hv
    simp [step11Row74, (Finset.mem_inter.mp hv).2]
  · have sf := static74_fits n
    refine st.of_frameOn (by omega) fAll (fun i l r _ ↦ ?_) (fun i l r ↦ by omega)
      (fun i l r ↦ by omega)
    unfold low74Dir at l
    unfold cstackBase at r
    omega
  · rw [s11_sum st.valid p] at cost₃ cost₇
    have pw : ∀ v ∈ L.piece p, step11Cost1 L a b v + (100 * (step11Row74 L a b v).length + 200) ≤
        (if v ∈ L.piece p \ L.bd then 1000 * ((a v).length + (b v).length + 1) else 0) + 400 := by
      intro v hv
      unfold step11Cost1
      by_cases hm : v ∈ L.bd
      · have e : step11Row74 L a b v = [] := by simp [step11Row74, hm]
        have hn : v ∉ L.piece p \ L.bd := fun h ↦ (Finset.mem_sdiff.mp h).2 hm
        simp only [hm, hn, e, ↓reduceIte, List.length_nil]
        omega
      · have e : step11Row74 L a b v = unionRuns (a v) (b v) := by simp [step11Row74, hm]
        have hin : v ∈ L.piece p \ L.bd := Finset.mem_sdiff.mpr ⟨hv, hm⟩
        have hl := step11_unionRuns_length (a v) (b v)
        simp only [hm, hin, e, ↓reduceIte]
        omega
    have sumLe := Finset.sum_le_sum pw
    have e1 : ∑ v ∈ L.piece p, (step11Cost1 L a b v +
        (100 * (step11Row74 L a b v).length + 200)) = ∑ v ∈ L.piece p, step11Cost1 L a b v +
        ∑ v ∈ L.piece p, (100 * (step11Row74 L a b v).length + 200) := Finset.sum_add_distrib
    have e2 : ∑ v ∈ L.piece p, ((if v ∈ L.piece p \ L.bd then
        1000 * ((a v).length + (b v).length + 1) else 0) + 400) =
        ∑ v ∈ L.piece p \ L.bd, 1000 * ((a v).length + (b v).length + 1) +
          (L.piece p).card * 400 := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_mem,
        Finset.inter_eq_right.mpr Finset.sdiff_subset, Finset.sum_const, smul_eq_mul]
    rw [e1, e2] at sumLe
    beta_reduce
    omega

end BeyondImp035Step11

#print axioms BeyondImp035Step11.step11Union74Sel35_spec
