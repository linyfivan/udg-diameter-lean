module

public import LowerEnvelopeMergeAudit

namespace BaselineAudit

open Set

@[expose] public noncomputable def arcEndLookup {A : Type*} (x : ℝ) :
    List (ℝ × A) → Option (ℝ × A)
  | [] => none
  | p :: tail => if x ≤ p.1 then some p else arcEndLookup x tail

public theorem arcEndLookup_spec {A : Type*} (meaning : A → ℝ → Prop)
    {lo hi x : ℝ} (pieces : List (ℝ × A)) (valid : arcEndListValid meaning lo hi pieces)
    (nonempty : lo < hi) (point : x ∈ Icc lo hi) :
    ∃ p ∈ pieces, arcEndLookup x pieces = some p ∧ meaning p.2 x := by
  induction pieces generalizing lo with
  | nil => exact False.elim (nonempty.ne valid)
  | cons p tail ih =>
    by_cases before : x ≤ p.1
    · exact ⟨p, List.mem_cons_self, by simp [arcEndLookup, before], valid.2.2.1 x ⟨point.1, before⟩⟩
    · have after : p.1 < x := lt_of_not_ge before
      obtain ⟨q, mem, found, value⟩ := ih valid.2.2.2 (after.trans_le point.2) ⟨after.le, point.2⟩
      exact ⟨q, List.mem_cons_of_mem _ mem, by simpa [arcEndLookup, before] using found, value⟩

public theorem arcEndLookup_closedMicrospan {A : Type*} (meaning : A → ℝ → Prop)
    {lo hi a b x : ℝ} (pieces : List (ℝ × A)) (valid : arcEndListValid meaning lo hi pieces)
    (left : lo ≤ a) (right : b ≤ hi) (sample : x ∈ Ioo a b)
    (noStop : ∀ p ∈ pieces, p.1 ∉ Ioo a b) :
    ∃ p ∈ pieces, arcEndLookup x pieces = some p ∧ ∀ z ∈ Icc a b, meaning p.2 z := by
  induction pieces generalizing lo with
  | nil =>
    have eq : lo = hi := valid
    exact False.elim ((left.trans_lt (sample.1.trans sample.2)).not_ge (right.trans eq.ge))
  | cons p tail ih =>
    have noInside := noStop p List.mem_cons_self
    by_cases before : x ≤ p.1
    · have cover : b ≤ p.1 :=
        le_of_not_gt fun early ↦ noInside ⟨sample.1.trans_le before, early⟩
      exact ⟨p, List.mem_cons_self, by simp [arcEndLookup, before],
        fun z inside ↦ valid.2.2.1 z ⟨left.trans inside.1, inside.2.trans cover⟩⟩
    · have after : p.1 < x := lt_of_not_ge before
      have earlier : p.1 ≤ a :=
        le_of_not_gt fun late ↦ noInside ⟨late, after.trans sample.2⟩
      obtain ⟨q, mem, found, cover⟩ := ih valid.2.2.2 earlier
        (fun r mem ↦ noStop r (List.mem_cons_of_mem _ mem))
      exact ⟨q, List.mem_cons_of_mem _ mem, by simpa [arcEndLookup, before] using found, cover⟩

public theorem arcEndListValid_congr_on_open {R lo hi : ℝ} {f g : ℝ → ℝ}
    (pieces : List (ℝ × (ℝ × ℝ))) (positive : lo < hi)
    (cf : Continuous f) (cg : Continuous g) (agrees : EqOn f g (Ioo lo hi))
    (valid : arcEndListValid (representsLowerHeight R f) lo hi pieces) :
    arcEndListValid (representsLowerHeight R g) lo hi pieces := by
  have closed := agrees.closure cf cg
  rw [closure_Ioo positive.ne] at closed
  generalize h : lo = start at valid ⊢
  have lower : lo ≤ start := h.le
  clear h agrees positive
  induction pieces generalizing start with
  | nil => exact valid
  | cons p tail ih =>
    refine ⟨valid.1, valid.2.1, ?_, ih p.1 valid.2.2.2 (lower.trans valid.1.le)⟩
    intro x hx
    obtain ⟨radicand, height⟩ := valid.2.2.1 x hx
    exact ⟨radicand, height.trans (closed ⟨lower.trans hx.1, hx.2.trans valid.2.1⟩)⟩

#print axioms arcEndListValid_congr_on_open
#print axioms arcEndLookup_spec
#print axioms arcEndLookup_closedMicrospan

end BaselineAudit
